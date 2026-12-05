import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1

/-! The exponent-eleven case of Erdős #1052 with 37 present and first residual primes 23 and 47.

RGerhardt-Pressmind's reduction #50486 gives the exact residual equation. The finite
successor search here extends the 37-present census, credited under #43647. The
individual path and Mersenne bounds follow the earlier work of studer and MatriX-,
including #42675. The normalizations use #35627 and #41536 and the source rules by
adammcarter and Dugongue. All numerical exclusions are ordinary kernel deductions.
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
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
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

private def rowTree64 : Cache := (row 283 32 [11] (row 71 36 [2,14] (row 23 40 [4,6,12] (row 3 43 [1,2,3,4,6,7,11,18,34,38,43] (leaf 1 65 [1,2,3,5,7,13,17,19,31,61]) (leaf 9 14 [1,3,7,13])) (row 47 48 [4,14] (leaf 37 39 [1]) (leaf 69 9 [1,4,5,7,9]))) (row 141 37 [1,2,7,10,11,13] (row 127 46 [25] (leaf 73 41 [7,11,19]) (leaf 137 34 [2,18])) (row 219 34 [7] (leaf 191 45 []) (leaf 281 39 [2,38])))) (row 733 42 [19] (row 411 21 [1,5,11,13,14,15,19] (row 381 32 [1,2,7,9,11,17,21,27] (leaf 367 44 [1,5,25]) (leaf 383 50 [2,8,12,16,38,46])) (row 563 31 [2,4,14,16,18,20] (leaf 547 40 [1]) (leaf 573 34 [3,6,14,32]))) (row 843 11 [2,4,6,7,10] (row 761 43 [22,30,38] (leaf 751 40 [3,13,21,31,39]) (leaf 821 29 [6,10,22])) (row 1101 31 [3,15] (leaf 1093 36 [31]) (leaf 1123 34 [7,19])))))
private def rowTree65 : Cache := (row 3279 25 [7,9,13,25] (row 1739 10 [4,8] (row 1531 24 [1,5,7,11,21] (row 1471 32 [13] (leaf 1151 15 [2,10]) (leaf 1523 31 [2,14,24])) (row 1679 22 [4,8,20] (leaf 1641 26 [2,3,5,6,11,13,14,18,22]) (leaf 1697 24 [8,14]))) (row 2253 28 [2,7,12,18,20] (row 2199 21 [1,8,17] (leaf 2161 19 [5]) (leaf 2251 29 [5])) (row 2297 11 [2] (leaf 2283 33 [4,7,8,22,32]) (leaf 3061 42 [1,33])))) (row 4603 36 [] (row 4393 28 [11] (row 3371 30 [30] (leaf 3369 24 [1,3,9,13,15]) (leaf 3431 33 [2])) (row 4583 24 [4,6,12,20] (leaf 4397 26 [4,22]) (leaf 4593 17 [2,8,14]))) (row 6007 36 [13,29] (row 5183 11 [2,6] (leaf 4699 23 [1,3,15]) (leaf 5969 33 [28])) (row 6121 38 [1,7,11,19,33,35,37] (leaf 6091 29 [5,11,19,23,29]) .nil))))
private def rowTree32 : Cache := row 1149 24 [1,5,23] rowTree64 rowTree65
private def rowTree66 : Cache := (row 10471 18 [11] (row 9011 15 [6] (row 8191 40 [1,5,7,37] (row 6563 13 [2] (leaf 6439 23 [3,5,7,11,21]) (leaf 6781 19 [5,13])) (row 8977 39 [] (leaf 8807 27 [2,10]) (leaf 9007 42 [1,13,25]))) (row 9343 42 [15] (row 9187 20 [5] (leaf 9183 8 [6,8]) (leaf 9271 33 [1,3,15,31])) (row 10001 23 [14,18] (leaf 9397 22 [1,9]) (leaf 10293 27 [6,8])))) (row 13723 30 [] (row 13301 26 [10] (row 12241 34 [1,3,5,7,13,17,19] (leaf 11743 32 [23]) (leaf 13127 16 [4,12])) (row 13567 19 [] (leaf 13487 16 [8]) (leaf 13579 24 [3,23]))) (row 17273 22 [18] (row 16381 37 [11] (leaf 13943 30 [4,6,12,18]) (leaf 17249 26 [])) (row 17503 26 [11] (leaf 17399 25 []) (leaf 17907 27 [13])))))
private def rowTree67 : Cache := (row 26791 31 [19] (row 20513 20 [2,10,16] (row 18363 28 [7,12,19] (row 18021 20 [3,5,6,14,15,17,18] (leaf 18013 26 [3]) (leaf 18047 25 [4,10,16,22])) (row 18541 27 [7,9,13,15,17,23,27] (leaf 18429 19 [1,7,19]) (leaf 18793 15 [3]))) (row 24481 33 [9,13,15] (row 20731 21 [11] (leaf 20659 12 [9]) (leaf 24257 31 [4,12])) (row 24573 30 [3,16,24] (leaf 24571 27 [1,5,23]) (leaf 25709 25 [8,12])))) (row 28031 23 [6,10,14] (row 27813 26 [15] (row 26931 26 [1,3,6,18,25] (leaf 26863 26 [11]) (leaf 27787 24 [])) (row 27959 23 [8] (leaf 27823 21 []) (leaf 28029 23 [5,7]))) (row 35229 21 [1,4,15,17,19] (row 34451 22 [2,6,18] (leaf 30003 11 [2,4,10]) (leaf 35227 15 [5])) (row 35941 17 [1,7,13,15,17] (leaf 35687 21 [4]) .nil))))
private def rowTree33 : Cache := row 18001 26 [5,21] rowTree66 rowTree67
private def rowTree16 : Cache := row 6143 37 [2,8,12,14] rowTree32 rowTree33
private def rowTree68 : Cache := (row 52043 17 [4] (row 46609 36 [3,13] (row 38587 15 [9] (row 36723 28 [2,10,20] (leaf 36671 28 [2,14,22]) (leaf 37591 22 [1,7,13])) (row 41169 21 [4,9,12,21] (leaf 39931 24 [1,5]) (leaf 41829 19 [15]))) (row 49141 30 [5,7,19,23,25] (row 48767 22 [6] (leaf 48641 24 []) (leaf 48991 23 [9,21])) (row 51511 23 [7,9,21,23] (leaf 49143 17 [3]) (leaf 51747 20 [6,9,16,18])))) (row 53861 17 [2] (row 52543 24 [] (row 52471 24 [7,11,23] (leaf 52197 10 [1,2,5]) (leaf 52511 17 [6])) (row 53509 19 [5,7,17] (leaf 53321 12 []) (leaf 53671 26 [3]))) (row 54823 21 [] (row 54003 12 [3,4] (leaf 53951 22 [10]) (leaf 54053 14 [2,10])) (row 55623 19 [7] (leaf 55553 19 []) (leaf 59933 13 [2])))))
private def rowTree69 : Cache := (row 74167 30 [13,21] (row 71881 24 [9] (row 70457 23 [4,10,22] (row 70097 29 [8,10,14] (leaf 69469 25 [1,5]) (leaf 70351 24 [7,19])) (row 71501 11 [6] (leaf 70621 11 [1,5,7,9]) (leaf 71581 22 [5,7,11]))) (row 73153 22 [] (row 72031 29 [1] (leaf 71957 16 [6,8]) (leaf 72771 21 [3,6,9,13,19])) (row 73443 24 [6,11] (leaf 73327 37 []) (leaf 73713 13 [6,7,11,12])))) (row 81979 11 [9] (row 77603 25 [] (row 77127 19 [2] (leaf 75181 20 [5,7,19]) (leaf 77131 18 [])) (row 79861 22 [1,5,7,19] (leaf 79789 13 []) (leaf 80373 17 [6,8,14]))) (row 94207 32 [] (row 83877 11 [2,5] (leaf 82051 28 [3]) (leaf 93091 29 [3,11])) (row 97927 25 [9,21] (leaf 95377 20 [1]) .nil))))
private def rowTree34 : Cache := row 69151 13 [3,5] rowTree68 rowTree69
private def rowTree70 : Cache := (row 138937 21 [5] (row 111179 20 [] (row 104267 13 [10] (row 103127 20 [4] (leaf 102887 17 [10,14]) (leaf 103861 13 [1,3,9])) (row 107383 23 [] (leaf 105023 21 []) (leaf 108631 18 []))) (row 131071 33 [5,9,19,23] (row 113257 17 [5,9] (leaf 111763 15 []) (leaf 119793 12 [3,4])) (row 138161 17 [] (leaf 137803 14 []) (leaf 138811 25 [11,17])))) (row 144061 28 [] (row 142621 15 [3] (row 140003 29 [14,18,26] (leaf 139827 17 [10,12]) (leaf 140561 21 [])) (row 143743 23 [3] (leaf 143441 24 [2]) (leaf 143867 24 [8,12]))) (row 145351 25 [1,3,9,11,21] (row 144167 21 [4,6,16] (leaf 144103 24 [7,11]) (leaf 144383 33 [2,8,10,22])) (row 146683 17 [3,7,15] (leaf 145923 14 [4,8]) .nil))))
private def rowTree71 : Cache := (row 207439 19 [7] (row 190753 27 [23] (row 159721 14 [1,9] (row 150343 15 [3] (leaf 149503 38 [23]) (leaf 153851 16 [2,14])) (row 164469 10 [8] (leaf 164323 20 [7]) (leaf 186817 16 [5]))) (row 195967 23 [] (row 194911 22 [7] (leaf 194437 17 [9]) (leaf 195071 27 [6,22])) (row 205973 22 [6,18,20,22] (leaf 196583 21 [4,12]) (leaf 206047 20 [])))) (row 214889 15 [4,12] (row 209501 24 [2,10,18,22] (row 208407 13 [13] (leaf 207721 8 []) (leaf 208651 18 [9,15])) (row 210291 18 [6] (leaf 209747 11 []) (leaf 212533 11 [7]))) (row 216967 8 [] (row 215447 19 [14] (leaf 215443 23 []) (leaf 215629 21 [1])) (row 219459 15 [13] (leaf 216991 12 [1,5,11]) .nil))))
private def rowTree35 : Cache := row 146891 16 [2,6,14] rowTree70 rowTree71
private def rowTree17 : Cache := row 98047 29 [] rowTree34 rowTree35
private def rowTree8 : Cache := row 36527 17 [] rowTree16 rowTree17
private def rowTree72 : Cache := (row 288721 22 [5] (row 279287 14 [8,10] (row 226477 14 [1,9,13] (row 223087 23 [9,17] (leaf 222501 15 [1,2,3,5,9,13]) (leaf 223453 18 [7])) (row 262111 32 [1,21,31] (leaf 246083 13 [10,12]) (leaf 275617 22 [1,17,21]))) (row 286131 9 [2,9] (row 281543 8 [] (leaf 280961 23 [6,10]) (leaf 285877 17 [])) (row 287687 24 [] (leaf 287633 22 [2,8,20]) (leaf 288383 24 [2,20,24])))) (row 293983 23 [3,11] (row 290893 16 [] (row 288767 24 [12,22] (leaf 288751 25 []) (leaf 290701 16 [5,7,13])) (row 293311 20 [9] (leaf 292223 14 [10]) (leaf 293781 15 [2]))) (row 320981 16 [] (row 308507 21 [4,18] (leaf 294141 25 [5,11,13,23]) (leaf 319441 30 [5,9])) (row 334559 16 [] (leaf 331711 10 [3]) (leaf 335507 14 [12,14])))))
private def rowTree73 : Cache := (row 428117 23 [2,6,8,18] (row 393213 18 [10,18] (row 388111 28 [1,3,9,11,15] (row 376763 22 [12] (leaf 372871 25 [1]) (leaf 384977 27 [8,12,16,24])) (row 391711 27 [1,11,17,27] (leaf 388747 33 []) (leaf 393143 24 []))) (row 416293 12 [] (row 412141 19 [1,13] (leaf 410797 12 []) (leaf 413929 13 [1,3])) (row 419711 14 [2,10] (leaf 416433 14 [3]) (leaf 421683 14 [6,12])))) (row 434431 17 [] (row 430323 15 [4,10] (row 429823 17 [3] (leaf 429367 21 []) (leaf 429941 10 [2])) (row 431257 18 [] (leaf 431229 11 [4,11]) (leaf 432023 18 [2,8]))) (row 439121 21 [2,18] (row 435737 23 [2,4,22] (leaf 434491 17 [11]) (leaf 438511 20 [])) (row 444643 14 [] (leaf 444517 16 []) .nil))))
private def rowTree36 : Cache := row 336019 23 [11] rowTree72 rowTree73
private def rowTree74 : Cache := (row 563663 13 [6] (row 524221 32 [19,27] (row 452953 15 [] (row 448439 22 [12,16] (leaf 446833 19 [15]) (leaf 448509 24 [8,9,23])) (row 470047 17 [5,9] (leaf 461553 10 [4,10]) (leaf 479461 11 [1,5,11]))) (row 551921 23 [] (row 550483 12 [] (leaf 524287 34 [1,5,29]) (leaf 551233 28 [])) (row 558419 16 [] (leaf 553207 14 []) (leaf 558941 19 [6])))) (row 576703 17 [] (row 573763 25 [7] (row 571511 30 [10,18] (leaf 570991 14 [13]) (leaf 572259 18 [4,7])) (row 576031 22 [7,13,17,19] (leaf 575327 27 [8,20]) (leaf 576671 15 []))) (row 582167 15 [] (row 579583 21 [3,11] (leaf 577531 20 [1]) (leaf 582041 11 [])) (row 584651 19 [2] (leaf 584447 20 [10]) .nil))))
private def rowTree75 : Cache := (row 745741 29 [5,11,21,25,29] (row 642911 14 [] (row 597943 26 [] (row 587901 19 [2,3,7,9,17] (leaf 587891 14 []) (leaf 589711 20 [1,9])) (row 615403 13 [11] (leaf 606097 25 [13,25]) (leaf 628503 10 [8]))) (row 658703 20 [4,8,12,18] (row 656407 20 [1,9,13] (leaf 655321 22 [9,15]) (leaf 657511 11 [])) (row 669261 11 [1,3,7] (leaf 658751 11 []) (leaf 744727 22 [9,17])))) (row 783421 24 [3,19] (row 776221 28 [7,9,27] (row 769907 26 [2,8,12,14,16,20] (leaf 762889 27 [5,7,13,23]) (leaf 770047 28 [17,21])) (row 780161 18 [2,6] (leaf 777367 23 [1,9]) (leaf 780287 23 [8,18]))) (row 786431 30 [] (row 786271 38 [11,17,25] (leaf 783487 26 []) (leaf 786333 17 [7,15])) (row 822959 21 [8] (leaf 820843 14 []) .nil))))
private def rowTree37 : Cache := row 587563 12 [] rowTree74 rowTree75
private def rowTree18 : Cache := row 445001 10 [2,6] rowTree36 rowTree37
private def rowTree76 : Cache := (row 879173 13 [10] (row 839827 9 [1,9] (row 827857 17 [] (row 824281 17 [11] (leaf 824191 29 [11]) (leaf 826851 10 [9])) (row 832687 16 [9,13] (leaf 830887 10 [5]) (leaf 838003 19 [11]))) (row 857239 21 [1,9,17] (row 841727 15 [6,12] (leaf 840703 14 []) (leaf 854603 13 [])) (row 863061 22 [3,5,7,13,21] (leaf 862899 12 [3]) (leaf 871427 16 [8])))) (row 1040257 20 [17] (row 896927 22 [2,20] (row 892351 23 [7] (leaf 890003 11 [4,6,10]) (leaf 893593 19 [])) (row 958323 25 [3,24] (leaf 905833 20 [3]) (leaf 958343 17 [2,8]))) (row 1116359 12 [12] (row 1048573 35 [11,23] (leaf 1048447 30 [1,13,17]) (leaf 1104721 15 [15])) (row 1118613 19 [4,14] (leaf 1118489 9 []) (leaf 1119431 22 [])))))
private def rowTree77 : Cache := (row 1155061 18 [7] (row 1143889 26 [1,11,17,23] (row 1127311 20 [3,15,17] (row 1123387 32 [5,13,29] (leaf 1122223 12 []) (leaf 1127263 23 [15])) (row 1140967 10 [9] (leaf 1140079 19 []) (leaf 1143773 13 []))) (row 1153343 12 [6] (row 1149943 19 [3,15] (leaf 1147337 13 [10]) (leaf 1150531 17 [5])) (row 1154837 20 [12,18] (leaf 1153531 25 [19]) (leaf 1154931 24 [])))) (row 1173463 21 [] (row 1163381 18 [] (row 1162807 22 [1,21] (leaf 1155071 22 [2]) (leaf 1163263 16 [7])) (row 1169111 21 [10] (leaf 1164333 19 [4]) (leaf 1173313 29 [7]))) (row 1195813 19 [7] (row 1179421 15 [1,5] (leaf 1175133 20 [8,10,14,19]) (leaf 1186561 28 [13,17,23,25])) (row 1233959 11 [] (leaf 1202743 16 [3]) .nil))))
private def rowTree38 : Cache := row 1122167 19 [2,8,18] rowTree76 rowTree77
private def rowTree78 : Cache := (row 1554733 21 [7] (row 1307211 20 [3,5,9,11,14] (row 1277719 11 [] (row 1260929 12 [] (leaf 1259177 16 [4]) (leaf 1270127 9 [])) (row 1279991 18 [2] (leaf 1277791 20 []) (leaf 1287823 14 [3]))) (row 1317431 12 [2] (row 1314073 17 [15] (leaf 1312813 22 [11]) (leaf 1317363 12 [3,6])) (row 1491361 25 [9,17] (leaf 1317457 15 []) (leaf 1554607 14 [1])))) (row 1649983 6 [3] (row 1572511 39 [5,7,37] (row 1566847 23 [] (leaf 1564481 22 [22]) (leaf 1568767 31 [5,17])) (row 1572663 23 [20,22] (leaf 1572607 27 [13]) (leaf 1572861 24 [1,9,11,19]))) (row 1655763 14 [6,11,14] (row 1651933 12 [] (leaf 1650031 18 [1,15]) (leaf 1653699 14 [])) (row 1677017 9 [2] (leaf 1667129 9 []) .nil))))
private def rowTree79 : Cache := (row 1724927 24 [14] (row 1714477 20 [] (row 1699981 9 [1,5] (row 1679653 10 [] (leaf 1678847 18 [4]) (leaf 1682137 13 [])) (row 1712287 18 [1] (leaf 1710329 12 []) (leaf 1712467 19 [1]))) (row 1721289 18 [3,9,15] (row 1719763 12 [3] (leaf 1714533 18 [4,12,15,18]) (leaf 1720337 25 [16])) (row 1723583 15 [] (leaf 1723537 22 [21]) (leaf 1724533 14 [])))) (row 1766777 16 [4] (row 1732243 16 [15] (row 1726183 21 [] (leaf 1725981 22 [1,3,6,21]) (leaf 1728091 20 [])) (row 1742947 15 [] (leaf 1742821 15 [1,9]) (leaf 1756483 15 []))) (row 1784513 31 [18,24] (row 1780003 19 [7] (leaf 1770761 14 []) (leaf 1780007 17 [12])) (row 1793683 15 [3,11] (leaf 1787113 9 [3]) .nil))))
private def rowTree39 : Cache := row 1678843 19 [7] rowTree78 rowTree79
private def rowTree19 : Cache := row 1258619 12 [] rowTree38 rowTree39
private def rowTree9 : Cache := row 823159 17 [] rowTree18 rowTree19
private def rowTree4 : Cache := row 222259 11 [1,3] rowTree8 rowTree9
private def rowTree80 : Cache := (row 2286127 13 [] (row 2223007 25 [] (row 2080387 24 [5,13] (row 1876757 17 [4,8,10] (leaf 1793983 19 [3]) (leaf 1965963 13 [2,7])) (row 2190623 15 [14] (leaf 2096893 28 []) (leaf 2204863 15 [7]))) (row 2244197 18 [2,6,14] (row 2240333 15 [6] (leaf 2237223 19 [10]) (leaf 2242913 21 [])) (row 2252321 13 [] (leaf 2246407 19 []) (leaf 2254481 10 [6])))) (row 2309627 11 [8] (row 2292049 13 [3] (row 2290591 10 [7] (leaf 2287777 19 [1,9]) (leaf 2291969 11 [8])) (row 2301671 10 [10] (leaf 2300681 19 [18]) (leaf 2302577 10 []))) (row 2325613 26 [11] (row 2310141 15 [1,5] (leaf 2309721 6 [1]) (leaf 2318053 11 [])) (row 2332101 14 [10] (leaf 2328663 18 [4,8]) (leaf 2338031 22 [])))))
private def rowTree81 : Cache := (row 2635007 9 [2] (row 2469521 13 [2] (row 2351863 20 [] (row 2350461 16 [5,7,11] (leaf 2350263 10 [4,6]) (leaf 2350463 21 [4,20])) (row 2373247 26 [1] (leaf 2358813 14 [4,6]) (leaf 2405791 11 [1,9]))) (row 2555551 11 [7] (row 2514009 6 [1] (leaf 2470943 20 [4,6,10,14]) (leaf 2540117 15 [4,6])) (row 2621093 21 [6,8,10] (leaf 2571717 12 [4]) (leaf 2625383 21 [2,4,8,14,16,20])))) (row 3079627 22 [] (row 2677053 8 [] (row 2659597 13 [13] (leaf 2644069 8 []) (leaf 2676983 16 [])) (row 3006097 30 [5,25] (leaf 2680779 10 [4,8]) (leaf 3014633 13 [2,10]))) (row 3120517 11 [1] (row 3109087 19 [] (leaf 3104887 28 [1]) (leaf 3109213 22 [])) (row 3120771 14 [3,11,13,14] (leaf 3120643 16 []) .nil))))
private def rowTree40 : Cache := row 2338603 26 [] rowTree80 rowTree81
private def rowTree82 : Cache := (row 3359339 11 [8] (row 3265043 10 [8] (row 3145327 20 [9] (row 3135487 19 [5] (leaf 3128771 18 []) (leaf 3137153 17 [6,10,14])) (row 3145719 21 [1,11,13] (leaf 3145341 19 [1,7,18]) (leaf 3145721 27 [6]))) (row 3311431 20 [3,5,11] (row 3300061 15 [7,13] (leaf 3294559 19 [1,19]) (leaf 3311221 17 [5])) (row 3311807 10 [] (leaf 3311479 18 []) (leaf 3343073 16 [6,10,12])))) (row 3428881 19 [17] (row 3402457 13 [] (row 3366911 15 [] (leaf 3360767 12 [8]) (leaf 3373999 11 [11])) (row 3424573 13 [7] (leaf 3420237 13 [1,6]) (leaf 3424933 13 [7]))) (row 3446369 10 [4] (row 3439721 10 [] (leaf 3438569 23 [8]) (leaf 3440483 18 [8,14])) (row 3451593 9 [8] (leaf 3446977 18 [9]) .nil))))
private def rowTree83 : Cache := (row 3777531 12 [] (row 3559991 7 [] (row 3541331 16 [] (row 3485849 13 [] (leaf 3485641 16 [9,11]) (leaf 3507333 16 [8])) (row 3559683 11 [] (leaf 3550793 10 [2]) (leaf 3559937 10 [2,4]))) (row 3587439 7 [] (row 3578369 15 [] (leaf 3576343 8 []) (leaf 3587293 14 [])) (row 3587707 21 [5,17] (leaf 3587657 11 [6]) (leaf 3587711 16 [])))) (row 4474083 13 [6] (row 4194271 36 [3,15] (row 3833373 15 [12] (leaf 3833371 13 [1,9]) (leaf 3835639 14 [1,7,9])) (row 4445983 16 [] (leaf 4403131 12 [1,5]) (leaf 4464703 17 []))) (row 4492447 18 [] (row 4486693 10 [] (leaf 4480477 17 []) (leaf 4488667 17 [1])) (row 4502819 17 [12] (leaf 4502731 17 [3,15]) .nil))))
private def rowTree41 : Cache := row 3451961 11 [6] rowTree82 rowTree83
private def rowTree20 : Cache := row 3121087 24 [] rowTree40 rowTree41
private def rowTree84 : Cache := (row 4693443 13 [2,8] (row 4635823 13 [] (row 4605247 14 [] (row 4602569 12 [4] (leaf 4575553 15 [7,15]) (leaf 4603061 11 [])) (row 4620281 17 [] (leaf 4608209 24 [8,12]) (leaf 4620283 14 []))) (row 4663821 8 [] (row 4657217 15 [2] (leaf 4636663 14 [7]) (leaf 4657343 11 [2,6])) (row 4675871 18 [] (leaf 4664199 12 []) (leaf 4693061 7 [])))) (row 4849627 21 [17] (row 4746493 27 [7] (row 4700541 19 [3,10,11,18] (leaf 4700351 13 [2]) (leaf 4706301 17 [7,13,15,17])) (row 4811581 12 [1,5] (leaf 4811263 15 []) (leaf 4811647 23 []))) (row 5071237 11 [5] (row 4936111 14 [] (leaf 4936081 12 []) (leaf 5036341 19 [1,3,15])) (row 5119963 26 [] (leaf 5117081 15 []) (leaf 5135623 11 [])))))
private def rowTree85 : Cache := (row 6221857 9 [] (row 5352871 13 [9,11] (row 5228841 9 [7] (row 5210021 12 [6] (leaf 5143871 16 []) (leaf 5225413 10 [])) (row 5269723 10 [3] (leaf 5258263 17 []) (leaf 5312283 11 []))) (row 6151441 9 [3] (row 6004003 18 [] (leaf 5978143 16 [7]) (leaf 6011827 20 [])) (row 6160337 17 [8] (leaf 6152191 28 [3,5,11,17,23,27]) (leaf 6209773 24 [15])))) (row 6290679 19 [1,9,11] (row 6241161 9 [1,3,9] (row 6240907 23 [17] (leaf 6233351 20 [10,18]) (leaf 6241033 12 [])) (row 6273923 25 [4,12,22] (leaf 6267367 23 [5]) (leaf 6290047 22 [1]))) (row 6571869 11 [5,7] (row 6291437 23 [6,10,18] (leaf 6290681 18 []) (leaf 6565651 18 [])) (row 6589117 20 [5,9] (leaf 6581503 19 []) .nil))))
private def rowTree42 : Cache := row 5143431 18 [5,11,15] rowTree84 rowTree85
private def rowTree86 : Cache := (row 6890311 16 [] (row 6733823 10 [4] (row 6714299 14 [] (row 6686123 12 [2,6,10] (leaf 6672961 15 []) (leaf 6711767 11 [4,6])) (row 6724811 16 [] (leaf 6716287 19 []) (leaf 6728739 12 [3,7,12]))) (row 6848419 24 [5] (row 6795643 9 [] (leaf 6739221 11 []) (leaf 6804547 16 [])) (row 6877111 23 [3,9,19] (leaf 6849151 19 []) (leaf 6879161 18 [6,18])))) (row 7119741 14 [6,13] (row 7014093 19 [6] (row 6912001 10 [9] (leaf 6904451 17 []) (leaf 6971791 17 [5])) (row 7101203 14 [6,12] (leaf 7026641 23 []) (leaf 7110023 20 [8]))) (row 7157431 15 [7] (row 7120031 16 [] (leaf 7119743 10 [2]) (leaf 7148671 12 [3])) (row 7666679 12 [12] (leaf 7157503 11 [3]) .nil))))
private def rowTree87 : Cache := (row 9018291 13 [1,6] (row 8960407 18 [] (row 8902319 22 [16,20] (row 7863279 12 [8] (leaf 7671277 15 [9,13]) (leaf 8806261 13 [])) (row 8952763 17 [] (leaf 8934577 9 []) (leaf 8959861 12 [1]))) (row 8984527 10 [1,5] (row 8976787 17 [13] (leaf 8972653 6 [3]) (leaf 8977333 14 [])) (row 9004927 20 [] (leaf 9003991 14 [5,7]) (leaf 9017557 17 [])))) (row 9193741 21 [9] (row 9148661 10 [2] (row 9039487 14 [] (leaf 9018367 17 [5,17]) (leaf 9147937 14 [5])) (row 9168337 17 [5] (leaf 9162367 18 []) (leaf 9192991 8 [7]))) (row 9224191 18 [9] (row 9199543 20 [] (leaf 9198493 21 []) (leaf 9222503 16 [])) (row 9302431 16 [] (leaf 9228287 14 []) .nil))))
private def rowTree43 : Cache := row 7666741 15 [1,5,7] rowTree86 rowTree87
private def rowTree21 : Cache := row 6663817 16 [5] rowTree42 rowTree43
private def rowTree10 : Cache := row 4574341 13 [] rowTree20 rowTree21
private def rowTree88 : Cache := (row 9878083 11 [7] (row 9492991 22 [15] (row 9327639 10 [8] (row 9314661 16 [] (leaf 9314497 15 [1]) (leaf 9315401 8 [6])) (row 9388031 20 [] (leaf 9385931 15 [10]) (leaf 9412511 14 [2]))) (row 9749633 13 [] (row 9623161 12 [3,7] (leaf 9568183 15 []) (leaf 9623167 16 [13])) (row 9846547 17 [5,9] (leaf 9806597 12 [6,8]) (leaf 9871709 7 [])))) (row 10207371 10 [1,6,7] (row 10142347 11 [] (row 10072681 20 [1,7,15] (leaf 9883677 12 [12]) (leaf 10141927 13 [5])) (row 10160879 9 [4] (leaf 10142401 10 [9]) (leaf 10197829 14 [1,5,9]))) (row 10420477 16 [9] (row 10220219 8 [] (leaf 10211899 11 [7,11]) (leaf 10222111 32 [3,5])) (row 10471193 9 [4] (leaf 10438583 10 [2,4]) (leaf 10492189 15 [1,5])))))
private def rowTree89 : Cache := (row 12474893 15 [] (row 12058531 12 [] (row 10638253 7 [7] (row 10539247 30 [5,17,21] (leaf 10516453 15 [15]) (leaf 10540027 14 [])) (row 12048961 19 [1,17,19] (leaf 12007273 21 []) (leaf 12050431 22 [1]))) (row 12436729 13 [] (row 12302131 18 [] (leaf 12058601 11 []) (leaf 12319217 26 [8])) (row 12465941 11 [] (leaf 12451969 18 [3,13,17]) (leaf 12474367 13 [])))) (row 13182271 17 [15] (row 12540421 11 [3] (row 12534271 20 [13,17] (leaf 12484543 19 []) (leaf 12535807 30 [9])) (row 12581357 21 [20] (leaf 12580093 24 []) (leaf 12582813 21 [7,8,18]))) (row 13337921 14 [] (row 13196549 8 [4] (leaf 13187071 23 [1]) (leaf 13249297 16 [])) (row 13432439 16 [] (leaf 13415999 8 []) .nil))))
private def rowTree44 : Cache := row 10501531 19 [17] rowTree88 rowTree89
private def rowTree90 : Cache := (row 14239747 10 [] (row 13743553 19 [7,19] (row 13467647 13 [] (row 13458257 16 [] (leaf 13457287 10 [9]) (leaf 13458623 10 [])) (row 13590553 9 [] (leaf 13477341 15 [3]) (leaf 13620223 11 [11]))) (row 14165897 13 [2,6] (row 13808621 15 [10] (leaf 13757921 15 []) (leaf 13824627 19 [18])) (row 14229389 15 [8] (leaf 14228503 8 []) (leaf 14239479 9 [])))) (row 15351243 10 [4,6,7] (row 15195823 12 [3] (row 14351863 15 [] (leaf 14240183 10 []) (leaf 15109023 10 [])) (row 15293573 14 [] (leaf 15231523 8 []) (leaf 15333481 15 [9]))) (row 17780381 11 [6] (row 16777183 29 [] (leaf 16646017 22 [1,9]) (leaf 17524937 12 [8])) (row 17897807 14 [] (leaf 17884589 13 []) .nil))))
private def rowTree91 : Cache := (row 18410417 20 [8] (row 18018683 8 [8] (row 17969053 14 [] (row 17944831 22 [3,13,15] (leaf 17944573 15 []) (leaf 17956727 14 [6,10,14])) (row 17993537 14 [4] (leaf 17981503 17 [11]) (leaf 18010543 16 [11]))) (row 18271109 11 [] (row 18036581 18 [18] (leaf 18034747 12 [1]) (leaf 18241217 13 [4])) (row 18336641 18 [] (leaf 18295747 21 [1]) (leaf 18385231 16 [9])))) (row 18704057 15 [] (row 18480127 20 [] (row 18456573 17 [] (leaf 18445183 10 [7]) (leaf 18477721 12 [7])) (row 18629327 7 [] (leaf 18629319 16 [4,12,15]) (leaf 18643043 10 []))) (row 18775423 12 [] (row 18771967 12 [5,9] (leaf 18726977 16 [2]) (leaf 18773771 12 [10])) (row 18802101 12 [1,6,11] (leaf 18801403 20 [15]) .nil))))
private def rowTree45 : Cache := row 17904433 18 [] rowTree90 rowTree91
private def rowTree22 : Cache := row 13443071 11 [] rowTree44 rowTree45
private def rowTree92 : Cache := (row 21001151 11 [6,10] (row 20146831 16 [3,5,7,11] (row 19696953 9 [3,4,6] (row 19134103 15 [7] (leaf 18986881 21 [3]) (leaf 19692791 8 [])) (row 19768631 14 [14] (leaf 19697257 5 []) (leaf 20145361 14 [1]))) (row 20575487 11 [] (row 20481911 17 [10] (leaf 20265313 7 []) (leaf 20510153 8 [2,4])) (row 20840927 19 [4,12,18] (leaf 20821543 7 []) (leaf 20984377 16 [1])))) (row 23863711 18 [11] (row 21079991 9 [6] (row 21078527 14 [4,8] (leaf 21033343 15 []) (leaf 21078823 9 [])) (row 21472293 12 [2,4,6,11] (leaf 21444571 14 [7]) (leaf 22521011 11 [10]))) (row 24117179 16 [] (row 24097921 17 [] (leaf 24096451 18 [13]) (leaf 24100861 27 [17])) (row 24638387 19 [] (leaf 24412447 17 [9]) (leaf 24641489 23 [])))))
private def rowTree93 : Cache := (row 26744491 12 [3] (row 25161727 18 [] (row 25034561 20 [18] (row 24952831 21 [] (leaf 24948607 15 [5]) (leaf 24966167 20 [4,10])) (row 25083391 15 [5] (leaf 25072651 27 [1,3,21]) (leaf 25100287 24 [1]))) (row 26497123 15 [3] (row 26491447 19 [] (leaf 26158571 10 [6]) (leaf 26494463 15 [12])) (row 26588383 12 [11] (leaf 26552191 12 []) (leaf 26706957 9 [])))) (row 27219289 12 [] (row 26858289 12 [4,11,12] (row 26847151 10 [] (leaf 26744561 14 []) (leaf 26856103 14 [7,11])) (row 26861567 15 [2,4] (leaf 26861551 12 []) (leaf 26911009 28 [7,13]))) (row 27503699 8 [8] (row 27399487 8 [] (leaf 27219583 7 []) (leaf 27478597 11 [])) (row 27517487 13 [8] (leaf 27515651 15 [10]) .nil))))
private def rowTree46 : Cache := row 24887809 11 [3] rowTree92 rowTree93
private def rowTree94 : Cache := (row 28703743 11 [11] (row 28332103 15 [3] (row 27650221 12 [3] (row 27577153 18 [3] (leaf 27554203 6 [3]) (leaf 27598847 6 [2])) (row 28268431 11 [9] (leaf 28103321 20 [10]) (leaf 28332049 8 []))) (row 28594903 21 [11] (row 28478973 10 [] (leaf 28405961 12 []) (leaf 28555073 21 [10,14])) (row 28601983 12 [3] (leaf 28598923 9 []) (leaf 28699439 8 [])))) (row 35003359 11 [] (row 33288097 15 [] (row 30218043 11 [6] (leaf 28989019 7 []) (leaf 30637883 5 [])) (row 33548287 25 [] (leaf 33292033 16 []) (leaf 33554167 25 [5]))) (row 35846143 10 [] (row 35682047 7 [] (leaf 35049827 18 [4]) (leaf 35772223 12 [])) (row 35913727 21 [] (leaf 35909207 11 []) .nil))))
private def rowTree95 : Cache := (row 36803071 12 [] (row 36433823 18 [] (row 36011551 13 [3,13] (row 35948383 17 [] (leaf 35945323 16 [7,11]) (leaf 35983249 15 [1])) (row 36021847 15 [] (leaf 36020353 20 [19]) (leaf 36077567 24 []))) (row 36624641 10 [2,6] (row 36536249 15 [] (leaf 36482387 23 [6]) (leaf 36591493 14 [7,11])) (row 36673409 12 [] (leaf 36671377 12 [5]) (leaf 36673489 10 [5,7])))) (row 36901001 13 [2] (row 36829951 21 [5,15,17] (row 36820787 12 [6] (leaf 36816991 17 [1,5,7,11,13]) (leaf 36823889 13 [8])) (row 36873631 13 [5] (leaf 36830951 15 []) (leaf 36896767 17 []))) (row 37209727 9 [9] (row 36962257 13 [] (leaf 36962047 17 []) (leaf 37093093 13 [])) (row 37258561 19 [] (leaf 37228001 13 []) .nil))))
private def rowTree47 : Cache := row 35939209 14 [5] rowTree94 rowTree95
private def rowTree23 : Cache := row 27523673 12 [] rowTree46 rowTree47
private def rowTree11 : Cache := row 18803723 16 [4,14] rowTree22 rowTree23
private def rowTree5 : Cache := row 9312529 23 [] rowTree10 rowTree11
private def rowTree2 : Cache := row 1793829 14 [1,3] rowTree4 rowTree5
private def rowTree96 : Cache := (row 40223809 10 [] (row 37607421 14 [3] (row 37355907 10 [4] (row 37284563 16 [2] (leaf 37258751 12 []) (leaf 37335841 9 [])) (row 37604351 17 [10] (leaf 37602813 7 [3]) (leaf 37607407 12 []))) (row 38272951 20 [5,7,15] (row 37741471 13 [7,13] (leaf 37650043 9 []) (leaf 38268133 14 [])) (row 39180389 11 [4] (leaf 38273023 26 [19,23]) (leaf 39535087 15 [])))) (row 41884699 9 [3] (row 40290727 23 [5,17] (row 40290233 15 [14] (leaf 40275671 15 [6]) (leaf 40290721 22 [])) (row 40641871 13 [9] (leaf 40569007 12 []) (leaf 41754331 13 [3]))) (row 42006103 12 [7,11] (row 41968753 15 [7] (leaf 41940497 7 []) (leaf 41998871 7 [])) (row 42010343 12 [8,12] (leaf 42006127 12 []) (leaf 42050263 10 [])))))
private def rowTree97 : Cache := (row 50142241 15 [15] (row 49282931 20 [18] (row 49203337 15 [] (row 48103057 14 [] (leaf 42892463 12 [12]) (leaf 48892079 15 [8])) (row 49217527 16 [1] (leaf 49209343 30 []) (leaf 49277009 19 []))) (row 49938431 14 [] (row 49929161 9 [] (leaf 49747297 20 [13]) (leaf 49930303 12 [])) (row 50137111 15 [3,11,13,15] (leaf 50063201 15 []) (leaf 50138623 16 [])))) (row 52642847 8 [6] (row 50200573 18 [] (row 50200193 15 [2,8] (leaf 50145301 14 [3,9]) (leaf 50200543 20 [])) (row 50320351 15 [5,9,11] (leaf 50317313 9 []) (leaf 50331549 14 [1]))) (row 52983617 13 [10] (row 52798723 16 [3,11] (leaf 52753681 10 [5]) (leaf 52799189 13 [])) (row 53489099 6 [] (leaf 52988561 17 []) .nil))))
private def rowTree48 : Cache := row 42457087 12 [5] rowTree96 rowTree97
private def rowTree98 : Cache := (row 55699417 6 [] (row 54867601 23 [5,11,19] (row 53870527 16 [5] (row 53829911 26 [6] (leaf 53748691 13 [9]) (leaf 53834493 15 [2,7])) (row 54365071 11 [3,5] (leaf 54364411 8 []) (leaf 54439093 13 [3]))) (row 55081153 16 [7] (row 55015423 13 [] (leaf 54948217 14 [9]) (leaf 55016887 10 [])) (row 55154497 12 [1,5] (leaf 55151441 16 [6]) (leaf 55231251 12 [3,10,11])))) (row 57188503 15 [7] (row 56664133 14 [11] (row 56213431 12 [1,11] (leaf 56123401 23 []) (leaf 56663587 12 [1])) (row 56960951 17 [6] (leaf 56908213 16 [7]) (leaf 57110527 28 [13]))) (row 57259649 15 [] (row 57189733 11 [7,11] (leaf 57189367 12 [5,9]) (leaf 57194551 11 [])) (row 57397783 11 [3] (leaf 57394049 16 [16]) .nil))))
private def rowTree99 : Cache := (row 71818277 14 [10,14] (row 70093967 13 [8] (row 66576067 16 [5] (row 60143383 14 [] (leaf 60056177 9 [2,4]) (leaf 66572383 17 [])) (row 67108351 29 [3,15] (leaf 66584449 26 [23]) (leaf 70006351 17 [1]))) (row 71691527 7 [] (row 71591057 13 [8] (leaf 71218361 16 []) (leaf 71591133 15 [10])) (row 71779327 21 [21] (leaf 71695837 16 [1,5]) (leaf 71780491 12 [1,3])))) (row 73530607 14 [5] (row 72137249 14 [] (row 71878903 15 [] (leaf 71827319 12 []) (leaf 71966497 15 [])) (row 73155937 8 [] (leaf 72867901 11 [5]) (leaf 73441663 15 []))) (row 73653191 12 [] (row 73634047 17 [] (leaf 73543177 8 []) (leaf 73641809 14 [])) (row 73732049 19 [16] (leaf 73731967 14 []) .nil))))
private def rowTree49 : Cache := row 57409463 14 [2,8,12] rowTree98 rowTree99
private def rowTree24 : Cache := row 53631709 19 [11] rowTree48 rowTree49
private def rowTree100 : Cache := (row 76536631 17 [9] (row 74522447 9 [2] (row 73924467 17 [5] (row 73908017 12 [] (leaf 73785343 22 [3,7,15,19]) (leaf 73912529 15 [])) (row 74250677 10 [] (leaf 73924511 18 [6]) (leaf 74419711 10 [1,3]))) (row 75214847 18 [4] (row 74907907 19 [] (leaf 74816801 15 [14]) (leaf 75103683 7 [2])) (row 75938761 11 [9] (leaf 75300861 16 [3,9]) (leaf 76528513 17 [3])))) (row 83363689 12 [5] (row 80580419 15 [8] (row 79067581 14 [11] (leaf 76545829 21 [3,15,19]) (leaf 80443333 9 [7])) (row 81778141 8 [] (leaf 81776887 15 [1]) (leaf 83225767 8 []))) (row 84300389 10 [] (row 83998483 15 [] (leaf 83872111 13 []) (leaf 84152401 29 [5])) (row 85665219 16 [13] (leaf 84320183 11 []) (leaf 85784709 14 [1,4,11])))))
private def rowTree101 : Cache := (row 99615751 13 [3] (row 98434321 16 [7] (row 96468233 12 [] (row 96194737 13 [] (leaf 96186913 18 []) (leaf 96195103 16 [])) (row 97795969 19 [1,7,15] (leaf 97649791 16 []) (leaf 98400667 15 []))) (row 99356287 22 [] (row 98553971 19 [14] (leaf 98435053 19 []) (leaf 98554111 21 [1,5,9])) (row 99494467 16 [] (leaf 99356671 18 [7]) (leaf 99502849 13 [5,13])))) (row 100278271 21 [9,19] (row 100126211 15 [2,10] (row 99856417 9 [] (leaf 99745031 15 []) (leaf 99876737 14 [])) (row 100266031 12 [] (leaf 100138817 26 [12,16,22]) (leaf 100268101 13 [7]))) (row 100646911 16 [7] (row 100382767 14 [] (leaf 100323367 13 []) (leaf 100628483 14 [14])) (row 100662501 16 [1,3,15] (leaf 100650623 13 [4,6]) .nil))))
private def rowTree50 : Cache := row 96075043 13 [11] rowTree100 rowTree101
private def rowTree102 : Cache := (row 109714849 15 [1,5,15] (row 105965791 12 [] (row 105416911 13 [13] (row 104515793 12 [6] (leaf 104481329 11 []) (leaf 105304063 10 [])) (row 105596713 16 [3] (leaf 105581129 10 []) (leaf 105959071 14 []))) (row 107446267 13 [] (row 106703837 13 [] (leaf 105977489 12 []) (leaf 106829311 14 [13])) (row 108869353 11 [7] (leaf 107460607 11 []) (leaf 109585699 16 [])))) (row 113327173 16 [] (row 110597887 10 [] (row 110070791 9 [] (leaf 109914341 11 []) (leaf 110462783 15 [14])) (row 112405093 10 [3] (leaf 112276753 15 []) (leaf 112426861 15 [1,5]))) (row 114220543 16 [3] (row 113771783 13 [] (leaf 113328577 7 []) (leaf 114207113 9 [8])) (row 114367663 11 [] (leaf 114220927 13 [9]) .nil))))
private def rowTree103 : Cache := (row 143182847 19 [2] (row 120872181 13 [3,9] (row 114818303 15 [4,8] (row 114793303 13 [] (leaf 114519991 13 [3]) (leaf 114806623 10 [])) (row 114819069 17 [13,17] (leaf 114818853 8 [3,6]) (leaf 120872163 12 [3]))) (row 141500393 12 [12] (row 133168771 21 [11] (leaf 133152769 22 [5,11]) (leaf 141286559 9 [])) (row 142436531 21 [6,10] (leaf 142242857 13 []) (leaf 142436737 13 [1,13])))) (row 144149441 10 [] (row 143628607 23 [1,13,17] (row 143391673 15 [] (leaf 143260603 14 []) (leaf 143558647 20 [])) (row 143654501 14 [] (leaf 143637239 9 []) (leaf 143757937 12 []))) (row 146676237 9 [] (row 146498437 18 [] (leaf 145929689 13 []) (leaf 146597887 13 [])) (row 146694143 15 [10] (leaf 146692747 7 []) .nil))))
private def rowTree51 : Cache := row 114379831 13 [11] rowTree102 rowTree103
private def rowTree25 : Cache := row 100663097 17 [8,12] rowTree50 rowTree51
private def rowTree12 : Cache := row 73776337 13 [] rowTree24 rowTree25
private def rowTree104 : Cache := (row 149034817 11 [] (row 147831027 10 [] (row 147587071 11 [1] (row 147306101 13 [6] (leaf 147283711 16 [7,11]) (leaf 147324647 11 [2,10])) (row 147628029 10 [9] (leaf 147597997 6 [5]) (leaf 147652581 12 [1]))) (row 148373221 12 [] (row 147848191 12 [] (leaf 147847807 18 []) (leaf 147848793 10 [2,4,7])) (row 148839421 18 [5] (leaf 148477097 11 [2,8,10]) (leaf 148897663 9 [])))) (row 150208321 16 [11] (row 149633411 11 [] (row 149142821 11 [] (leaf 149138251 9 []) (leaf 149241891 12 [1])) (row 150177761 26 [] (leaf 149646017 18 []) (leaf 150184063 14 [7]))) (row 151869331 10 [] (row 150964027 17 [] (leaf 150601719 12 [3,4]) (leaf 151868251 5 [])) (row 151895047 19 [] (leaf 151887871 13 [1]) (leaf 153047683 16 [])))))
private def rowTree105 : Cache := (row 168628223 14 [] (row 163553773 12 [] (row 162279511 12 [3] (row 161174647 17 [] (leaf 153073189 15 [5]) (leaf 162279457 13 [])) (row 162558857 9 [] (leaf 162279583 9 []) (leaf 163406779 15 [3]))) (row 166727251 12 [1] (row 163856383 9 [3] (leaf 163732649 6 [4]) (leaf 164602803 14 [8])) (row 167749951 13 [] (leaf 167538337 11 []) (leaf 168627967 9 [])))) (row 192805441 14 [3,5] (row 190650367 15 [] (row 171331581 12 [5] (leaf 169769749 18 [13]) (leaf 171569417 21 [2])) (row 192389107 13 [13] (leaf 192127363 13 [11]) (leaf 192413329 13 [1]))) (row 197096191 6 [] (row 196845361 11 [9] (leaf 195591937 14 [1]) (leaf 196870111 23 [9,15])) (row 197130737 20 [] (leaf 197108221 18 []) .nil))))
private def rowTree52 : Cache := row 153064063 16 [3,7,11,15] rowTree104 rowTree105
private def rowTree106 : Cache := (row 200581207 9 [] (row 199753347 8 [2] (row 199233409 21 [] (row 198989569 7 [7] (leaf 198712831 20 [1]) (leaf 199005823 15 [])) (row 199708897 14 [13] (leaf 199621133 13 [6,8,12]) (leaf 199721089 13 [5]))) (row 200519821 7 [] (row 200253377 20 [] (leaf 199753471 21 [13,19]) (leaf 200277443 22 [4])) (row 200548351 16 [] (leaf 200523871 17 [7,15]) (leaf 200555743 19 [3])))) (row 210571021 7 [1,3] (row 201325001 17 [2] (row 200801921 11 [] (leaf 200800771 15 [5,9,13]) (leaf 201281407 21 [5])) (row 201326143 16 [] (leaf 201325053 9 [2]) (leaf 209553221 14 [2]))) (row 212706961 13 [] (row 210677503 17 [11] (leaf 210582419 11 []) (leaf 211976983 11 [11])) (row 214921079 10 [] (leaf 213955913 7 [2]) .nil))))
private def rowTree107 : Cache := (row 226656751 15 [3,7] (row 220324421 16 [] (row 219429697 16 [] (row 218920589 9 [] (leaf 217738579 9 []) (leaf 219149407 11 [])) (row 219918913 9 [] (leaf 219445081 7 []) (leaf 220070941 10 [1,7]))) (row 224453947 26 [] (row 220500367 12 [] (leaf 220324989 10 [1,9]) (leaf 220942151 13 [])) (row 226147409 12 [] (leaf 224853721 15 [1]) (leaf 226633151 14 [])))) (row 229637487 10 [] (row 227693069 13 [] (row 226972549 11 [11] (leaf 226656823 18 [11]) (leaf 227025187 7 [])) (row 229609893 7 [] (leaf 228725983 16 [7]) (leaf 229636607 18 [6,8,14]))) (row 282222463 9 [] (row 243094601 17 [] (leaf 229637851 14 [1]) (leaf 266305411 18 [1,17])) (row 284284927 12 [9] (leaf 282607249 20 [5,13,17]) .nil))))
private def rowTree53 : Cache := row 215337971 11 [] rowTree106 rowTree107
private def rowTree26 : Cache := row 198689087 12 [] rowTree52 rowTree53
private def rowTree108 : Cache := (row 288587743 13 [] (row 287124163 18 [15] (row 286487323 8 [] (row 284873473 12 [] (leaf 284873107 12 []) (leaf 286365329 15 [])) (row 286762621 11 [] (leaf 286748887 11 [1,5]) (leaf 286784989 12 [11]))) (row 287704063 11 [11] (row 287274341 13 [6] (leaf 287257213 10 [3]) (leaf 287539729 11 [11])) (row 288561457 6 [1] (leaf 288092407 12 []) (leaf 288585309 11 [3,5])))) (row 294928001 12 [] (row 292733983 14 [] (row 291859471 11 [] (leaf 288620177 12 []) (leaf 292186487 11 [2,4])) (row 294613607 13 [] (leaf 294566249 14 []) (leaf 294649013 19 [2]))) (row 295661913 13 [8,11] (row 295122943 16 [] (leaf 295040821 9 []) (leaf 295174141 10 [3,7])) (row 296954003 6 [2] (leaf 295662333 11 []) (leaf 298068861 14 [10])))))
private def rowTree109 : Cache := (row 307945471 8 [7] (row 300859367 15 [2] (row 300367937 14 [] (row 299634497 15 [14] (leaf 298483781 11 [10]) (leaf 300349601 11 [2])) (row 300834047 25 [6,10,18,24] (leaf 300416451 9 []) (leaf 300834813 9 [3]))) (row 303775741 12 [3,7,11] (row 301203073 12 [7] (leaf 300859567 19 [13]) (leaf 301932031 19 [13])) (row 306151423 31 [] (leaf 303792127 25 []) (leaf 306181783 12 [])))) (row 381820927 18 [] (row 327465107 12 [2,12] (row 324541663 17 [7] (leaf 316720307 6 [2]) (leaf 327107551 13 [1,5])) (row 337255903 17 [15] (leaf 335524351 12 []) (leaf 381300223 14 []))) (row 384780049 15 [3,7] (row 384302371 23 [21] (leaf 384253993 14 [3]) (leaf 384303103 17 [])) (row 384826657 22 [9] (leaf 384826291 16 []) .nil))))
private def rowTree54 : Cache := row 298070013 12 [4,10,12] rowTree108 rowTree109
private def rowTree110 : Cache := (row 401603459 20 [16] (row 398982407 16 [2,12,14] (row 397425151 19 [3,5,11] (row 393689971 12 [9] (leaf 391183873 14 []) (leaf 393739537 15 [])) (row 398011903 14 [] (leaf 397425661 22 [13]) (leaf 398932181 15 []))) (row 400506563 17 [4,6,12] (row 399506313 10 [3,4,10] (leaf 399195053 13 [10]) (leaf 400504843 14 [])) (row 401162407 11 [1] (leaf 401096887 11 []) (leaf 401208331 10 [5])))) (row 423825179 11 [] (row 421142041 13 [] (row 402603647 14 [12] (leaf 402513931 9 []) (leaf 402651967 23 [9,21])) (row 422389783 17 [11,15] (leaf 421215709 10 []) (leaf 423345877 16 [1]))) (row 430177757 21 [] (row 426816989 11 [] (leaf 423907753 14 [3]) (leaf 427310211 10 [1,3])) (row 435266833 11 [] (leaf 430675941 10 [5,9]) .nil))))
private def rowTree111 : Cache := (row 480439217 10 [4] (row 449109943 11 [7] (row 440976253 9 [] (row 440266303 11 [] (leaf 438906367 14 [9]) (leaf 440649977 12 [10])) (row 441850007 10 [] (leaf 441237457 12 []) (leaf 441902567 13 [8]))) (row 457517791 10 [7] (row 453290177 10 [] (leaf 449707441 18 [1,5]) (leaf 453313429 9 [])) (row 459275701 12 [3,5] (leaf 457628683 20 []) (leaf 463824859 10 [1,5])))) (row 574615127 11 [10] (row 570911281 9 [] (row 532672417 22 [] (leaf 532610821 15 [5,13]) (leaf 536866807 21 [17])) (row 573497773 12 [] (leaf 573045691 12 [5]) (leaf 573569431 10 [5]))) (row 577111537 9 [] (row 575737489 14 [1] (leaf 575032849 14 []) (leaf 576336643 21 [])) (row 585227263 14 [] (leaf 577239987 8 []) .nil))))
private def rowTree55 : Cache := row 436633643 8 [8] rowTree110 rowTree111
private def rowTree27 : Cache := row 385565281 7 [3,7] rowTree54 rowTree55
private def rowTree13 : Cache := row 284849951 13 [] rowTree26 rowTree27
private def rowTree6 : Cache := row 147078977 15 [2] rowTree12 rowTree13
private def rowTree112 : Cache := (row 600621457 23 [] (row 590282743 15 [] (row 589226933 12 [] (row 588775423 10 [] (leaf 588315907 9 []) (leaf 589182929 9 [])) (row 589298587 15 [] (leaf 589279231 14 [13]) (leaf 590005921 10 [1]))) (row 593492863 8 [] (row 590609681 14 [] (leaf 590346599 11 [4]) (leaf 591324663 11 [6])) (row 595357687 11 [1,5] (leaf 593859683 12 [6,8]) (leaf 596138493 12 [4])))) (row 612228103 12 [] (row 602406887 15 [] (row 602271713 30 [14] (leaf 602077183 14 []) (leaf 602400767 10 [4,8])) (row 607551487 16 [] (leaf 607551103 11 [7]) (leaf 607576063 11 [3]))) (row 654215101 20 [5] (row 626886223 11 [] (leaf 612366631 14 []) (leaf 650235301 19 [])) (row 670999807 13 [] (leaf 656766679 10 []) (leaf 685326263 11 [2,6])))))
private def rowTree113 : Cache := (row 798355423 13 [3] (row 781328257 11 [] (row 771129091 7 [7] (row 768604009 11 [5] (leaf 768511651 12 []) (leaf 769559731 18 [9])) (row 771610601 15 [] (leaf 771226177 13 []) (leaf 771745841 9 [2]))) (row 794851327 15 [9] (row 787478323 20 [3] (leaf 787343497 14 [9]) (leaf 788527601 23 [2])) (row 796926007 11 [] (leaf 795955609 9 []) (leaf 797964053 23 [10,14,22])))) (row 802285591 9 [9] (row 799014911 16 [10] (row 798489101 11 [6] (leaf 798388583 10 [4]) (leaf 798835969 10 [5])) (row 802193407 19 [] (leaf 801105761 23 [10]) (leaf 802224127 14 []))) (row 803102977 16 [] (row 802324813 14 [] (leaf 802321771 12 [9]) (leaf 802668511 10 [5])) (row 805300003 18 [15] (leaf 804978721 14 []) .nil))))
private def rowTree56 : Cache := row 763576831 14 [3] rowTree112 rowTree113
private def rowTree114 : Cache := (row 916151167 11 [1] (row 880763647 16 [] (row 858115549 14 [11] (row 838212883 16 [11,15] (leaf 805304831 18 [6,18]) (leaf 843407057 12 [])) (row 880273663 12 [3] (leaf 859394203 14 []) (leaf 880279529 9 []))) (row 911376381 9 [1,3] (row 884966723 14 [6] (leaf 882054463 8 [3]) (leaf 899414881 10 [])) (row 915107863 7 [7] (leaf 913764343 14 []) (leaf 915113911 11 [5])))) (row 1139493529 13 [9,11,13] (row 1073602561 11 [1] (row 927649717 13 [] (leaf 916159927 12 [9]) (leaf 962291929 10 [])) (row 1132003121 11 [2] (leaf 1073733343 20 [15]) (leaf 1137971689 11 [1]))) (row 1146090289 13 [] (row 1141821091 9 [3] (leaf 1141081171 12 [1]) (leaf 1145952571 13 [11,13])) (row 1152650563 10 [7] (leaf 1148469247 14 []) .nil))))
private def rowTree115 : Cache := (row 1182789631 10 [1,7] (row 1178590151 11 [] (row 1154479971 11 [2,10] (row 1154340147 8 [1,4] (leaf 1153188329 8 []) (leaf 1154478873 11 [3,7])) (row 1172783057 12 [] (leaf 1168745947 12 [5]) (leaf 1175068481 16 []))) (row 1180003651 8 [] (row 1179701503 14 [] (leaf 1178596051 10 [7]) (leaf 1179956191 10 [7])) (row 1180556497 20 [17] (leaf 1180170037 9 [5]) (leaf 1182601169 10 [])))) (row 1201519689 11 [8,11] (row 1192279937 13 [] (row 1188007771 8 [1,3] (leaf 1186985983 16 [7]) (leaf 1190715373 9 [])) (row 1197169663 8 [] (leaf 1197067097 9 []) (leaf 1201398977 7 []))) (row 1224596353 20 [] (row 1224512503 8 [] (leaf 1203336191 11 []) (leaf 1224579073 19 [3])) (row 1224734431 16 [] (leaf 1224734359 15 []) .nil))))
private def rowTree57 : Cache := row 1153187887 9 [] rowTree114 rowTree115
private def rowTree28 : Cache := row 805300007 14 [10] rowTree56 rowTree57
private def rowTree116 : Cache := (row 1539166753 10 [] (row 1344077431 11 [] (row 1308187841 9 [] (row 1298208097 8 [] (leaf 1289303263 18 [3]) (leaf 1298236087 12 [])) (row 1309972663 16 [] (leaf 1309860427 12 [5]) (leaf 1343960441 9 [2]))) (row 1361696101 10 [7,9] (row 1348970369 12 [] (leaf 1346354329 10 [7]) (leaf 1358822917 10 [])) (row 1530404737 10 [1,5] (leaf 1527277567 15 [5]) (leaf 1537022569 17 [3,15,17])))) (row 1592047489 15 [9] (row 1574961151 17 [7] (row 1542443527 10 [] (leaf 1539297457 13 [13]) (leaf 1542450883 9 [])) (row 1576865791 17 [5] (leaf 1576769489 10 []) (leaf 1577045849 10 []))) (row 1604452351 13 [] (row 1597671811 17 [11] (leaf 1596976679 11 []) (leaf 1604445943 15 [])) (row 1604842507 21 [] (leaf 1604640481 10 []) (leaf 1606405793 13 [8])))))
private def rowTree117 : Cache := (row 2147205121 12 [7] (row 1767404497 12 [9] (row 1610600421 6 [] (row 1610416127 8 [2] (leaf 1610283007 17 []) (leaf 1610600063 12 [])) (row 1755763231 17 [1,7,11] (leaf 1695645649 15 [1,3,11,13]) (leaf 1759174783 13 []))) (row 1837092847 8 [] (row 1798832081 15 [2,6,14] (leaf 1798828697 12 []) (leaf 1813254007 7 [5])) (row 2130702241 20 [] (leaf 1960945829 8 []) (leaf 2147074051 13 [1])))) (row 2282343391 12 [11] (row 2264006219 10 [] (row 2147483647 28 [] (leaf 2147477503 22 [15]) (leaf 2257854097 10 [])) (row 2278993537 15 [] (leaf 2278986691 12 [3,7]) (leaf 2282162341 8 []))) (row 2298474071 10 [] (row 2294266237 11 [] (leaf 2293809151 18 []) (leaf 2294266783 8 [])) (row 2301632321 8 [] (leaf 2300123689 7 []) .nil))))
private def rowTree58 : Cache := row 1610251231 13 [5] rowTree116 rowTree117
private def rowTree118 : Cache := (row 2449454191 14 [1,13] (row 2406672381 7 [5,7] (row 2359863241 11 [7] (row 2346976129 11 [7] (leaf 2338122959 6 []) (leaf 2357113867 17 [5])) (row 2365579261 10 [] (leaf 2360551243 10 []) (leaf 2394339137 10 []))) (row 2448903073 15 [] (row 2430205927 15 [] (leaf 2430187411 8 []) (leaf 2430205951 13 [1])) (row 2449024951 15 [1] (leaf 2449008643 12 []) (leaf 2449165183 7 [])))) (row 2745117623 11 [10] (row 2683999231 14 [9] (row 2593958971 15 [] (leaf 2482573237 7 []) (leaf 2633662391 14 [6])) (row 2692876831 14 [] (leaf 2688641023 14 [3]) (leaf 2741305051 16 [9]))) (row 3084529603 10 [] (row 3074400643 20 [] (leaf 3060809347 14 []) (leaf 3078240391 33 [19])) (row 3129469103 9 [] (leaf 3086983363 10 [7]) .nil))))
private def rowTree119 : Cache := (row 3209681953 12 [3] (row 3195539329 7 [] (row 3179401207 16 [13] (row 3154092497 9 [8] (leaf 3153731551 20 [3,9,13]) (leaf 3154110403 17 [7])) (row 3193432117 10 [] (leaf 3191865343 13 []) (leaf 3193438207 26 [1,25]))) (row 3208749151 13 [1,11] (row 3204441953 21 [10,16] (leaf 3204439087 12 []) (leaf 3208504801 10 [])) (row 3209166847 15 [1,5] (leaf 3209160727 11 []) (leaf 3209296267 17 [])))) (row 3444609151 8 [] (row 3221200127 9 [] (row 3220827647 10 [4] (leaf 3220545541 9 [5]) (leaf 3221200029 13 [4,11])) (row 3391291297 11 [] (leaf 3221219327 12 [2,6]) (leaf 3423306683 13 [2]))) (row 3597221657 11 [] (row 3522130151 9 [] (leaf 3511526461 18 [9]) (leaf 3529704257 12 [])) (row 3597659551 9 [] (leaf 3597653963 13 [10]) .nil))))
private def rowTree59 : Cache := row 3149392009 9 [1] rowTree118 rowTree119
private def rowTree29 : Cache := row 2305289939 7 [] rowTree58 rowTree59
private def rowTree14 : Cache := row 1289303167 12 [] rowTree28 rowTree29
private def rowTree120 : Cache := (row 4584338203 14 [] (row 4261412863 22 [] (row 3929917989 9 [3] (row 3631552681 14 [7] (leaf 3626494271 13 [10]) (leaf 3655073791 14 [])) (row 4260888607 11 [] (leaf 4260632449 16 []) (leaf 4261379209 12 [1,11]))) (row 4528012483 12 [] (row 4294434817 14 [] (leaf 4294148101 9 [5]) (leaf 4509556003 18 [])) (row 4557968801 10 [] (leaf 4528012553 8 []) (leaf 4581851009 12 [])))) (row 4713078737 9 [] (row 4610604451 8 [] (row 4600641169 8 [] (leaf 4596115319 6 []) (leaf 4603264451 13 [10])) (row 4706524399 7 [1] (leaf 4612782089 9 []) (leaf 4713066751 10 []))) (row 4762861471 8 [5] (row 4730212351 7 [5] (leaf 4722253009 21 [11]) (leaf 4762855423 12 [])) (row 4805889857 7 [] (leaf 4794154817 10 [6]) (leaf 4813357053 9 [4])))))
private def rowTree121 : Cache := (row 6298778011 15 [13] (row 4898937727 13 [] (row 4898049901 7 [1] (row 4860673921 13 [9,11] (leaf 4860664777 9 []) (leaf 4897796803 9 [3])) (row 4898413441 21 [17,21] (leaf 4898342047 11 []) (leaf 4898909623 8 []))) (row 6156702241 10 [] (row 5396496243 11 [2] (leaf 5116908733 10 [3]) (leaf 6108614647 15 [])) (row 6249586561 15 [13] (leaf 6157226161 19 []) (leaf 6258932237 13 [2])))) (row 6416739391 10 [] (row 6386876413 18 [7] (row 6358026211 8 [3,7] (leaf 6307454977 15 [1]) (leaf 6375468961 7 [1])) (row 6408105007 15 [] (leaf 6407722817 10 [8]) (leaf 6408845897 10 [10]))) (row 6417797167 8 [] (row 6417542017 7 [1] (leaf 6417498301 15 [5,9,11]) (leaf 6417544087 14 [5,9])) (row 6418315333 9 [] (leaf 6417809407 17 []) .nil))))
private def rowTree60 : Cache := row 4860411901 8 [] rowTree120 rowTree121
private def rowTree122 : Cache := (row 7194790501 11 [1] (row 6442432509 10 [9] (row 6441005023 15 [] (row 6418589473 8 [] (leaf 6418333693 14 [7]) (leaf 6440329381 9 [])) (row 6441664507 7 [5] (leaf 6441383939 17 []) (leaf 6442431487 16 [1]))) (row 6967458163 9 [] (row 6442450941 12 [5,9] (leaf 6442432511 10 [2]) (leaf 6747256409 12 [])) (row 7194439883 9 [4] (leaf 7042189303 8 []) (leaf 7194450103 8 [7])))) (row 8588345347 11 [] (row 7346129953 19 [] (row 7253036929 12 [] (leaf 7195328323 15 []) (leaf 7310147393 11 [])) (row 8522760577 8 [] (leaf 8522758417 7 []) (leaf 8522760703 8 []))) (row 9115937983 17 [] (row 8588877823 18 [] (leaf 8588861443 12 []) (leaf 9042661921 8 [])) (row 9202786303 15 [] (leaf 9177119101 16 []) .nil))))
private def rowTree123 : Cache := (row 12297675139 7 [1] (row 9444523903 9 [] (row 9423583369 15 [] (row 9339503057 12 [] (leaf 9221208169 10 []) (leaf 9400547657 8 [])) (row 9427068647 14 [8,10] (leaf 9426119921 9 []) (leaf 9441175201 6 [1,5]))) (row 10314426103 8 [] (row 9796632583 8 [] (leaf 9795640321 9 []) (leaf 9796817539 17 [5])) (row 10962606481 15 [] (leaf 10479781231 14 [1]) (leaf 12296180551 24 [23])))) (row 12614909953 10 [] (row 12516354317 12 [] (row 12314379289 15 [1,3] (leaf 12312221329 6 []) (leaf 12314476543 20 [19])) (row 12517884031 13 [7,9] (leaf 12516372097 12 [1]) (leaf 12599687167 24 []))) (row 12817695041 16 [] (row 12717621247 15 [1] (leaf 12717604831 31 [29]) (leaf 12717653887 11 [1])) (row 12838663531 17 [13,17] (leaf 12835070047 9 []) .nil))))
private def rowTree61 : Cache := row 9211805329 11 [] rowTree122 rowTree123
private def rowTree30 : Cache := row 6418333183 18 [] rowTree60 rowTree61
private def rowTree124 : Cache := (row 18231948169 6 [5] (row 14278229969 20 [] (row 12884877307 12 [] (row 12882526211 8 [] (leaf 12851245961 6 []) (leaf 12882796543 16 [11])) (row 14046199441 9 [] (leaf 13754957441 9 []) (leaf 14139200209 18 [11]))) (row 14640569239 8 [3] (row 14389567279 10 [3] (leaf 14387838181 8 [1]) (leaf 14506036663 11 [])) (row 17042530303 25 [] (leaf 14656990081 18 [1,11]) (leaf 17176674313 13 [11])))) (row 19595507713 10 [] (row 18857446631 7 [] (row 18350912989 15 [] (leaf 18240833089 14 []) (leaf 18823808461 9 [1,5])) (row 19253379007 12 [] (leaf 19249070251 11 []) (leaf 19591271299 15 [7]))) (row 25032744193 13 [7] (row 24679236193 8 [] (leaf 20959562461 11 [5]) (leaf 24695866889 10 [])) (row 25229852407 11 [] (leaf 25194985897 14 [9]) (leaf 25229852671 14 [1])))))
private def rowTree125 : Cache := (row 39187073953 17 [3,7,15] (row 25764036607 8 [1] (row 25551699967 14 [] (row 25470579361 8 [] (leaf 25435307773 11 [7]) (leaf 25530246407 6 [])) (row 25670115613 8 [] (leaf 25632420031 11 []) (leaf 25763987467 10 []))) (row 34355150881 10 [] (row 28505651269 11 [] (leaf 28054125859 10 []) (leaf 29240394751 11 [])) (row 36463757329 9 [] (leaf 34355273761 10 []) (leaf 38444392849 13 [1])))) (row 51404767489 10 [1] (row 50459704831 10 [] (row 48872880127 15 [] (leaf 43014275071 14 []) (leaf 48872882143 15 [])) (row 51342344191 12 [5] (leaf 51136954367 17 []) (leaf 51342474751 12 [5]))) (row 53785811899 11 [] (row 51539509183 12 [] (leaf 51528073213 15 []) (leaf 51539607551 15 [])) (row 57479920513 13 [] (leaf 56465236369 12 [1,7,9]) .nil))))
private def rowTree62 : Cache := row 25435242493 17 [] rowTree124 rowTree125
private def rowTree126 : Cache := (row 137421389857 9 [1] (row 78382479361 9 [] (row 68718952447 19 [] (row 68706353251 10 [] (leaf 58562361343 9 []) (leaf 68718821377 14 [9])) (row 76888785697 12 [5] (leaf 75427643743 12 [11]) (leaf 78372612163 7 []))) (row 102541560137 6 [] (row 100931600383 12 [3] (leaf 98507423743 9 []) (leaf 100931731409 17 [8])) (row 112930472737 16 [] (leaf 102693339103 11 [11]) (leaf 117573793793 7 [])))) (row 156766306231 10 [1] (row 147004055551 10 [1] (row 137437511683 9 [3] (leaf 137422045183 15 [3]) (leaf 137437872127 22 [13])) (row 156764809219 14 [] (leaf 155524923391 9 []) (leaf 156765857719 10 []))) (row 205621428223 14 [] (row 203814998389 14 [] (leaf 200286404561 8 []) (leaf 205083068513 10 [4])) (row 224737693567 11 [1] (leaf 222981930337 10 []) .nil))))
private def rowTree127 : Cache := (row 549687132289 8 [1] (row 313496591623 10 [] (row 274842255427 8 [] (row 272729643007 13 [13] (leaf 272729642881 8 [7]) (leaf 272730423169 15 [])) (row 294008111101 14 [11] (leaf 274842779647 11 []) (leaf 307553309617 10 []))) (row 412231663777 14 [] (row 410168594431 13 [13] (leaf 313532612461 11 [1]) (leaf 410169376577 14 [])) (row 449475387133 14 [] (leaf 412246600193 11 [8]) (leaf 467846316031 13 [5])))) (row 1341922075201 10 [] (row 1099373740291 9 [] (row 806379978751 12 [] (leaf 788126498449 13 [1]) (leaf 862777042249 9 [7])) (row 1099503239167 8 [] (leaf 1099376361463 13 [3]) (leaf 1254122061823 8 []))) (row 3297833653441 16 [9] (row 1644966719491 10 [] (leaf 1574105513251 11 []) (leaf 2199001759777 11 [9])) (row 8796067856383 16 [] (leaf 6573447443467 11 []) .nil))))
private def rowTree63 : Cache := row 225174344323 14 [] rowTree126 rowTree127
private def rowTree31 : Cache := row 58474921793 11 [] rowTree62 rowTree63
private def rowTree15 : Cache := row 12848993921 6 [] rowTree30 rowTree31
private def rowTree7 : Cache := row 3626121073 12 [7] rowTree14 rowTree15
private def rowTree3 : Cache := row 586773521 11 [6] rowTree6 rowTree7
private def rowTree1 : Cache := row 37258607 9 [8] rowTree2 rowTree3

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
bound, based on the path method of @studer and MatriX- in PR #42675.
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
namespace OMA.ElevenWideSuffix
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge ElevenReplayCap

def prune (s : Node) (x scan : ℕ) (xs : List ℕ) : Bool :=
  let v := cap (x::xs) s x scan
  decide (2^s.twos*v.numerator*(threshold+1)  <  s.denominator*v.denominator*(2*threshold))

def keep (s : Node) (hi scan : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => if hi < x || prune s x scan xs then [] else x :: keep s hi scan xs

private theorem no_prune {present a s S x xs scan} (r : Realizes present a s S)
    (ha : 262 ≤ a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p ≤ scan) : prune s x scan xs=false := by
  let v := cap (x::xs) s x scan
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  have h := cap_sound r.state cat r.nodup rfl (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (bounded_cost (r.state.total.le.trans r.small)) within
  change W  ≤  (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W  ≤  v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold  ≤  N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)  ≤  N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _  ≤  (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _  ≤  (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  rw [prune,decide_eq_false_iff_not]
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

private theorem mem_keep {present a s S hi scan p} (r : Realizes present a s S)
    (ha : 262 ≤ a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hiP : p ≤ hi) (wide : hi ≤ scan)
    (xs : List ℕ) (mem : p∈xs) (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) scan) :
    p ∈ keep s hi scan xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    have ord := List.pairwise_cons.mp cat.order
    have xp : x ≤ p := by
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

def run (present : Bool) (scale : ℕ) : ℕ → Node → Bool
  | 0, _ => false
  | k+1,s =>
    let N := 2^s.twos
    let D := s.denominator
    let hi := ceiling s
    let scan := max hi (scale*hi)
    if 2*D ≤ N then true else
    if threshold*(2*D-N) ≤ N || 2^128 ≤ scan+1 then false else
    (keep s hi scan (choices present s (floor s) scan)).all (fun p => run present scale k (after s p))

/-- A successful replay excludes the underlying exact balance at any scale. -/
theorem run_sound {present a s S} (ha : 262 ≤ a) (scale fuel : ℕ)
    (r : Realizes present a s S) : run present scale fuel s ≠ true := by
  induction fuel generalizing s S with
  | zero => simp [run]
  | succ k ih =>
    intro yes
    have below := below_two r ha
    simp only [run,not_le_of_gt below,if_false] at yes
    let hi := ceiling s
    let scan := max hi (scale*hi)
    have big : hi ≤ scan := le_max_left _ _
    change (if decide (threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos) || decide (2^128 ≤ scan+1)
      then false else (keep s hi scan (choices present s (floor s) scan)).all _) = true at yes
    by_cases bad : threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos ∨ 2^128 ≤ scan+1
    · simp only [Bool.or_eq_true,decide_eq_true_eq,if_pos bad,Bool.false_eq_true] at yes
    have gap : 2^s.twos  <  threshold*(2*s.denominator-2^s.twos) := by omega
    have limit : scan+1 < 2^128 := by omega
    simp only [Bool.or_eq_true,decide_eq_true_eq,if_neg bad] at yes
    obtain ⟨p,hchoice,hp,least,short⟩ := next_live r ha below gap (show ceiling s+1 < 2^128 by change hi+1 < _; omega)
    obtain ⟨lower,upper⟩ := choice_bounds hchoice
    have up : p ≤ scan := upper.trans big
    have within := mem_candidates r.state hp least s.openPrimes r.nodup rfl lower up limit.le
    have mem := choice_mem r hp within short
    have cat := choices_catalog (present:=present) r.state r.nodup (r.first_two.trans (le_max_left _ _))
      (fun q hq => lower.trans (least q hq)) limit (fun q hq raw sh => choice_mem r hq raw sh)
    have child := List.all_eq_true.mp yes p (mem_keep r ha hp least upper big _ mem cat)
    exact ih (after_realizes r hp least short) child

end OMA.ElevenWideSuffix

/- Independent kernel-checked checkpoints for the extended-horizon pair search. -/
namespace OMA.ElevenWideSuffix
open ElevenCensusReplay hiding run children one_layer link cutRun cut_sound

def children (present : Bool) (scale : ℕ) (s : Node) : Option (List Node) :=
  let N := 2^s.twos
  let D := s.denominator
  let hi := ceiling s
  let scan := max hi (scale*hi)
  if 2*D ≤ N then some [] else
  if threshold*(2*D-N) ≤ N || 2^128 ≤ scan+1 then none else
  some ((keep s hi scan (choices present s (floor s) scan)).map (after s))

theorem one_layer (present : Bool) (scale k : ℕ) (s : Node) :
    run present scale (k+1) s =
      ((children present scale s).map (fun xs => xs.all (run present scale k))).getD false := by
  simp only [run, children]
  split
  · rfl
  · split
    · rfl
    · simp [List.all_map, Function.comp_def]

def cutRun (present : Bool) (scale : ℕ) (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0,s => refs.contains (0,s)
  | k+1,s => if refs.contains (k+1,s) then true else
      match children present scale s with
      | none => false
      | some xs => xs.all (cutRun present scale refs k)

theorem cut_sound {present : Bool} {scale : ℕ} {refs : List (ℕ × Node)}
    (known : ∀z∈refs,run present scale z.1 z.2=true) :
    ∀ k s, cutRun present scale refs k s=true → run present scale k s=true := by
  intro k
  induction k with
  | zero =>
    intro s h
    exact known (0,s) (by simpa [cutRun] using h)
  | succ k ih =>
    intro s h
    by_cases seen : (k+1,s)∈refs
    · exact known _ seen
    · have skip : refs.contains (k+1,s)=false := by simpa using seen
      cases next : children present scale s with
      | none => simp only [cutRun,skip,Bool.false_eq_true,if_false,next] at h
      | some xs =>
        rw [one_layer,next]
        apply List.all_eq_true.mpr
        have all : xs.all (cutRun present scale refs k)=true := by
          simpa only [cutRun,skip,Bool.false_eq_true,if_false,next] using h
        exact fun q hq => ih q (List.all_eq_true.mp all q hq)

end OMA.ElevenWideSuffix

namespace OMA.ElevenPair2347
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

/-- The pair consumes two threes and leaves all three primes available as children. -/
def root (parts : List ℕ) : Node := ⟨[37,23,47],parts,257*3^3*37*23*47,29,48⟩

private theorem partition_three (R : Finset ℕ) (total : ∑ r ∈ R, cost r = 3) :
    encode (partition R) = [3] ∨ encode (partition R) = [2,1] ∨
      encode (partition R) = [1,1,1] := by
  have hv := (partition_value R (bounded_cost (by omega))).trans total
  generalize partition R = v at hv ⊢
  obtain ⟨s,t,u,f,g⟩ := v
  change s+2*t+3*u+4*f+5*g=3 at hv
  have h : (s=0 ∧ t=0 ∧ u=1 ∧ f=0 ∧ g=0) ∨
      (s=1 ∧ t=1 ∧ u=0 ∧ f=0 ∧ g=0) ∨ (s=3 ∧ t=0 ∧ u=0 ∧ f=0 ∧ g=0) := by
    have hf : f=0 := by omega
    have hg : g=0 := by omega
    by_cases hu : u=0
    · by_cases ht : t=0
      · right; right; omega
      · right; left; omega
    · left; omega
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide

private theorem encoded_counts {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 3)
    (j : ℕ) (hj : 0<j) : (encode (partition R)).count j = count R j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count R j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hr,eq⟩ := Finset.mem_filter.mp hr
      exact ne (cost r) (bounded_cost (by omega : ∑ r∈R,cost r≤5) r hr) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

private theorem realized {a : ℕ} {R : Finset ℕ}
    (pr : ∀ r ∈ R, 47<r ∧ r.Prime ∧ r≠2 ∧
      r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ))
    (bal : (2^a+1)*2^29*(∏ r ∈ R,(r+1))=2^(a+1)*(3^3*257*37*23*47)*(∏ r ∈ R,r))
    (no257 : ∀r∈R, ¬257∣r+1) (total : ∑r∈R,cost r=3) :
    Realizes true a (root (encode (partition R))) R := by
  let parts := encode (partition R)
  have kinds := partition_three R total
  have complete : parts.sum=3 := by
    rcases kinds with h|h|h <;> simp [parts,h]
  have positive : 0∉parts := by
    rcases kinds with h|h|h <;> simp [parts,h]
  let O := ([37,23,47] : List ℕ).toFinset
  have den : denominator 3 O=3^3*257*37*23*47 := by decide
  have state : State a 29 3 O R := by
    refine ⟨?_,fun r hr => ⟨(pr r hr).2.1,by have := (pr r hr).1; omega⟩,?_,no257,total,?_⟩
    · intro r hr
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> decide
    · apply disjoint_left.mpr
      intro r hr hR
      have hlt := (pr r hR).1
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      omega
    · simpa only [den] using bal
  have fixed : Disjoint (excluded true).toFinset R := by
    apply disjoint_left.mpr
    intro r hr hR
    exact (pr r hR).2.2.2 ((show (excluded true).toFinset ⊆
      ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) hr)
  change Realizes true a (root parts) R
  refine ⟨?_,?_,(by decide : ([37,23,47] : List ℕ).Nodup),positive,encoded_counts total,?_,?_,fixed,(by decide : 2≤48)⟩
  · change State a 29 parts.sum O R
    rwa [complete]
  · change 257*3^3*37*23*47=denominator parts.sum O
    rw [complete,den]; decide
  · change parts.sum≤5; omega
  · intro r hr; exact (pr r hr).1

/-- The three root evaluations alone imply the exact registered H3 proposition. -/
theorem from_runs {fuel3 fuel21 fuel111 : ℕ}
    (h3 : run true fuel3 (root [3]) = true)
    (h21 : run true fuel21 (root [2,1]) = true)
    (h111 : run true fuel111 (root [1,1,1]) = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1.H3 := by
  refine ⟨261,?_⟩
  intro a R _ ha _ pr bal blocked total
  have r := realized pr bal (fun p hp => (blocked p hp).2.2) total
  exfalso
  rcases partition_three R total with h|h|h <;> rw [h] at r
  · exact ElevenReplayCap.closed_of_replay ha _ _ _ h3 r
  · exact ElevenReplayCap.closed_of_replay ha _ _ _ h21 r
  · exact ElevenReplayCap.closed_of_replay ha _ _ _ h111 r

/-- The original replay may be retained for the first two partitions. The all-ones
case uses the sound suffix search with its fourfold supplier horizon. -/
theorem from_wide {fuel3 fuel21 fuel111 : ℕ}
    (h3 : ElevenCensusReplay.run true fuel3 (root [3]) = true)
    (h21 : ElevenCensusReplay.run true fuel21 (root [2,1]) = true)
    (h111 : ElevenWideSuffix.run true 4 fuel111 (root [1,1,1]) = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1.H3 := by
  refine ⟨261,?_⟩
  intro a R _ ha _ pr bal blocked total
  have r := realized pr bal (fun p hp => (blocked p hp).2.2) total
  exfalso
  rcases partition_three R total with h|h|h <;> rw [h] at r
  · exact ElevenReplayCap.closed_of_replay ha _ _ _ h3 r
  · exact ElevenReplayCap.closed_of_replay ha _ _ _ h21 r
  · exact ElevenWideSuffix.run_sound ha 4 _ r h111

end OMA.ElevenPair2347

namespace OMA.ElevenPairSlices
open OMA.ElevenCensusReplay

private abbrev Point := ℕ × Node

private abbrev Pass (wide : Bool) (p : Point) :=
  (if wide then ElevenWideSuffix.run true 4 p.1 p.2 else run true p.1 p.2) = true

private abbrev Slice (wide : Bool) (refs : List Point) (p : Point) :=
  (if wide then ElevenWideSuffix.cutRun true 4 refs p.1 p.2 else cutRun true refs p.1 p.2) = true

private theorem linkSlices (wide : Bool) (p : Point) (refs : List {z : Point // Pass wide z})
    (ok : Slice wide (refs.map Subtype.val) p) : Pass wide p := by
  have known : ∀z∈refs.map Subtype.val, Pass wide z := by
    intro z hz
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    exact r.property
  cases wide
  · exact cut_sound (refs:=refs.map Subtype.val) known p.1 p.2 ok
  · exact ElevenWideSuffix.cut_sound (scale:=4) (refs:=refs.map Subtype.val) known p.1 p.2 ok

private theorem exactNarrow {p : Point} {fuel : ℕ} {s : Node} (eq : p=(fuel,s)) (h : Pass false p) :
    run true fuel s=true := by
  subst p
  exact h

private theorem exactWide {p : Point} {fuel : ℕ} {s : Node} (eq : p=(fuel,s)) (h : Pass true p) :
    ElevenWideSuffix.run true 4 fuel s=true := by
  subst p
  exact h


private def q3_0 : Point := (72,⟨[73,6781,8191,69151,131071],[],9444777505002489235451,74,131072⟩)
private def q3_1 : Point := (72,⟨[73,8191,69151,216991],[],2305860848932879991,62,216992⟩)
private def q3_2 : Point := (73,⟨[73,2161,6781,8191,131071],[],295153565216849781461,69,131072⟩)
private def q3_3 : Point := (75,⟨[73,2161,3391,8191],[],1126096130231801,51,8192⟩)
private def q3_4 : Point := (77,⟨[47,53,73,1471],[],68745200621,37,1472⟩)
private def q3_5 : Point := (77,⟨[53,73,2161],[],2148753613,32,2162⟩)
private def q3_6 : Point := (78,⟨[37,23,47,53,127],[],69189490399,37,128⟩)
private def q3_7 : Point := (79,⟨[37,23,47,53],[],544799137,30,54⟩)
private def q3_8 : Point := (80,⟨[37,23,47],[3],277539183,29,48⟩)
private def q21_0 : Point := (75,⟨[23,73,283,2251],[],274881650599,39,2252⟩)
private def q21_1 : Point := (68,⟨[751,1471,24571,149503,524287,579583,4194271],[],1329228633130191528975743887899848651,121,4194272⟩)
private def q21_2 : Point := (71,⟨[283,751,1471,24571,131071,149503],[],38685794534995844366771273,86,149504⟩)
private def q21_3 : Point := (73,⟨[73,283,751,1471,16381],[1],288241622500216389,59,16382⟩)
private def q21_4 : Point := (70,⟨[73,1697,6007,94207,131071,262111],[],618971270777798850903832273,90,262112⟩)
private def q21_5 : Point := (72,⟨[23,73,1697,6007,8191,131071],[],4722444172822560120857,73,131072⟩)
private def q21_6 : Point := (72,⟨[73,1697,6007,8191,94207],[],147575939820566855503,68,94208⟩)
private def q21_7 : Point := (68,⟨[283,6007,8191,9343,70621,131071,524287],[],162259461617262090822481082374457,108,524288⟩)
private def q21_8 : Point := (69,⟨[283,6007,8191,9343,70621,131071],[],309485952574185686127027911,89,131072⟩)
private def q21_9 : Point := (70,⟨[283,6007,8191,9343,70621],[],2361208448659014474041,72,70622⟩)
private def q21_10 : Point := (72,⟨[283,2207,6007,8191,9343],[],73790898545623043347,67,9344⟩)
private def q21_11 : Point := (75,⟨[73,283,751,1471],[1],17596094408169,45,1472⟩)
private def q21_12 : Point := (75,⟨[23,73,751,1697],[],549927703841,40,1698⟩)
private def q21_13 : Point := (76,⟨[23,73,283,751],[1],275125881297,39,752⟩)
private def q21_14 : Point := (71,⟨[733,6007,20731,262111],[1],18446818878024597141,65,262112⟩)
private def q21_15 : Point := (72,⟨[733,6007,8191,20731],[1],576465289247301621,60,20732⟩)
private def q21_16 : Point := (73,⟨[71,73,733,6007,6143],[],36029352233801723,56,6144⟩)
private def q21_17 : Point := (66,⟨[733,6143,20731,524287,2096893,4194271,6152191],[],680564860982917542531827124212228963923,130,6152192⟩)
private def q21_18 : Point := (68,⟨[733,751,20731,131071,524287,1048447,1572607],[],332307141436326274917146262449862113,119,1572608⟩)
private def q21_19 : Point := (69,⟨[733,751,6143,8191,20731,131071,1048573],[],20282431200203251496811907990819,105,1048574⟩)
private def q21_20 : Point := (71,⟨[733,751,6143,8191,20731,131071],[],19342889050360109879628703,85,131072⟩)
private def q21_21 : Point := (68,⟨[71,733,751,8191,131071,149503,524287,786271],[],664615058654901182348473036483190491,120,786272⟩)
private def q21_22 : Point := (69,⟨[71,733,751,8191,24571,131071,149503,524287],[],20769246997803018236058980910434791,115,524288⟩)
private def q21_23 : Point := (68,⟨[733,751,24571,131071,331711,524221],[],79228378538884961939422395101,97,524222⟩)
private def q21_24 : Point := (66,⟨[73,751,131071,524221,524287,786271,832687],[],332307451273420577675944804494236699,119,832688⟩)
private def q21_25 : Point := (67,⟨[71,73,733,751,131071,524221,524287,786271],[],20769240646992960288787017763329511,115,786272⟩)
private def q21_26 : Point := (69,⟨[71,73,733,751,24571,131071,524221],[],1237947146663935647994869853,91,524222⟩)
private def q21_27 : Point := (70,⟨[71,73,733,751,24571,131071,262111],[],618974754081257402186450623,90,262112⟩)
private def q21_28 : Point := (70,⟨[71,733,751,8191,24571,131071,149503],[],39614270424029240160558970393,96,149504⟩)
private def q21_29 : Point := (71,⟨[71,73,733,751,8191,24571,131071],[],19343034861869892455140063,85,131072⟩)
private def q21_30 : Point := (72,⟨[71,73,733,751,8191,24571],[],147576770314332632353,68,24572⟩)
private def q21_31 : Point := (74,⟨[71,73,733,751,8191],[1],18018408324569529,55,8192⟩)
private def q21_32 : Point := (74,⟨[71,73,733,6007],[1],17595320967183,45,6008⟩)
private def q21_33 : Point := (74,⟨[71,73,733,751,6143],[],4504418766037139,53,6144⟩)
private def q21_34 : Point := (76,⟨[47,71,73,367,383],[],8799885641377,44,384⟩)
private def q21_35 : Point := (73,⟨[71,73,1471,1531,6007],[],18020209161215917,55,6008⟩)
private def q21_36 : Point := (73,⟨[23,71,73,3061,6007],[],563330323807451,50,6008⟩)
private def q21_37 : Point := (75,⟨[23,71,73,751,1531],[],35225510509853,46,1532⟩)
private def q21_38 : Point := (77,⟨[23,47,71,73,191],[],275025772601,39,192⟩)
private def q21_39 : Point := (77,⟨[47,71,73,367],[1],68928608157,37,368⟩)
private def q21_40 : Point := (77,⟨[23,47,71,73,383],[],551491470713,40,384⟩)
private def q21_41 : Point := (71,⟨[37,71,127,1093,6007,131071,524287],[],38685695856234805740925831,86,524288⟩)
private def q21_42 : Point := (65,⟨[751,1093,131071,262111,1048573,1163263,2405791],[],21267652901126219765656741867141903679,125,2405792⟩)
private def q21_43 : Point := (68,⟨[71,751,1093,75181,131071,524221],[],77371442972332046013597691,87,524222⟩)
private def q21_44 : Point := (72,⟨[71,751,1093,8191,37591],[],4611820292850923701,63,37592⟩)
private def q21_45 : Point := (68,⟨[71,751,1093,131071,150343,1048573],[],309485329262923784404574449,89,1048574⟩)
private def q21_46 : Point := (73,⟨[71,751,1093,9397],[],140747535110737,48,9398⟩)
private def q21_47 : Point := (72,⟨[283,367,27823,131071,388111],[],37779146622102950653451,76,388112⟩)
private def q21_48 : Point := (72,⟨[191,283,27823,131071,372871],[],18889571321792203922803,75,372872⟩)
private def q21_49 : Point := (69,⟨[47,191,367,75181,524287,579583,4194271],[],81129673136548251972889668964973,107,4194272⟩)
private def q21_50 : Point := (69,⟨[191,283,367,131071,524287,770047,2405791],[],649037547035378787105660415676203,110,2405792⟩)
private def q21_51 : Point := (70,⟨[47,191,367,75181,131071,524287,579583],[],2535302889985057220751501703373,102,579584⟩)
private def q21_52 : Point := (70,⟨[191,283,367,75181,131071,524287,770047],[],20282431775522816650902200445073,105,770048⟩)
private def q21_53 : Point := (71,⟨[47,191,283,367,75181,131071,524287],[],1237943000166966928762015073,91,524288⟩)
private def q21_54 : Point := (72,⟨[47,191,283,367,75181,131071],[],2361193392487257797279,72,131072⟩)
private def q21_55 : Point := (74,⟨[127,191,283,367,27823],[],18014684771607547,55,27824⟩)
private def q21_56 : Point := (76,⟨[37,23,47,127,191,283],[],70564141972399,47,284⟩)
private def q21_57 : Point := (64,⟨[47,283,733,6121,131071,524287,2096893,4811647],[],10633824816132428097681048710468513467,124,4811648⟩)
private def q21_58 : Point := (65,⟨[47,283,733,6121,37591,131071,524287,2096893],[],83076773641797518525346581342152051,117,2096894⟩)
private def q21_59 : Point := (65,⟨[283,6121,37591,131071,524287,1048447,2204863],[],2658456818620796533121287105282324277,122,2204864⟩)
private def q21_60 : Point := (66,⟨[283,733,6121,8191,37591,131071,524287,770047],[],5316914215258339752225174114359047937,123,770048⟩)
private def q21_61 : Point := (66,⟨[47,283,733,6121,37591,131071,524287,1048447],[],41538406630391575967559645231509329,116,1048448⟩)
private def q21_62 : Point := (66,⟨[47,283,733,6121,8191,37591,131071,1048573],[],649037603674254996673123433591923,110,1048574⟩)
private def q21_63 : Point := (65,⟨[6121,37591,131071,579583,1048447,2204863],[],10384598837459335853172823850341871,114,2204864⟩)
private def q21_64 : Point := (66,⟨[47,733,6121,37591,131071,579583,1048447],[],162259430426884382148757974744067,108,1048448⟩)
private def q21_65 : Point := (67,⟨[47,733,6121,8191,37591,131071,579583],[],1267653009285743556117263506051,101,579584⟩)
private def q21_66 : Point := (67,⟨[47,283,733,6121,8191,37591,131071,524287],[],324519111323259448260409018377937,109,524288⟩)
private def q21_67 : Point := (67,⟨[47,283,733,6121,37591,524221],[],302233126988453652089011,79,524222⟩)
private def q21_68 : Point := (68,⟨[47,283,733,6121,8191,37591,131071],[],618972263899847694603163951,90,131072⟩)
private def q21_69 : Point := (68,⟨[283,6121,8191,37591,137803],[],18889541461165073572793,75,137804⟩)
private def q21_70 : Point := (68,⟨[47,283,733,6121,37591,262111],[],151116851763036153078001,78,262112⟩)
private def q21_71 : Point := (67,⟨[37,47,733,6121,71881,131071,262111],[],4951822057447772622633400879,93,262112⟩)
private def q21_72 : Point := (67,⟨[37,6121,8191,71881,131071,137803],[],618975626948252505080019047,90,137804⟩)
private def q21_73 : Point := (68,⟨[37,47,733,6121,8191,71881,131071],[],154745029672752023196241999,88,131072⟩)
private def q21_74 : Point := (69,⟨[127,283,733,6121,8191,27823],[],9444751063064942455913,74,27824⟩)
private def q21_75 : Point := (69,⟨[47,283,733,6121,8191,37591],[],4722419634395462723281,73,37592⟩)
private def q21_76 : Point := (64,⟨[47,283,733,24481,37591,1048573,4194271],[],10141205487338988924212885812933,104,4194272⟩)
private def q21_77 : Point := (66,⟨[47,283,733,24481,37591,131071,524287],[],158456524635109401354678636727,98,524288⟩)
private def q21_78 : Point := (69,⟨[37,47,127,283,733,24481],[],288241155658110139,59,24482⟩)
private def q21_79 : Point := (70,⟨[37,47,127,283,733,6121,8191],[],590318157591558600109,70,8192⟩)
private def q21_80 : Point := (71,⟨[37,47,127,283,733,6121],[],72069119471561299,57,6122⟩)
private def q21_81 : Point := (69,⟨[37,367,6007,6121,71881],[],9223484736958662221,64,71882⟩)
private def q21_82 : Point := (66,⟨[37,283,3061,6007,16381,524287,745741],[],316912788520470385270637563763,99,745742⟩)
private def q21_83 : Point := (68,⟨[37,283,3061,6007,16381,372871],[],302232568692416342355719,79,372872⟩)
private def q21_84 : Point := (69,⟨[37,127,283,367,3061,6007,16381],[],37779172405965691354001,76,16382⟩)
private def q21_85 : Point := (70,⟨[37,127,283,367,6007,6121],[],4611806526495614681,63,6122⟩)
private def q21_86 : Point := (65,⟨[37,16381,131071,579583,9193741,381820927],[],41538374903604204705760040561026979,116,381820928⟩)
private def q21_87 : Point := (63,⟨[37,127,367,131071,12535807,33548287,1186985983,1574961151],[],45671926220594697059209703963364928872916484747,156,1574961152⟩)
private def q21_88 : Point := (64,⟨[37,127,367,751,131071,12535807,33548287,1186985983],[],21778071522518854492980752689363994085947,135,1186985984⟩)
private def q21_89 : Point := (64,⟨[127,367,751,131071,579583,33548287,927649717],[],21267647966200794878970534082134904661,125,927649718⟩)
private def q21_90 : Point := (63,⟨[37,367,751,579583,12535807,66572383,536866807],[],680564734306322632702624410219126593933,130,536866808⟩)
private def q21_91 : Point := (65,⟨[37,367,751,16381,579583,12535807,33292033],[],10384593742308411395203041330941489,114,33292034⟩)
private def q21_92 : Point := (65,⟨[37,127,367,751,131071,579583,12535807,33548287],[],10633823994563586387022451962652748347,124,33548288⟩)
private def q21_93 : Point := (66,⟨[37,127,367,751,16381,131071,579583,12535807],[],5192297027116350489245987003754161,113,12535808⟩)
private def q21_94 : Point := (66,⟨[37,127,367,16381,131071,579583,9193741],[],5070602418505176320864072834093,103,9193742⟩)
private def q21_95 : Point := (66,⟨[37,127,283,367,751,16381,783487,4194271],[],5070604037962545831459768886901,103,4194272⟩)
private def q21_96 : Point := (67,⟨[37,127,751,6121,16381,131071,830887],[],9903526593945530273549846561,94,830888⟩)
private def q21_97 : Point := (67,⟨[37,127,283,6121,16381,131071,551233],[],2475880136760825085790804867,92,551234⟩)
private def q21_98 : Point := (67,⟨[37,283,751,6121,16381,372871,524287],[],39614274487174971992239100069,96,524288⟩)
private def q21_99 : Point := (68,⟨[37,127,283,367,751,6121,16381,131071],[],1237942314145938881871013283,91,131072⟩)
private def q21_100 : Point := (68,⟨[37,283,367,6121,16381,190753],[],18889545733443149985197,75,190754⟩)
private def q21_101 : Point := (68,⟨[127,283,751,6121,16381,108631],[],75557883492354638386097,77,108632⟩)
private def q21_102 : Point := (68,⟨[37,283,751,6121,16381,372871],[],75558376399138204823387,77,372872⟩)
private def q21_103 : Point := (69,⟨[37,127,283,367,751,6121,16381],[],9444822379824208878173,74,16382⟩)
private def q21_104 : Point := (68,⟨[283,367,751,9397,12241,524287],[],1208928940229301003514073,81,524288⟩)
private def q21_105 : Point := (69,⟨[283,367,751,9397,12241],[],2305853359380074279,62,12242⟩)
private def q21_106 : Point := (62,⟨[37,11743,131071,6152191,6267367,36803071],[],20769187986957722429833083509429699,115,36803072⟩)
private def q21_107 : Point := (66,⟨[37,751,11743,12241,71881,131071,524287],[],5070614052613363629548867324429,103,524288⟩)
private def q21_108 : Point := (68,⟨[37,751,11743,12241,71881],[],73787849544091339277,67,71882⟩)
private def q21_109 : Point := (70,⟨[37,127,283,751,6121,11743],[],18448726020604998257,65,11744⟩)
private def q21_110 : Point := (70,⟨[37,127,283,367,751,6121,8191],[],4722699475803680783903,73,8192⟩)
private def q21_111 : Point := (67,⟨[283,367,751,3061,16381,18793,131071],[],2475893881898709799800392621,92,131072⟩)
private def q21_112 : Point := (71,⟨[37,127,283,367,751,3061,8191],[],2361735516326591550323,72,8192⟩)
private def q21_113 : Point := (71,⟨[37,127,283,367,3061,6007],[],2306279983271210021,62,6008⟩)
private def q21_114 : Point := (72,⟨[37,127,283,367,751,3061],[],288332989418458253,59,3062⟩)
private def q21_115 : Point := (74,⟨[37,47,127,283,383,733],[],4509471125242277,53,734⟩)
private def q21_116 : Point := (72,⟨[127,283,443,733,6007],[],18017254478134621,55,6008⟩)
private def q21_117 : Point := (75,⟨[37,47,127,283,367,383],[],2257811600223623,52,384⟩)
private def q21_118 : Point := (77,⟨[37,23,71,127,281],[],554154766339,40,282⟩)
private def q21_119 : Point := (77,⟨[37,23,47,127,283],[1],1108337308467,41,284⟩)
private def q21_120 : Point := (77,⟨[37,47,71,127,137],[],552096942667,40,138⟩)
private def q21_121 : Point := (78,⟨[23,47,71,73],[1],4319776533,33,74⟩)
private def q21_122 : Point := (78,⟨[37,23,47,71,127],[1],278063423679,39,128⟩)
private def q21_123 : Point := (74,⟨[73,127,547,751,1151],[],1126580659847509,51,1152⟩)
private def q21_124 : Point := (65,⟨[73,4603,6007,524287,776221,4194271,384303103],[],340282367995715681655674893416597460031,129,384303104⟩)
private def q21_125 : Point := (66,⟨[73,733,4603,6007,524287,776221,4194271],[],649037111055696041709061341808541,110,4194272⟩)
private def q21_126 : Point := (67,⟨[73,733,4603,6007,131071,524287,776221],[],20282414556231854327688501561341,105,776222⟩)
private def q21_127 : Point := (67,⟨[73,733,4603,6007,131071,388111,1048573],[],20282421343042790355938718747149,105,1048574⟩)
private def q21_128 : Point := (69,⟨[73,733,4603,6007,131071,388111],[],19342879649812450211800913,85,388112⟩)
private def q21_129 : Point := (69,⟨[191,733,751,4603,8191,18541,524287],[],9903541965748538355127025011,94,524288⟩)
private def q21_130 : Point := (71,⟨[73,127,191,733,4603,6007],[],9223497898246524961,64,6008⟩)
private def q21_131 : Point := (72,⟨[73,127,191,733,1151,6007],[],2306375424914566637,62,6008⟩)
private def q21_132 : Point := (76,⟨[47,73,127,191,367],[2],70647940059057,47,368⟩)
private def q21_133 : Point := (77,⟨[47,73,127,137],[2],138076776297,38,138⟩)
private def q21_134 : Point := (79,⟨[23,47,73],[2,1],547577307,30,74⟩)
private def q21_135 : Point := (80,⟨[37,23,47],[2,1],277539183,29,48⟩)
private def q111_0 : Point := (69,⟨[137,1123,18541,131071,524287,2096893],[1],316912834197645965446506887721,99,2096894⟩)
private def q111_1 : Point := (69,⟨[137,1123,131071,524287,1048447,2373247],[1],20282422514980667533447435642353,105,2373248⟩)
private def q111_2 : Point := (70,⟨[137,1123,8191,18541,131071,1048573],[1],2475882698191000458874369833,92,1048574⟩)
private def q111_3 : Point := (70,⟨[137,1123,18541,131071,524287,1048447],[1],158456492666063227610800268259,98,1048448⟩)
private def q111_4 : Point := (71,⟨[137,1123,8191,18541,131071,524287],[1],1237942529691747792077296227,91,524288⟩)
private def q111_5 : Point := (69,⟨[137,18541,524287,1048447,1149943],[1],1237941105053676434885182089,91,1149944⟩)
private def q111_6 : Point := (70,⟨[137,18541,143743,524287,1048447],[1],154742772697195088608479489,88,1048448⟩)
private def q111_7 : Point := (70,⟨[137,8191,18541,143743,1048573],[1],2417855823670785289107843,82,1048574⟩)
private def q111_8 : Point := (72,⟨[137,8191,18541,143743],[1],2305853596908164991,62,143744⟩)
private def q111_9 : Point := (73,⟨[137,1123,8191,18541],[1],18014606550078051,55,18542⟩)
private def q111_10 : Point := (74,⟨[73,127,137,1123,8191],[1],9007789079649081,54,8192⟩)
private def q111_11 : Point := (74,⟨[73,127,137,1123,6143],[],2251855626756371,52,6144⟩)
private def q111_12 : Point := (65,⟨[127,383,6143,770047,4194271,10222111,16777183],[],42535298875538315574183321983314114271,126,16777184⟩)
private def q111_13 : Point := (67,⟨[127,383,6143,319441,524287,770047,4194271],[],41538384347609425284562791351144689,116,4194272⟩)
private def q111_14 : Point := (67,⟨[47,127,6143,131071,319441,1048573,1568767],[],649037220332720661050687853106019,110,1568768⟩)
private def q111_15 : Point := (68,⟨[47,127,383,6143,131071,319441,1048573],[],158456453627232095768468770531,98,1048574⟩)
private def q111_16 : Point := (72,⟨[47,127,383,6143,79861,131071],[],37779425408641052443387,76,131072⟩)
private def q111_17 : Point := (73,⟨[47,127,383,6143,79861],[],288236340675214597,59,79862⟩)
private def q111_18 : Point := (71,⟨[47,73,127,547,16381,98047,524287],[1],154742622515374657041340221,88,524288⟩)
private def q111_19 : Point := (70,⟨[47,73,383,547,16381,131071,12484543],[],4951760308877099776163740031,93,12484544⟩)
private def q111_20 : Point := (69,⟨[73,127,16381,131071,308507,524287,25100287],[],20769188440704690292367062233531751,115,25100288⟩)
private def q111_21 : Point := (70,⟨[47,73,127,383,547,131071,393143,524287],[],633825798374730275801867140099,100,524288⟩)
private def q111_22 : Point := (69,⟨[73,127,547,16381,131071,576031,1048573],[1],5070605646221494188287319443751,103,1048574⟩)
private def q111_23 : Point := (69,⟨[73,127,547,16381,131071,524287,576031,786431],[],664614211987315868728381948745208913,120,786432⟩)
private def q111_24 : Point := (66,⟨[73,127,547,131071,770047,786431,1568767,16777183,33548287],[],91343855317699496463878372906055894015531335461,157,33548288⟩)
private def q111_25 : Point := (67,⟨[73,127,547,16381,131071,770047,786431,1568767,16777183],[],44601493183816969598918467180577702815896943,146,16777184⟩)
private def q111_26 : Point := (68,⟨[73,383,16381,131071,524287,770047,786431,2223007],[],10889039113674617353716832578666874932869,134,2223008⟩)
private def q111_27 : Point := (66,⟨[73,127,547,16381,770047,1568767,4194271,6291437],[],680564762840293536891375606714583017667,130,6291438⟩)
private def q111_28 : Point := (68,⟨[127,383,16381,131071,770047,1048573,1277791],[1],83076774229144622613468080455461381,117,1277792⟩)
private def q111_29 : Point := (68,⟨[73,127,547,16381,131071,770047,1048573,1568767],[1],10633828644907222103146501885247143929,124,1568768⟩)
private def q111_30 : Point := (69,⟨[73,383,547,16381,131071,524287,770047,780287],[],2658457984127818148595518409239458673,122,780288⟩)
private def q111_31 : Point := (69,⟨[127,383,16381,131071,524287,770047,958343],[],10384603973194848263026602924345749,114,958344⟩)
private def q111_32 : Point := (69,⟨[73,127,383,547,16381,131071,770047,1048573],[1],2596151226408680234544142133312121,112,1048574⟩)
private def q111_33 : Point := (69,⟨[73,127,383,547,16381,131071,524287,770047,786431],[],340282625375386579055016310073431678223,129,786432⟩)
private def q111_34 : Point := (68,⟨[47,73,547,16381,131071,780287,1048573,1568767],[],1329228603266493583937323300367286083,121,1568768⟩)
private def q111_35 : Point := (67,⟨[47,73,127,547,16381,786431,1048573,1568767,4194271],[],5444519115407230996866020852401851232733,133,4194272⟩)
private def q111_36 : Point := (68,⟨[47,73,127,547,16381,131071,786431,1048573,1568767],[],170141262921623608486486976913309379133,128,1568768⟩)
private def q111_37 : Point := (69,⟨[47,73,127,383,547,16381,131071,786431,1048573],[],41538420746345277565326471144406717,116,1048574⟩)
private def q111_38 : Point := (70,⟨[47,73,127,383,547,16381,131071,1048573],[1],158456701527579447778609202121,98,1048574⟩)
private def q111_39 : Point := (70,⟨[47,127,383,16381,131071,524287,958343],[],633826749198630561981606755749,100,958344⟩)
private def q111_40 : Point := (70,⟨[73,127,547,16381,131071,524287,576031],[1],2535305240970851360367464973069,102,576032⟩)
private def q111_41 : Point := (70,⟨[73,127,383,547,16381,131071,524287,770047],[1],1298076851149254972356187548838099,111,770048⟩)
private def q111_42 : Point := (70,⟨[47,73,383,547,16381,131071,524287,780287],[],162259609158931147039063025028673,108,780288⟩)
private def q111_43 : Point := (70,⟨[47,73,127,16381,131071,524287,838003],[1],316913327111355821237095234797,99,838004⟩)
private def q111_44 : Point := (71,⟨[47,73,127,383,547,16381,131071,524287],[1],79228426322049152455292748099,97,524288⟩)
private def q111_45 : Point := (71,⟨[47,73,383,547,16381,131071,195071],[],77371261023568482277327807,87,195072⟩)
private def q111_46 : Point := (71,⟨[73,127,547,16381,131071,432023],[],1208929352558463933383257,81,432024⟩)
private def q111_47 : Point := (71,⟨[73,127,383,16381,131071,308507],[],604464116107941636658457,80,308508⟩)
private def q111_48 : Point := (71,⟨[47,73,127,383,547,131071,393143],[],1208929075820553009710077,81,393144⟩)
private def q111_49 : Point := (71,⟨[47,127,547,16381,131071,335507],[],604464273784229025483707,80,335508⟩)
private def q111_50 : Point := (71,⟨[47,73,383,16381,138937,524287],[1],1208930367190569533597337,81,524288⟩)
private def q111_51 : Point := (71,⟨[47,127,383,547,16381,149503,524287],[1],1237945325713911872246134059,91,524288⟩)
private def q111_52 : Point := (72,⟨[47,73,127,383,16381,105023],[],73787223098846364661,67,105024⟩)
private def q111_53 : Point := (72,⟨[47,73,127,383,547,16381,131071],[1],151116518857131976294077,78,131072⟩)
private def q111_54 : Point := (72,⟨[47,127,383,547,16381,149503],[1],2361197828124504083157,72,149504⟩)
private def q111_55 : Point := (72,⟨[47,73,383,16381,138937],[1],2305856081097890151,62,138938⟩)
private def q111_56 : Point := (72,⟨[47,73,127,547,16381,98047],[1],295148692443975641283,69,98048⟩)
private def q111_57 : Point := (72,⟨[73,127,383,547,16381,144383],[],1180598634033023741681,71,144384⟩)
private def q111_58 : Point := (68,⟨[73,383,18047,131071,138937,524287,2096893],[],2596149303347194460421085028895677,112,2096894⟩)
private def q111_59 : Point := (70,⟨[127,383,547,8191,18047,131071,149503,524287],[],10384617352895374528283741075225693,114,524288⟩)
private def q111_60 : Point := (71,⟨[73,127,383,547,18047,131071,262111],[],309487193874496768529665829,89,262112⟩)
private def q111_61 : Point := (71,⟨[73,383,8191,18047,131071,138937],[],19342884193402773587286977,85,138938⟩)
private def q111_62 : Point := (72,⟨[73,127,383,547,8191,18047,131071],[],9671511706971485481442949,84,131072⟩)
private def q111_63 : Point := (72,⟨[73,127,547,8191,18047,98047],[],18889622761678092293371,75,98048⟩)
private def q111_64 : Point := (72,⟨[127,383,547,8191,18047,149503],[],151117512565066741922909,78,149504⟩)
private def q111_65 : Point := (72,⟨[73,383,8191,18047,138937],[],147575620796383437887,68,138938⟩)
private def q111_66 : Point := (68,⟨[47,547,8191,98047,524287,4194271,607551487],[1],21267647973267369051710532978840615897,125,607551488⟩)
private def q111_67 : Point := (68,⟨[47,8191,98047,524287,4194271,324541663],[1],20769187444083537906727472577070899,115,324541664⟩)
private def q111_68 : Point := (69,⟨[47,547,8191,18541,98047,524287,4194271],[1],649037109627468148370715767766171,110,4194272⟩)
private def q111_69 : Point := (69,⟨[47,547,8191,18541,131071,524287,9412511],[],649037195416456771095970026314441,110,9412512⟩)
private def q111_70 : Point := (70,⟨[47,547,18541,98047,131071,1048447],[1],4951766077171126323871886661,93,1048448⟩)
private def q111_71 : Point := (70,⟨[47,547,8191,18541,98047,131071,524287],[1],20282414511599722019654449222971,105,524288⟩)
private def q111_72 : Point := (71,⟨[47,547,18541,98047,262111],[1],9444789290368637590683,74,262112⟩)
private def q111_73 : Point := (71,⟨[47,383,8191,18541,105023,131071],[],9671433895997159652457411,84,131072⟩)
private def q111_74 : Point := (68,⟨[383,547,8191,18541,131071,524287,1155061],[],649037703040671226466362211249299,110,1155062⟩)
private def q111_75 : Point := (69,⟨[383,547,8191,18541,131071,524287,577531],[],324519132474199972202632271564029,109,577532⟩)
private def q111_76 : Point := (70,⟨[383,547,8191,18541,131071,144383,524287],[],81129923595482172535383650860697,107,524288⟩)
private def q111_77 : Point := (68,⟨[383,547,18541,131071,524221,524287,770047],[1],83077033837646818545376974308768289,117,770048⟩)
private def q111_78 : Point := (70,⟨[383,547,18541,131071,262111,288767],[],9903570528281588640661283399,94,288768⟩)
private def q111_79 : Point := (70,⟨[383,18541,131071,262111,308507],[],19342915474077887993441057,85,308508⟩)
private def q111_80 : Point := (70,⟨[47,383,547,18541,131071,524221],[1],9671470637047691753106447,84,524222⟩)
private def q111_81 : Point := (71,⟨[383,547,8191,18541,131071,144383],[],154743343999531120427139431,88,144384⟩)
private def q111_82 : Point := (72,⟨[47,547,8191,18541,98047],[1],295150791372393796923,69,98048⟩)
private def q111_83 : Point := (72,⟨[47,383,547,8191,18541,131071],[1],151117593511243622727237,78,131072⟩)
private def q111_84 : Point := (72,⟨[47,383,8191,18541,52511],[],36893522622375382237,66,52512⟩)
private def q111_85 : Point := (73,⟨[47,73,127,383,547,16381],[1],1152936338756337987,61,16382⟩)
private def q111_86 : Point := (73,⟨[47,383,547,8191,18541],[1],1152944537779093947,61,18542⟩)
private def q111_87 : Point := (73,⟨[73,127,383,547,8191,18047],[],73788341486457610619,67,18048⟩)
private def q111_88 : Point := (73,⟨[127,383,547,8191,13723],[1],2305845414792860781,62,13724⟩)
private def q111_89 : Point := (74,⟨[47,73,127,383,547,8191],[1],576503360646673857,60,8192⟩)
private def q111_90 : Point := (74,⟨[47,127,383,547,9343],[1],9008000592902457,54,9344⟩)
private def q111_91 : Point := (69,⟨[73,127,137,383,9007,131071,262111,1048573],[],40564837376810168007640776971267,106,1048574⟩)
private def q111_92 : Point := (70,⟨[73,127,137,383,9007,131071,262111,524287],[],20282438031282202149227531164673,105,524288⟩)
private def q111_93 : Point := (72,⟨[73,127,137,383,8191,9007,131071],[],1208934432165983342215199,81,131072⟩)
private def q111_94 : Point := (66,⟨[383,563,16381,18541,1048573,33554167,35913727],[],21267648104216963702613351856422687641,125,35913728⟩)
private def q111_95 : Point := (66,⟨[137,383,16381,18541,1048573,33554167,36896767],[],5316912029998649204836444521357686939,123,36896768⟩)
private def q111_96 : Point := (67,⟨[137,383,563,16381,18541,1048573,33554167],[],81129641328445917831308045648671,107,33554168⟩)
private def q111_97 : Point := (67,⟨[137,383,563,18541,1048573,4194271,33548287],[],20769188179973667384460209399856621,115,33548288⟩)
private def q111_98 : Point := (68,⟨[137,383,563,16381,18541,1048573,4194271],[],10141205468289592414207100654023,104,4194272⟩)
private def q111_99 : Point := (68,⟨[137,383,16381,18541,131071,1048573,9224191],[],5192297874814049423894621281102211,113,9224192⟩)
private def q111_100 : Point := (68,⟨[137,563,16381,131071,524287,1568767,2373247],[],83076766269560921614502687955168671,117,2373248⟩)
private def q111_101 : Point := (69,⟨[137,383,563,16381,18541,131071,1048573],[],316912746442512934267370632423,99,1048574⟩)
private def q111_102 : Point := (69,⟨[137,563,16381,18541,131071,524287,1568767],[],649037509961638652721142947774413,110,1568768⟩)
private def q111_103 : Point := (73,⟨[73,127,137,383,563,16381],[],1152996132931594711,61,16382⟩)
private def q111_104 : Point := (73,⟨[127,137,383,563,8191,9343],[],73788359507720081611,67,9344⟩)
private def q111_105 : Point := (74,⟨[73,127,137,383,563,8191],[],576533259559409821,60,8192⟩)
private def q111_106 : Point := (69,⟨[127,751,48991,131071,149503,524287,841727],[],10384604320838442765382287479693263,114,841728⟩)
private def q111_107 : Point := (72,⟨[73,127,137,751,48991,131071],[1],4722417509709605678787,73,131072⟩)
private def q111_108 : Point := (72,⟨[137,751,48991,74167],[1],288231803392615869,59,74168⟩)
private def q111_109 : Point := (73,⟨[73,127,137,751,48991],[1],36029461205831997,56,48992⟩)
private def q111_110 : Point := (73,⟨[127,137,751,1531,28031],[],144115645248968573,58,28032⟩)
private def q111_111 : Point := (68,⟨[127,137,751,131071,149503,262111,293983],[],5070623135120445855122730288217,103,293984⟩)
private def q111_112 : Point := (71,⟨[73,127,137,751,8191,9187,131071],[],2417895147945556592816323,82,131072⟩)
private def q111_113 : Point := (62,⟨[127,137,6007,9343,16381,131071,1048573,1568767,12580093],[],11150372677069858567087646642580756672146059,144,12580094⟩)
private def q111_114 : Point := (62,⟨[127,6007,9343,16381,131071,1048573,1568767,6290047,35913727],[],1461501723009849176520195683868094081556759194031,161,35913728⟩)
private def q111_115 : Point := (62,⟨[127,137,6007,9343,131071,1048573,1568767,6290047,33548287],[],11417982188597809704887596671979192816218642547,154,33548288⟩)
private def q111_116 : Point := (63,⟨[127,137,6007,9343,16381,131071,1048573,1568767,6290047],[],5575186781710217298897070991543954465468761,143,6290048⟩)
private def q111_117 : Point := (63,⟨[127,137,6007,9343,16381,49141,1048573,1568767,4194271],[],1393796584705582500333173418599123247816883,141,4194272⟩)
private def q111_118 : Point := (62,⟨[127,383,6007,131071,1048573,1572511,5119963,33548287],[],2787593210713385038803459347508807305003527,142,33548288⟩)
private def q111_119 : Point := (62,⟨[127,383,16381,131071,1048573,1572511,5119963,49209343],[],11150372948630847305137695937999501681237549,144,49209344⟩)
private def q111_120 : Point := (63,⟨[127,137,383,6007,9343,16381,1048573,1572511,4194271],[],10889035834538557529186667950979193373657,134,4194272⟩)
private def q111_121 : Point := (63,⟨[127,383,6007,16381,131071,1048573,1572511,5119963],[],1361129537990895342007759369995307732501,131,5119964⟩)
private def q111_122 : Point := (63,⟨[127,6007,9343,16381,131071,1048573,1572511,6716287],[],43556147237676971297823009051566192510129,136,6716288⟩)
private def q111_123 : Point := (64,⟨[127,137,383,6007,9343,16381,131071,1048573,1572511],[],340282450959607348668702083151707139257,129,1572512⟩)
private def q111_124 : Point := (64,⟨[127,137,6007,9343,16381,49141,131071,1048573,1568767],[],43556153656724947887527861969149271283283,136,1568768⟩)
private def q111_125 : Point := (61,⟨[127,6007,16381,1568767,1572511,4194271,5119963,16777183],[],2854495584832236730710097244979226541287838279,152,16777184⟩)
private def q111_126 : Point := (65,⟨[127,137,6007,9343,16381,49141,131071,524287,1568767],[],21778097597614427181615700736352513361777,135,1568768⟩)
private def q111_127 : Point := (74,⟨[73,127,137,751,2297],[],563094394139033,50,2298⟩)
private def q111_128 : Point := (74,⟨[73,127,137,383,6007],[1],2252983090551477,52,6008⟩)
private def q111_129 : Point := (71,⟨[47,73,127,821,8191,48991,131071],[],4835713501695144072284339,83,131072⟩)
private def q111_130 : Point := (69,⟨[47,73,127,1531,52543,131071,524287,1048447],[],649037518044648400851954619954243,110,1048448⟩)
private def q111_131 : Point := (69,⟨[73,127,1531,8191,52543,131071,524287,770047],[],83076773662347178258500880355959379,117,770048⟩)
private def q111_132 : Point := (71,⟨[47,73,127,1531,8191,52543,131071],[],9671440348559348830899517,84,131072⟩)
private def q111_133 : Point := (72,⟨[47,821,1531,8191,74167],[],9223525812470511713,64,74168⟩)
private def q111_134 : Point := (72,⟨[47,73,127,821,8191,48991],[],36893847622244005709,66,48992⟩)
private def q111_135 : Point := (72,⟨[47,73,127,1531,8191,52543],[],73787797060824658627,67,52544⟩)
private def q111_136 : Point := (67,⟨[47,73,137,1523,97927,131071,1048447],[],2475881508096237686301785083,92,1048448⟩)
private def q111_137 : Point := (66,⟨[47,137,1523,8191,131071,149503,783421],[],316913038164365338168200010447,99,783422⟩)
private def q111_138 : Point := (66,⟨[47,137,1523,12241,131071,149503,524287,1048447],[],332307727649642831548415230620449173,119,1048448⟩)
private def q111_139 : Point := (66,⟨[137,1523,8191,12241,131071,149503,524287,770047],[],42535374471679078373495117425644785669,126,770048⟩)
private def q111_140 : Point := (67,⟨[47,137,1523,8191,131071,149503,391711],[],158456721344464484586453253477,98,391712⟩)
private def q111_141 : Point := (62,⟨[47,73,137,1523,131071,524221,6267367,16777183],[],1329228081099967614563790593170711567,121,16777184⟩)
private def q111_142 : Point := (63,⟨[47,73,137,1523,131071,524221,524287,6267367],[],41538380010259095387873284729724463,116,6267368⟩)
private def q111_143 : Point := (65,⟨[47,73,137,1523,131071,391711,524221,524287],[],2596152478736062610260294671552679,112,524288⟩)
private def q111_144 : Point := (68,⟨[47,137,1523,8191,12241,131071,149503],[],4951785183407128612223742187,93,149504⟩)
private def q111_145 : Point := (68,⟨[47,73,137,1523,12241,131071,262111],[],77371865829023431139865757,87,262112⟩)
private def q111_146 : Point := (69,⟨[47,73,137,1523,8191,97927],[],147575304461141320069,68,97928⟩)
private def q111_147 : Point := (69,⟨[47,137,1523,8191,12241,149503],[],37779411032243048517397,76,149504⟩)
private def q111_148 : Point := (70,⟨[47,73,137,1523,8191,12241],[],18447101431768877827,65,12242⟩)
private def q111_149 : Point := (72,⟨[47,73,137,3061,6091],[],2252300522821529,52,6092⟩)
private def q111_150 : Point := (75,⟨[73,127,137,383,751],[1],281669768770461,49,752⟩)
private def q111_151 : Point := (75,⟨[47,73,127,383,821],[],35212713519187,46,822⟩)
private def q111_152 : Point := (75,⟨[47,73,127,383,547],[1],70382537009727,47,548⟩)
private def q111_153 : Point := (75,⟨[47,73,137,383,1523],[],70464939899411,47,1524⟩)
private def q111_154 : Point := (75,⟨[47,73,137,383,761],[],35209336351577,46,762⟩)
private def q111_155 : Point := (73,⟨[73,547,563,6091],[],35191704651211,46,6092⟩)
private def q111_156 : Point := (74,⟨[73,127,563,1093],[1],4398549825819,43,1094⟩)
private def q111_157 : Point := (62,⟨[751,761,524221,10222111,16777183,33554167],[1],1329228003931415784043824973285156071,121,33554168⟩)
private def q111_158 : Point := (65,⟨[751,761,319441,524221,524287,4194271],[1],162259308204190930078581176368257,108,4194272⟩)
private def q111_159 : Point := (68,⟨[751,761,131071,262111,319441],[1],4835723814402564666862101,83,319442⟩)
private def q111_160 : Point := (69,⟨[751,761,131071,159721,196583],[],604466600343700988949431,80,196584⟩)
private def q111_161 : Point := (70,⟨[751,761,8191,131071,159721],[1],75558709401350902170861,77,159722⟩)
private def q111_162 : Point := (72,⟨[73,751,761,8191,52511],[],4611771616313747471,63,52512⟩)
private def q111_163 : Point := (72,⟨[73,547,751,8191,36527],[],2305866592860637669,62,36528⟩)
private def q111_164 : Point := (69,⟨[127,1093,6007,8191,9343,25161727],[1],1237940050553695476114274617,91,25161728⟩)
private def q111_165 : Point := (66,⟨[127,1093,6007,6143,16381,131071,524287,1793983],[],2658456688894618839644902665386369017,122,1793984⟩)
private def q111_166 : Point := (64,⟨[127,1093,6007,16381,131071,149503,524287,1179421],[],42535301391771812067912238730081019659,126,1179422⟩)
private def q111_167 : Point := (69,⟨[73,127,1093,6007,16381,36857],[],9444911464657087825849,74,36858⟩)
private def q111_168 : Point := (69,⟨[73,127,1093,6007,16381,24571],[1],18889566671033125726641,75,24572⟩)
private def q111_169 : Point := (64,⟨[1093,6007,131071,524287,786271,1048447,2373247],[1],680564911293079638586927702914483969063,130,2373248⟩)
private def q111_170 : Point := (64,⟨[1093,6007,18541,131071,524287,786271,2096893],[1],10633826148432593180408677354865062191,124,2096894⟩)
private def q111_171 : Point := (64,⟨[1093,6007,8191,131071,786271,1048573,2373247],[1],10633826740173119156585253509513902581,124,2373248⟩)
private def q111_172 : Point := (65,⟨[1093,6007,18541,131071,524287,786271,1048447],[1],5316915609831167838425678633423932389,123,1048448⟩)
private def q111_173 : Point := (65,⟨[1093,6007,18541,24571,131071,1048447,1048573],[1],332307331337585672349812063400680331,119,1048574⟩)
private def q111_174 : Point := (66,⟨[1093,6007,8191,18541,131071,524287,786271],[1],41538442820788361991159051135990117,116,786272⟩)
private def q111_175 : Point := (67,⟨[1093,6007,8191,18541,24571,131071,524287],[1],1298077989077036851778545877264217,111,524288⟩)
private def q111_176 : Point := (67,⟨[6007,8191,18541,24571,131071,419711],[],316913420942503410312311535319,99,419712⟩)
private def q111_177 : Point := (68,⟨[1093,6007,8191,18541,24571,131071],[1],2475892000139307005091764391,92,131072⟩)
private def q111_178 : Point := (68,⟨[1093,6007,18541,24571,262111],[1],604468125936702099960441,80,262112⟩)
private def q111_179 : Point := (65,⟨[127,1093,6007,8191,49141,131071,524287,1793983],[],10633826729159944445273297183234343569,124,1793984⟩)
private def q111_180 : Point := (66,⟨[127,1093,6007,8191,28031,49141,131071,524287],[],166153635260246280341260643686836433,118,524288⟩)
private def q111_181 : Point := (69,⟨[127,1093,6007,8191,24571,28031],[],1208962938331991351343199,81,28032⟩)
private def q111_182 : Point := (70,⟨[127,1093,6007,6143,8191,9343],[1],302231469666265408164153,79,9344⟩)
private def q111_183 : Point := (70,⟨[73,127,1093,6007,6143,16381],[1],4722583861469068875453,73,16382⟩)
private def q111_184 : Point := (71,⟨[73,127,1093,6007,6143,8191],[1],2361436078950805393983,72,8192⟩)
private def q111_185 : Point := (73,⟨[73,127,751,1093,6143],[1],36043053244377609,56,6144⟩)
private def q111_186 : Point := (74,⟨[73,547,751,761],[1],17594995426311,45,762⟩)
private def q111_187 : Point := (75,⟨[73,127,547,751],[1,1],8809058156931,44,752⟩)
private def q111_188 : Point := (75,⟨[73,127,547,563],[1],2201287058301,42,564⟩)
private def q111_189 : Point := (76,⟨[47,73,127,137,383],[1],17627801773917,45,384⟩)
private def q111_190 : Point := (70,⟨[281,367,4583,8191,18541,131071,524287],[],1267655212957957521842440777619,101,524288⟩)
private def q111_191 : Point := (72,⟨[281,367,4583,8191,18541],[],18446987121671417747,65,18542⟩)
private def q111_192 : Point := (68,⟨[127,191,281,367,6143,9343,131071,524221,524287],[],1329228292270011440686951390096404859,121,524288⟩)
private def q111_193 : Point := (69,⟨[127,191,281,367,6143,9343,131071,262111,524287],[],664615413947905499264427628442124169,120,524288⟩)
private def q111_194 : Point := (66,⟨[191,281,6143,9343,131071,745741,1048447,1048573],[],85070593049452298079615211119970715023,127,1048574⟩)
private def q111_195 : Point := (67,⟨[191,281,6143,9343,131071,524287,745741,1048447],[],42535337089662042607684176678644296837,126,1048448⟩)
private def q111_196 : Point := (67,⟨[281,367,6143,9343,131071,388111,1048447,1048573],[],85070716083494514308353640594453568821,127,1048574⟩)
private def q111_197 : Point := (68,⟨[281,367,6143,8191,9343,131071,524287,776221],[],664615380915883705131680725613870117,120,776222⟩)
private def q111_198 : Point := (70,⟨[127,191,281,367,6143,9343,131071,262111],[],1267655719001053810726620397687,101,262112⟩)
private def q111_199 : Point := (70,⟨[191,281,6143,8191,9343,131071,372871],[],316914288903063187722924411793,99,372872⟩)
private def q111_200 : Point := (70,⟨[281,367,6143,8191,9343,131071,388111],[],633828644554564092875878080281,100,388112⟩)
private def q111_201 : Point := (69,⟨[127,191,281,367,16381,24571,131071,149503],[],5070635099321597767364206095449,103,149504⟩)
private def q111_202 : Point := (70,⟨[127,191,367,16381,24571,82051],[],75558511967254598025283,77,82052⟩)
private def q111_203 : Point := (71,⟨[73,127,191,281,367,16381,24571],[],18889858209946174565729,75,24572⟩)
private def q111_204 : Point := (69,⟨[191,281,367,18541,49141,262111],[],1208930309169584830248359,81,262112⟩)
private def q111_205 : Point := (72,⟨[127,191,281,367,6143,8191,9343],[],302236134264225231934057,79,9344⟩)
private def q111_206 : Point := (73,⟨[73,127,191,281,367,6143,8191],[],2361472525022845117327,72,8192⟩)
private def q111_207 : Point := (71,⟨[127,191,281,9343,11743,16381],[1],9445035752571215137983,74,16382⟩)
private def q111_208 : Point := (73,⟨[127,191,281,367,8191,9343],[1],147600260913670144197,68,9344⟩)
private def q111_209 : Point := (74,⟨[73,127,281,367,4583],[],1126112931945527,51,4584⟩)
private def q111_210 : Point := (74,⟨[73,127,191,281,367,8191],[1],1153250459884182867,61,8192⟩)
private def q111_211 : Point := (69,⟨[191,761,1471,8191,9343,131071,143743],[],79228313671915720870408352633,97,143744⟩)
private def q111_212 : Point := (70,⟨[191,761,1471,8191,9343,143743],[],604468674778675075878023,80,143744⟩)
private def q111_213 : Point := (75,⟨[23,73,191,281,761],[],17624149307393,45,762⟩)
private def q111_214 : Point := (71,⟨[191,367,383,751,74167,4194271],[1],4835704126934836428313947,83,4194272⟩)
private def q111_215 : Point := (72,⟨[191,367,383,751,74167,131071],[1],151115789995800449111547,78,131072⟩)
private def q111_216 : Point := (67,⟨[127,98047,573763,38273023,67108351,384826657],[1],5444517891864414755178877001994652062057,133,384826658⟩)
private def q111_217 : Point := (68,⟨[127,367,98047,524287,573763,38273023,67108351],[1],2722258953006194837694644720091026967129,132,67108352⟩)
private def q111_218 : Point := (68,⟨[73,127,367,98047,524287,67108351,73441663],[1],664614010514305194153201679249619979,120,73441664⟩)
private def q111_219 : Point := (69,⟨[73,367,98047,524287,573763,33292033],[1],20282409958016870967559783612191,105,33292034⟩)
private def q111_220 : Point := (69,⟨[73,127,367,98047,524287,573763,67108351],[1],5192297027842619673698340070149279,113,67108352⟩)
private def q111_221 : Point := (69,⟨[127,367,98047,131071,524287,573763,38273023],[1],5316912096818992968125155960203090009,123,38273024⟩)
private def q111_222 : Point := (67,⟨[73,191,367,98047,780287,4194271,6152191,16777183],[],43556145067000341025377242956494273754919,136,16777184⟩)
private def q111_223 : Point := (68,⟨[73,191,367,98047,524287,780287,4194271,6152191],[],1361129614473562563820872584982324702791,131,6152192⟩)
private def q111_224 : Point := (65,⟨[73,127,191,367,98047,786431,16777183,33554167,49217527],[],356811926077789289969289568229339195051466761,149,49217528⟩)
private def q111_225 : Point := (66,⟨[73,127,191,367,98047,786431,6152191,16777183,33554167],[],44601491665935197630824757978076113652416513,146,33554168⟩)
private def q111_226 : Point := (65,⟨[73,127,98047,524287,786431,17944831,33554167,49217527],[],2854495419693212334636758384524281727132932967,152,49217528⟩)
private def q111_227 : Point := (67,⟨[73,127,191,367,98047,786431,4194271,6152191,16777183],[],5575186624396716130733836678748820654228569,143,16777184⟩)
private def q111_228 : Point := (67,⟨[73,127,191,367,98047,524287,786431,6152191,33554167],[],1393796697637390434393677406156420383474657,141,33554168⟩)
private def q111_229 : Point := (70,⟨[73,127,191,367,751,98047,131071,524287,786431],[],664614342707971594102608302623609001,120,786432⟩)
private def q111_230 : Point := (70,⟨[73,127,367,98047,131071,524287,573763],[1],10141205283622004111698633920159,104,573764⟩)
private def q111_231 : Point := (70,⟨[73,127,191,367,751,98047,131071,1048573],[1],5070606643541267138777246771727,103,1048574⟩)
private def q111_232 : Point := (71,⟨[73,127,191,367,751,98047,131071,524287],[1],2535305739631213396099371601413,102,524288⟩)
private def q111_233 : Point := (71,⟨[127,191,367,751,98047,149503,524287],[1],39614189443500954816295251933,96,524288⟩)
private def q111_234 : Point := (72,⟨[73,127,191,367,751,98047,131071],[1],4835721159653421496431099,83,131072⟩)
private def q111_235 : Point := (72,⟨[127,191,367,751,98047,149503],[1],75558214190893451137059,77,149504⟩)
private def q111_236 : Point := (72,⟨[127,367,751,98047,223087],[1],590299850720180170221,70,223088⟩)
private def q111_237 : Point := (72,⟨[73,127,191,367,98047,288383],[],4722403598721536198759,73,288384⟩)
private def q111_238 : Point := (69,⟨[191,367,131071,149503,190753,524287,25100287],[1],2658456040779866537672008423678413267,122,25100288⟩)
private def q111_239 : Point := (68,⟨[127,191,367,131071,149503,288383,1048573,1568767],[],21267653079207973041013424328802761587,125,1568768⟩)
private def q111_240 : Point := (69,⟨[127,191,367,383,131071,149503,524287,1153531],[],10384603750781791309503705261367829,114,1153532⟩)
private def q111_241 : Point := (67,⟨[191,383,751,149503,745741,1048573,4194271],[1],20769189215832212138097260957127717,115,4194272⟩)
private def q111_242 : Point := (68,⟨[191,131071,149503,524287,745741,1150531],[1],1298074745181271470042078717049461,111,1150532⟩)
private def q111_243 : Point := (68,⟨[191,383,751,131071,149503,745741,1048573],[1],649037317738492309426965041341317,110,1048574⟩)
private def q111_244 : Point := (68,⟨[191,751,131071,149503,524287,745741,1568767],[1],1329228847075058875321803392290045527,121,1568768⟩)
private def q111_245 : Point := (69,⟨[191,383,751,131071,149503,524287,745741],[1],324518968355241759450734684785623,109,745742⟩)
private def q111_246 : Point := (63,⟨[367,149503,776221,1048573,25100287,33554167,196870111],[1],5708990807843995660377491074792945488863308317,153,196870112⟩)
private def q111_247 : Point := (63,⟨[367,149503,1048573,6152191,25100287,33554167,99356287],[1],22835963117531921770085858418877692827981045919,155,99356288⟩)
private def q111_248 : Point := (64,⟨[367,149503,776221,1048573,4194271,25100287,49217527],[1],178405965343444228990393528039404216460096797,148,49217528⟩)
private def q111_249 : Point := (65,⟨[367,149503,776221,1048573,4194271,6152191,25100287],[1],22300746121036302669100748391162974642506101,145,25100288⟩)
private def q111_250 : Point := (66,⟨[367,383,149503,776221,1048573,4194271,6152191],[1],340282394554169995038924719618362104309,129,6152192⟩)
private def q111_251 : Point := (68,⟨[367,383,751,131071,149503,776221,1048573],[1],1298074840527466353993589754774949,111,1048574⟩)
private def q111_252 : Point := (67,⟨[367,383,751,149503,388111,786431,1048573,4194271],[],5444519288901290158628400627611449757843,133,4194272⟩)
private def q111_253 : Point := (68,⟨[367,751,131071,149503,388111,524287,786431,1568767],[],348449427758472923400790821171851310290833,139,1568768⟩)
private def q111_254 : Point := (69,⟨[367,383,751,131071,149503,524287,776221],[1],649038039235822162440037261842231,110,776222⟩)
private def q111_255 : Point := (69,⟨[383,131071,149503,388111,524287,551233],[1],649037697957957230757017392834029,110,551234⟩)
private def q111_256 : Point := (69,⟨[367,383,751,131071,149503,388111,524287,786431],[],85070715301568129405133384695636160017,127,786432⟩)
private def q111_257 : Point := (71,⟨[191,367,383,751,131071,149503,195071],[],19807081861790705789905188511,95,195072⟩)
private def q111_258 : Point := (71,⟨[367,383,751,131071,149503,388111],[1],618972886402788283865221683,90,388112⟩)
private def q111_259 : Point := (71,⟨[191,383,751,131071,149503,372871],[1],309486410609404562580535899,89,372872⟩)
private def q111_260 : Point := (71,⟨[127,191,367,383,131071,149503,288383],[],4951778679058691851436979631,93,288384⟩)
private def q111_261 : Point := (71,⟨[191,367,383,131071,149503,190753],[1],77371404544264282077508269,87,190754⟩)
private def q111_262 : Point := (72,⟨[127,367,383,751,131071,223087],[1],302234300223609427518099,79,223088⟩)
private def q111_263 : Point := (72,⟨[127,191,367,383,751,131071,149503],[1],38685905077342397926672221,86,149504⟩)
private def q111_264 : Point := (72,⟨[73,191,367,383,131071,190753],[1],37779258822440302814379,76,190754⟩)
private def q111_265 : Point := (72,⟨[73,191,367,383,751,131071,195071],[],9671491380846682157970601,84,195072⟩)
private def q111_266 : Point := (73,⟨[73,127,191,367,383,751,131071],[1],18889728437864090009211,75,131072⟩)
private def q111_267 : Point := (73,⟨[73,127,191,367,751,98047],[1],36893906048274763269,66,98048⟩)
private def q111_268 : Point := (73,⟨[191,367,383,751,74167],[1],1152930777943255557,61,74168⟩)
private def q111_269 : Point := (73,⟨[73,191,367,383,751,48767],[],18446762904890262487,65,48768⟩)
private def q111_270 : Point := (62,⟨[127,3061,73327,524287,770047,1048447,4194271,1755763231,2147483647],[],49039857308872635242914305897480919172832672009903534533,186,2147483648⟩)
private def q111_271 : Point := (63,⟨[127,367,3061,8191,73327,149503,770047,4194271,2147477503],[],22835963099460979786920220706249793731332529333,155,2147477504⟩)
private def q111_272 : Point := (65,⟨[127,367,3061,73327,131071,149503,524287,770047,1048447],[],22300750539099905157547141017691789850987669,145,1048448⟩)
private def q111_273 : Point := (67,⟨[47,127,367,3061,8191,73327,131071,149503,524287],[],10633850464650769293909737782698769957,124,524288⟩)
private def q111_274 : Point := (67,⟨[47,73,3061,73327,131071,262111,372871],[],2535312840024388281333407007499,102,372872⟩)
private def q111_275 : Point := (69,⟨[47,73,127,367,3061,8191,73327,131071],[],9903630125608756047517327501,94,131072⟩)
private def q111_276 : Point := (70,⟨[47,73,127,367,3061,8191,73327],[],75559277991384486633331,77,73328⟩)
private def q111_277 : Point := (71,⟨[47,73,127,367,3061,4583,8191],[],4722519277135504005899,73,8192⟩)
private def q111_278 : Point := (67,⟨[47,73,367,6121,24571,524287,776221],[],19807040717190483158985375073,95,776222⟩)
private def q111_279 : Point := (68,⟨[73,127,191,367,6121,24571,524287,770047],[],10141230872102167199181094156741,104,770048⟩)
private def q111_280 : Point := (69,⟨[47,73,367,6121,24571,388111],[],18889526380074586280389,75,388112⟩)
private def q111_281 : Point := (70,⟨[47,73,127,191,367,6121,24571],[],1180598440656073235243,71,24572⟩)
private def q111_282 : Point := (67,⟨[47,73,6121,8191,524287,9388031,763576831],[],166153499719715270055694083348845759,118,763576832⟩)
private def q111_283 : Point := (66,⟨[47,191,8191,524287,12535807,38273023,763576831],[1],10889035764372145446088692281768163033549,134,763576832⟩)
private def q111_284 : Point := (67,⟨[47,127,8191,11743,524287,12535807,57110527],[1],166153501472108944634354600234080941,118,57110528⟩)
private def q111_285 : Point := (67,⟨[47,127,191,8191,11743,524287,12535807,38273023],[1],21267648005142009350234303023306438419,125,38273024⟩)
private def q111_286 : Point := (67,⟨[73,127,191,11743,524287,12535807,98554111],[1],10384593918470613763418670752108667,114,98554112⟩)
private def q111_287 : Point := (67,⟨[47,127,191,6121,8191,11743,16777183,38273023],[1],332307006781888302029706698429213013,119,38273024⟩)
private def q111_288 : Point := (67,⟨[47,73,191,6121,11743,16777183,24966167],[],5070602449861662585827370705751,103,24966168⟩)
private def q111_289 : Point := (67,⟨[47,127,191,6121,8191,16777183,41147471],[],10141205059461252550062936996169,104,41147472⟩)
private def q111_290 : Point := (68,⟨[47,73,127,191,6121,8191,11743,16777183],[1],633825331620077307407062906563,100,16777184⟩)
private def q111_291 : Point := (68,⟨[47,73,127,191,8191,11743,524287,12535807],[1],40564820405625306434955611442069,106,12535808⟩)
private def q111_292 : Point := (66,⟨[47,191,6121,1714477,532610821],[1],38685626259780649660849419,86,532610822⟩)
private def q111_293 : Point := (67,⟨[47,127,191,6121,1714477,2096893],[1],19342813166207298438984429,85,2096894⟩)
private def q111_294 : Point := (69,⟨[47,73,127,191,6121,8191,11743,524287],[1],19807042793721417431551339107,95,524288⟩)
private def q111_295 : Point := (69,⟨[47,73,127,191,6121,11743,1048447],[1],4835708418193191763575837,83,1048448⟩)
private def q111_296 : Point := (69,⟨[73,127,191,6121,8191,11743,770047],[1],618970464089113946357454861,90,770048⟩)
private def q111_297 : Point := (68,⟨[73,127,191,367,12241,262111,770047],[1],1237940493640552270370407269,91,770048⟩)
private def q111_298 : Point := (64,⟨[47,191,12241,2096893,38273023,1527277567],[1],10384593722368928432218686641298711,114,1527277568⟩)
private def q111_299 : Point := (65,⟨[47,191,12241,745741,2096893,38273023],[1],5070602406820480103320469706453,103,38273024⟩)
private def q111_300 : Point := (67,⟨[47,73,191,12241,745741,1048447],[1],4835705716567853763043137,83,1048448⟩)
private def q111_301 : Point := (68,⟨[47,73,191,8191,12241,745741],[1],37778986943934495661761,76,745742⟩)
private def q111_302 : Point := (68,⟨[73,191,8191,12241,372871,770047],[1],309485474144006524201357491,89,770048⟩)
private def q111_303 : Point := (65,⟨[47,367,388111,524287,1048447,38273023,100278271],[1],10889035817643720123372688925951338221453,134,100278272⟩)
private def q111_304 : Point := (66,⟨[47,367,12241,388111,524287,1048447,38273023],[1],1329228018338856062149347241363688163,121,38273024⟩)
private def q111_305 : Point := (64,⟨[367,12241,388111,1048573,38273023,197108221],[1],10633823986082102265638581678167012213,124,197108222⟩)
private def q111_306 : Point := (65,⟨[47,367,8191,388111,1048573,38273023,100278271],[1],170141184670183118838292124493593033511,128,100278272⟩)
private def q111_307 : Point := (65,⟨[47,12241,388111,1048573,38273023,96195103],[1],664614002336578712935550181312173319,120,96195104⟩)
private def q111_308 : Point := (66,⟨[47,73,8191,12241,388111,1048573,36077567],[],1298074234743885658678062860985077,111,36077568⟩)
private def q111_309 : Point := (66,⟨[47,367,8191,12241,388111,1048573,38273023],[1],20769187788924996101094861277834281,115,38273024⟩)
private def q111_310 : Point := (66,⟨[47,73,367,8191,388111,1048573,37604351],[],40564819881397585033981678921547,106,37604352⟩)
private def q111_311 : Point := (66,⟨[47,73,367,8191,524287,1566847,3104887],[1],20282410345782968290709536290771,105,3104888⟩)
private def q111_312 : Point := (67,⟨[47,73,367,12241,388111,524287,1048447],[1],2535301309717199306072644134213,102,1048448⟩)
private def q111_313 : Point := (67,⟨[47,73,367,8191,12241,388111,1048573],[1],39614082968871434989076375631,96,1048574⟩)
private def q111_314 : Point := (67,⟨[47,73,367,8191,388111,524287,1566847],[1],2535302109774743366272450121163,102,1566848⟩)
private def q111_315 : Point := (66,⟨[73,367,388111,770047,1048447,1566847],[1],10141204939754540080865592269733,104,1566848⟩)
private def q111_316 : Point := (68,⟨[73,367,8191,12241,388111,770047],[1],618971013471794968911919947,90,770048⟩)
private def q111_317 : Point := (68,⟨[47,73,367,8191,388111,391711],[1],1208926244356466106940437,81,391712⟩)
private def q111_318 : Point := (68,⟨[47,73,367,12241,388111,1048447],[1],4835712710246867280845499,83,1048448⟩)
private def q111_319 : Point := (68,⟨[47,73,367,8191,12241,388111,524287],[1],19807060373956508546489262789,95,524288⟩)
private def q111_320 : Point := (65,⟨[47,73,127,191,367,1048447,16777183,300834047],[],41538375028068425757615558053021431,116,300834048⟩)
private def q111_321 : Point := (65,⟨[47,191,367,391711,1048447,16777183,303792127],[1],5316912003764852559019351506789791133,123,303792128⟩)
private def q111_322 : Point := (65,⟨[47,73,191,391711,1048447,16777183,381820927],[1],1329228001835379168117340113041737227,121,381820928⟩)
private def q111_323 : Point := (65,⟨[47,127,191,367,1048447,16777183,171569417],[],324518554094043187640628814921417,109,171569418⟩)
private def q111_324 : Point := (65,⟨[127,367,391711,1048447,16777183,335524351],[1],83076750084688853949325313369382579,117,335524352⟩)
private def q111_325 : Point := (65,⟨[47,73,191,391711,1048447,16777183,143182847],[],166153499504154395231749033539849049,118,143182848⟩)
private def q111_326 : Point := (65,⟨[73,191,367,391711,1048447,16777183,146694143],[],1329227996255444932306631121946479641,121,146694144⟩)
private def q111_327 : Point := (64,⟨[47,73,127,524287,1048447,143558647,300834047],[],2658455993588698932272596314146874209,122,300834048⟩)
private def q111_328 : Point := (64,⟨[47,73,127,391711,524287,143558647,402603647],[],1329227997911245775063433950690679617,121,402603648⟩)
private def q111_329 : Point := (65,⟨[47,73,127,391711,524287,1048447,143558647],[1],10384593759475198438487558971117251,114,143558648⟩)
private def q111_330 : Point := (66,⟨[47,73,127,191,367,391711,1048447,16777183],[1],162259277992757027816815041488709,108,16777184⟩)
private def q111_331 : Point := (66,⟨[127,191,391711,524287,1048447,20146831],[1],81129639805173169490656896001203,107,20146832⟩)
private def q111_332 : Point := (64,⟨[73,127,391711,1048573,17944831,98554111,2147483647],[1],11150372605415174165422148642188417693076721,144,2147483648⟩)
private def q111_333 : Point := (64,⟨[73,127,391711,17944831,98554111,2147477503],[1],10633823972144278822039757429930330373,124,2147477504⟩)
private def q111_334 : Point := (64,⟨[47,73,127,8191,1048573,143558647,300834047],[],41538374904584160999618503565752483,116,300834048⟩)
private def q111_335 : Point := (64,⟨[47,8191,391711,1048573,143558647,303792127],[1],5316911987958866669484131516252269569,123,303792128⟩)
private def q111_336 : Point := (64,⟨[47,127,8191,391711,143558647,612366631],[1],1298074217963406521178380991657843,111,612366632⟩)
private def q111_337 : Point := (65,⟨[47,73,127,8191,391711,1048573,143558647],[1],162259277510396617002478748526537,108,143558648⟩)
private def q111_338 : Point := (66,⟨[47,73,127,8191,391711,1048573,17944831],[1],20282409830082670221050548932801,105,17944832⟩)
private def q111_339 : Point := (66,⟨[47,73,127,191,8191,391711,1048573,36077567],[],2596148530964280368235686625606229,112,36077568⟩)
private def q111_340 : Point := (66,⟨[47,73,191,367,391711,1048573,24966167],[],633825317123486797942858150099,100,24966168⟩)
private def q111_341 : Point := (66,⟨[47,127,191,367,8191,391711,1048573,38273023],[1],41538376561474138580216421866550537,116,38273024⟩)
private def q111_342 : Point := (66,⟨[127,191,8191,391711,1048573,20146831],[1],1267650622101117036134628196761,101,20146832⟩)
private def q111_343 : Point := (66,⟨[47,73,127,191,391711,1048573,18036581],[],158456326842439030019487803017,98,18036582⟩)
private def q111_344 : Point := (67,⟨[47,73,127,191,367,8191,391711,1048573],[1],79228167813857089792875749487,97,1048574⟩)
private def q111_345 : Point := (67,⟨[47,73,127,191,367,391711,524287,1048447],[1],5070602739505708666526109160101,103,1048448⟩)
private def q111_346 : Point := (67,⟨[73,127,191,367,8191,770047,783421],[1],2475880952170442688416299809,92,783422⟩)
private def q111_347 : Point := (63,⟨[47,73,127,2096893,17944831,200555743],[1],2535301201746838056475948420863,102,200555744⟩)
private def q111_348 : Point := (64,⟨[127,191,2096893,6267367,20146831],[1],4951760214511948207530070767,93,20146832⟩)
private def q111_349 : Point := (64,⟨[47,73,127,191,2096893,6267367,36077567],[],10141205141590752568359346239763,104,36077568⟩)
private def q111_350 : Point := (65,⟨[47,73,127,191,367,2096893,6267367],[1],309485028768470406492866889,89,6267368⟩)
private def q111_351 : Point := (66,⟨[47,73,127,191,367,783421,2096893],[1],38685634768607591405617107,86,2096894⟩)
private def q111_352 : Point := (67,⟨[47,73,127,191,367,783421,1048447],[1],19342826608817103870557553,85,1048448⟩)
private def q111_353 : Point := (68,⟨[47,73,127,191,367,8191,783421],[1],151115977014404064109809,78,783422⟩)
private def q111_354 : Point := (68,⟨[73,127,191,367,8191,391711,770047],[1],1237942056257920423274634219,91,770048⟩)
private def q111_355 : Point := (68,⟨[47,73,127,191,367,8191,391711,524287],[1],39614121685971021603872546853,96,524288⟩)
private def q111_356 : Point := (66,⟨[73,191,367,8191,12241,770047,780287,1048573],[],83076753025518645322719051041823419,117,1048574⟩)
private def q111_357 : Point := (66,⟨[73,127,191,367,8191,12241,770047,786431,1048573],[],10633824493735869016776507600144272069,124,1048574⟩)
private def q111_358 : Point := (66,⟨[73,127,191,367,524287,770047,1048447,1566847],[1],332307225855335564021052025654301877,119,1566848⟩)
private def q111_359 : Point := (67,⟨[73,127,191,367,12241,524287,770047,1048447],[1],2596151858921236495447033338950331,112,1048448⟩)
private def q111_360 : Point := (67,⟨[73,127,191,367,8191,12241,524287,770047,786431],[],5316917317485094084244687628001903511,123,786432⟩)
private def q111_361 : Point := (67,⟨[73,191,367,8191,12241,524287,770047,780287],[],41538416126955485216873220189309161,116,780288⟩)
private def q111_362 : Point := (66,⟨[73,127,191,367,12241,1048447,1048573,1155071],[],2596150506838760633460579924562619,112,1155072⟩)
private def q111_363 : Point := (66,⟨[47,73,127,191,367,1048447,1048573,1566847],[1],40564860898796147039731231791183,106,1566848⟩)
private def q111_364 : Point := (67,⟨[47,73,127,191,367,12241,1048447,1048573],[1],316913178033441450194786094849,99,1048574⟩)
private def q111_365 : Point := (68,⟨[47,127,367,8191,12241,524287,892351],[1],79228356847833673817364228051,97,892352⟩)
private def q111_366 : Point := (68,⟨[47,73,127,191,367,8191,12241,524287,786431],[],324519300668400009297484852893511,109,786432⟩)
private def q111_367 : Point := (68,⟨[73,127,191,367,8191,12241,524287,770047],[1],20282455743040752784076496074043,105,770048⟩)
private def q111_368 : Point := (68,⟨[47,73,127,191,367,12241,524287,1048447],[1],158456740133132283206103740331,98,1048448⟩)
private def q111_369 : Point := (69,⟨[47,73,127,191,367,8191,12241,524287],[1],1237944463030068789114944043,91,524288⟩)
private def q111_370 : Point := (69,⟨[47,73,191,8191,12241,372871],[1],18889518801798210547491,75,372872⟩)
private def q111_371 : Point := (69,⟨[47,73,367,8191,12241,388111],[1],37779041582103902149947,76,388112⟩)
private def q111_372 : Point := (69,⟨[47,73,127,191,367,8191,391711],[1],75558084953414869344219,77,391712⟩)
private def q111_373 : Point := (69,⟨[47,127,367,8191,12241,223087],[1],37778969576568505303101,76,223088⟩)
private def q111_374 : Point := (69,⟨[73,127,191,367,8191,12241,288767],[],4835713036061577204558743,83,288768⟩)
private def q111_375 : Point := (69,⟨[47,73,127,191,367,12241,262111],[1],75557989578695789617269,77,262112⟩)
private def q111_376 : Point := (69,⟨[47,73,127,191,367,12241,196583],[],18889473372411884545519,75,196584⟩)
private def q111_377 : Point := (69,⟨[73,127,191,367,8191,12241,770047],[1],38685788018853705668987589,86,770048⟩)
private def q111_378 : Point := (67,⟨[191,367,6121,13723,131071,195071,1048447],[],40564843258315587988029239816189,106,1048448⟩)
private def q111_379 : Point := (66,⟨[367,6121,13723,262111,388111,4194271],[1],10141205236375327097300219964921,104,4194272⟩)
private def q111_380 : Point := (65,⟨[191,367,13723,262111,524287,1554733,4194271],[1],664614043672094595284287697163528051,120,4194272⟩)
private def q111_381 : Point := (66,⟨[127,191,367,13723,131071,262111,524287,2350463],[],1329228693697604906023853388419088149,121,2350464⟩)
private def q111_382 : Point := (67,⟨[127,191,367,6121,13723,131071,524221],[1],39614118900782457432856914597,96,524222⟩)
private def q111_383 : Point := (67,⟨[127,191,367,6121,13723,131071,262111,524287],[1],10384603587620447073328114406199849,114,524288⟩)
private def q111_384 : Point := (67,⟨[367,6121,13723,131071,262111,388111],[1],316912739195190415204510421721,99,388112⟩)
private def q111_385 : Point := (64,⟨[191,6121,13723,131071,372871,1048447,6291437],[],1329228018868595058016350761935186079,121,6291438⟩)
private def q111_386 : Point := (66,⟨[191,6121,13723,131071,372871,524287,1048447],[1],332307374449696832622921516303531087,119,1048448⟩)
private def q111_387 : Point := (67,⟨[191,6121,8191,13723,131071,372871,524287],[1],2596153839075763253664086157948111,112,524288⟩)
private def q111_388 : Point := (62,⟨[367,6121,13723,1048447,1048573,33554167,198712831],[1],174224573321250709571130006135470449678797,138,198712832⟩)
private def q111_389 : Point := (63,⟨[367,13723,131071,388111,1048447,6291437,12535807],[],5444518104330204084679559931962592746881,133,12535808⟩)
private def q111_390 : Point := (64,⟨[367,6121,13723,388111,1048447,1048573,4194271],[1],42535297702723202841452879085917553141,126,4194272⟩)
private def q111_391 : Point := (64,⟨[367,6121,13723,131071,388111,1048447,6291437],[],2658456317698986527339132322597422743,122,6291438⟩)
private def q111_392 : Point := (64,⟨[367,6121,13723,131071,388111,1048573,6290681],[],2658456317648205236030495914973975281,122,6290682⟩)
private def q111_393 : Point := (62,⟨[367,6121,13723,524287,2096893,4194271,6209773],[1],680564758936493500322515531043815459743,130,6209774⟩)
private def q111_394 : Point := (63,⟨[367,6121,13723,524287,2096893,3104887,4194271],[1],340282434266124139277856739632195742317,129,4194272⟩)
private def q111_395 : Point := (64,⟨[367,6121,13723,131071,524287,2096893,3104887],[1],10633828606138029006539625293723635917,124,3104888⟩)
private def q111_396 : Point := (65,⟨[367,6121,13723,131071,388111,524287,2096893],[1],1329229003875772798094455776449311701,121,2096894⟩)
private def q111_397 : Point := (65,⟨[367,6121,13723,131071,388111,1048447,1048573],[1],1329228370125257266312088635824985941,121,1048574⟩)
private def q111_398 : Point := (66,⟨[367,6121,13723,131071,388111,524287,1048447],[1],664614818889920641083611741491316679,120,1048448⟩)
private def q111_399 : Point := (66,⟨[367,8191,13723,131071,388111,524287,783487],[1],664614604516219977461551759049889489,120,783488⟩)
private def q111_400 : Point := (66,⟨[367,6121,8191,131071,388111,524287,658703],[],83076805477452508772506811016817369,117,658704⟩)
private def q111_401 : Point := (66,⟨[367,6121,8191,13723,131071,388111,524287,786431],[],1361130716552681410640251681482980081299,131,786432⟩)
private def q111_402 : Point := (67,⟨[367,6121,8191,13723,131071,388111,524287],[1],5192308224953040040284214437692487,113,524288⟩)
private def q111_403 : Point := (67,⟨[367,6121,8191,131071,388111,658703],[],158456733578083203994199381287,98,658704⟩)
private def q111_404 : Point := (67,⟨[367,6121,8191,13723,131071,776221],[1],19807096249755793374450631611,95,776222⟩)
private def q111_405 : Point := (67,⟨[127,191,367,6121,8191,131071,524287,658703],[],5192313720730836037357090406700503,113,658704⟩)
private def q111_406 : Point := (67,⟨[127,191,367,8191,13723,131071,524287,783487],[1],41538519809410060506620170567886943,116,783488⟩)
private def q111_407 : Point := (67,⟨[191,367,6121,8191,13723,131071,524287,780287],[],664616313471722570774366548667999363,120,780288⟩)
private def q111_408 : Point := (68,⟨[127,191,367,6121,13723,131071,262111],[1],19807097234187471887207034327,95,262112⟩)
private def q111_409 : Point := (68,⟨[191,6121,8191,13723,131071,372871],[1],4951779920302741158304680753,93,372872⟩)
private def q111_410 : Point := (68,⟨[127,191,367,6121,8191,13723,131071,524287],[1],324520100210212779996377813602569,109,524288⟩)
private def q111_411 : Point := (68,⟨[191,367,6121,8191,13723,131071,195071],[],316913140224410944196461531517,99,195072⟩)
private def q111_412 : Point := (68,⟨[367,6121,13723,262111,388111],[1],2417870766189244113530151,82,388112⟩)
private def q111_413 : Point := (69,⟨[127,191,367,6121,8191,13723,131071],[1],618974150055623694648880887,90,131072⟩)
private def q111_414 : Point := (69,⟨[127,191,367,6121,13723,262111],[1],151117312252042571485737,78,262112⟩)
private def q111_415 : Point := (65,⟨[191,367,16381,74167,131071,524287,770047,783487],[1],2722260380742443077413465300223322825697,132,783488⟩)
private def q111_416 : Point := (65,⟨[47,191,367,16381,74167,131071,783487,1048573],[1],332307290011184071045829780671986963,119,1048574⟩)
private def q111_417 : Point := (66,⟨[191,367,6121,16381,74167,131071,524287,770047],[1],21267686369428585384119737918646970551,125,770048⟩)
private def q111_418 : Point := (66,⟨[47,191,367,16381,74167,131071,524287,783487],[1],166153803462509203514113903580555697,118,783488⟩)
private def q111_419 : Point := (67,⟨[47,191,367,6121,16381,131071,445001],[],4951773854122772924904327373,93,445002⟩)
private def q111_420 : Point := (67,⟨[47,191,367,6121,16381,74167,131071,524287],[1],1298078246344890004186273931560551,111,524288⟩)
private def q111_421 : Point := (67,⟨[191,367,6121,16381,74167,131071,288767],[],5070610261718557292254237888451,103,288768⟩)
private def q111_422 : Point := (64,⟨[367,6121,16381,131071,144383,149503,524287,3104887],[],43556146252159662070758120864687727838269,136,3104888⟩)
private def q111_423 : Point := (62,⟨[127,191,367,6121,16381,149503,1155061,4194271,16777183],[],2787593369517841174280031891583782394340377,142,16777184⟩)
private def q111_424 : Point := (64,⟨[127,191,367,6121,16381,131071,149503,524287,1155061],[],2722259961221679245701484408721918740953,132,1155062⟩)
private def q111_425 : Point := (66,⟨[127,191,367,6121,16381,131071,144383,149503,524287],[],340283378956669573755946589300908604459,129,524288⟩)
private def q111_426 : Point := (67,⟨[127,191,367,6121,16381,131071,144383,149503],[],649040275567903788871260567782357,110,149504⟩)
private def q111_427 : Point := (67,⟨[127,367,6121,16381,131071,144383,223087],[],5070638340011141016796661885083,103,223088⟩)
private def q111_428 : Point := (67,⟨[47,191,6121,16381,131071,149503,372871],[1],5070648673219792815296720909241,103,372872⟩)
private def q111_429 : Point := (67,⟨[47,367,6121,16381,131071,149503,388111],[1],10141298414418812199664474349697,104,388112⟩)
private def q111_430 : Point := (68,⟨[47,127,191,367,6121,16381,131071,149503],[1],633832784019409724350150225839,100,149504⟩)
private def q111_431 : Point := (68,⟨[73,127,191,367,6121,16381,131071,144383],[],316916316839508080691370885187,99,144384⟩)
private def q111_432 : Point := (69,⟨[47,73,127,191,367,6121,16381,131071],[1],309490734188724707046420249,89,131072⟩)
private def q111_433 : Point := (69,⟨[47,191,367,6121,16381,74167],[1],18889704746585674319463,75,74168⟩)
private def q111_434 : Point := (69,⟨[47,73,191,367,6121,16381,48767],[],302233153516174225312333,79,48768⟩)
private def q111_435 : Point := (69,⟨[73,127,367,6121,16381,53861],[],4722402181941469585489,73,53862⟩)
private def q111_436 : Point := (69,⟨[73,127,191,367,6121,8191,18047,131071],[],19807518605793931833781966913,95,131072⟩)
private def q111_437 : Point := (69,⟨[367,6121,8191,18541,53861],[],4722435764960454223609,73,53862⟩)
private def q111_438 : Point := (70,⟨[47,191,367,6121,8191,18541],[1],2361261721582406429439,72,18542⟩)
private def q111_439 : Point := (70,⟨[47,73,127,191,6121,8191,11743],[1],37779008050402579944861,76,11744⟩)
private def q111_440 : Point := (70,⟨[127,191,367,6121,8191,13723],[1],4722434024731814777097,73,13724⟩)
private def q111_441 : Point := (70,⟨[47,73,127,191,367,8191,12241],[1],2361196182682516997589,72,12242⟩)
private def q111_442 : Point := (70,⟨[47,73,127,191,367,6121,16381],[1],2361244929761157746919,72,16382⟩)
private def q111_443 : Point := (66,⟨[73,8807,12241,131071,388111,524287,770047],[],41538400082444093522870124000604063,116,770048⟩)
private def q111_444 : Point := (66,⟨[47,73,8807,12241,131071,524287,776221],[],5070605531188883368638735545693,103,776222⟩)
private def q111_445 : Point := (67,⟨[47,73,8807,12241,131071,388111,524287],[],2535306031806983723818021274063,102,524288⟩)
private def q111_446 : Point := (66,⟨[47,73,127,191,8807,131071,524287,783421],[],10141211422592367811807589727661,104,783422⟩)
private def q111_447 : Point := (68,⟨[47,73,127,191,8807,131071,391711],[],9671443662889793451193873,84,391712⟩)
private def q111_448 : Point := (68,⟨[47,8807,12241,149503,388111],[],75558222898434751076009,77,388112⟩)
private def q111_449 : Point := (69,⟨[47,73,127,191,8807,12241,131071],[],302233386035709902545663,79,131072⟩)
private def q111_450 : Point := (69,⟨[47,127,191,8807,12241,149503],[],4722401098776720466183,73,149504⟩)
private def q111_451 : Point := (70,⟨[47,73,127,191,8807,12241],[],2305875335014685953,62,12242⟩)
private def q111_452 : Point := (65,⟨[6121,9343,11743,131071,524287,770047,776221],[1],21267698291962678659654937129756285041,125,776222⟩)
private def q111_453 : Point := (66,⟨[47,6121,9343,131071,388111,524287,563663],[],10384626747296775463411375609162457,114,563664⟩)
private def q111_454 : Point := (66,⟨[6121,9343,11743,131071,388111,524287,770047],[1],10633862845493650876847363449799530731,124,770048⟩)
private def q111_455 : Point := (68,⟨[47,6121,9343,11743,131071,388111],[1],1237948534243159701611615013,91,388112⟩)
private def q111_456 : Point := (68,⟨[47,127,191,6121,9343,11743,131071,524287],[1],40565124717416508069612650374197,106,524288⟩)
private def q111_457 : Point := (69,⟨[47,127,191,6121,9343,70457],[],1180595015157300828913,71,70458⟩)
private def q111_458 : Point := (69,⟨[47,127,191,6121,9343,11743,131071],[1],77371982744978433700649931,87,131072⟩)
private def q111_459 : Point := (66,⟨[127,191,367,97927,131071,770047,896927],[],20282415236217626428660642403159,105,896928⟩)
private def q111_460 : Point := (67,⟨[47,127,191,367,9343,97927,131071,524287],[1],20282425502936485042961710070091,105,524288⟩)
private def q111_461 : Point := (67,⟨[127,191,367,9343,97927,131071,770047],[1],633826182795192753890705872293,100,770048⟩)
private def q111_462 : Point := (68,⟨[47,127,191,367,9343,97927,131071],[1],38685730340322161417242293,86,131072⟩)
private def q111_463 : Point := (68,⟨[47,191,9343,97927,372871],[1],2361201278062970969277,72,372872⟩)
private def q111_464 : Point := (63,⟨[127,191,367,9343,131071,144383,6267367,16777183],[],42535296759176457680393274059160883337,126,16777184⟩)
private def q111_465 : Point := (66,⟨[127,191,367,9343,131071,144383,391711,524287],[],83076875733567183278964774130165169,117,524288⟩)
private def q111_466 : Point := (67,⟨[367,9343,12241,131071,144383,388111],[],79228431914501014823050141231,97,388112⟩)
private def q111_467 : Point := (67,⟨[191,9343,12241,131071,144383,372871],[],39614211785480977485003297143,96,372872⟩)
private def q111_468 : Point := (67,⟨[47,367,9343,131071,146891,388111],[],309486098763772608052098629,89,388112⟩)
private def q111_469 : Point := (67,⟨[191,9343,12241,131071,288767,372871],[],79228697939909722234694854007,97,372872⟩)
private def q111_470 : Point := (65,⟨[47,191,9343,131071,391711,524287,745741],[1],1298079951869024094603406863794487,111,745742⟩)
private def q111_471 : Point := (65,⟨[367,9343,131071,388111,391711,524287,770047],[1],21267745071305790471702357970493561949,125,770048⟩)
private def q111_472 : Point := (68,⟨[47,367,9343,12241,131071,388111],[1],77372051418412438376055837,87,388112⟩)
private def q111_473 : Point := (68,⟨[127,191,367,9343,12241,131071,288767],[],9903613802846700986767253153,94,288768⟩)
private def q111_474 : Point := (68,⟨[47,191,367,9343,12241,131071,195071],[],2475899332465932304927385329,92,195072⟩)
private def q111_475 : Point := (68,⟨[47,191,9343,12241,131071,372871],[1],38686021635184321044620661,86,372872⟩)
private def q111_476 : Point := (68,⟨[127,191,367,9343,12241,131071,144383],[],4951789753318125785053057697,93,144384⟩)
private def q111_477 : Point := (68,⟨[47,127,191,367,9343,131071,146891],[],19342931011264386099646123,85,146892⟩)
private def q111_478 : Point := (69,⟨[47,127,191,367,9343,97927],[1],295150951318919985483,69,97928⟩)
private def q111_479 : Point := (69,⟨[47,127,191,367,9343,12241,131071],[1],4835765673367749220424019,83,131072⟩)
private def q111_480 : Point := (70,⟨[47,127,191,367,9343,12241],[1],36894245663554479789,66,12242⟩)
private def q111_481 : Point := (68,⟨[47,11743,12241,28031,388111],[],18889544405275519287857,75,388112⟩)
private def q111_482 : Point := (65,⟨[73,127,11743,36671,131071,391711,524287,770047],[],21267685101289380541660048837629747319,125,770048⟩)
private def q111_483 : Point := (68,⟨[47,73,127,11743,12241,36671,131071],[],77371833247507263648030647,87,131072⟩)
private def q111_484 : Point := (68,⟨[47,73,127,11743,12241,146683],[],2361202883158540978861,72,146684⟩)
private def q111_485 : Point := (68,⟨[47,73,191,11743,12241,48767,131071],[],154744713134132823256419127,88,131072⟩)
private def q111_486 : Point := (68,⟨[47,191,12241,70457,74167],[],147576126243574603231,68,74168⟩)
private def q111_487 : Point := (69,⟨[47,73,127,191,12241,70457],[],18447264503137246303,65,70458⟩)
private def q111_488 : Point := (69,⟨[47,73,191,11743,12241,48767],[],1180617475521914254537,71,48768⟩)
private def q111_489 : Point := (69,⟨[47,73,127,191,11743,24481],[1],18446772812296774731,65,24482⟩)
private def q111_490 : Point := (69,⟨[47,73,127,191,11743,97927],[1],73789351790767789677,67,97928⟩)
private def q111_491 : Point := (69,⟨[73,127,11743,12241,53861],[],18447183830031236221,65,53862⟩)
private def q111_492 : Point := (69,⟨[47,127,191,11743,12241,28031],[],1180599567234034261759,71,28032⟩)
private def q111_493 : Point := (69,⟨[47,191,11743,12241,74167],[1],73789110399745798107,67,74168⟩)
private def q111_494 : Point := (70,⟨[47,73,127,191,11743,12241],[1],9223763163078502491,64,12242⟩)
private def q111_495 : Point := (64,⟨[191,13723,24481,524287,745741,4194271],[1],81129642119831081995065054769251,107,4194272⟩)
private def q111_496 : Point := (63,⟨[24481,524287,776221,4194271,10072681],[1],324518587524233176683675106367727,109,10072682⟩)
private def q111_497 : Point := (64,⟨[367,13723,24481,524287,776221,4194271],[1],162259309870965241656341243098947,108,4194272⟩)
private def q111_498 : Point := (63,⟨[367,13723,24481,1048573,3104887,4194271],[1],1298074495248970513673089857142011,111,4194272⟩)
private def q111_499 : Point := (65,⟨[367,13723,24481,131071,524287,776221],[1],5070604642403241275811291896547,103,776222⟩)
private def q111_500 : Point := (65,⟨[367,13723,24481,131071,388111,1048573],[1],5070606339106311017787674435283,103,1048574⟩)
private def q111_501 : Point := (67,⟨[367,13723,24481,131071,388111],[1],4835720869320792179264271,83,388112⟩)
private def q111_502 : Point := (68,⟨[127,191,367,13723,24481,131071],[1],302233333059651635466177,79,131072⟩)
private def q111_503 : Point := (68,⟨[191,367,12241,18047,18541,131071],[],9671508946232618017580813,84,131072⟩)
private def q111_504 : Point := (70,⟨[127,191,367,12241,13723],[1],1152984560613038607,61,13724⟩)
private def q111_505 : Point := (70,⟨[73,127,191,367,12241,18047],[],36896150080715977193,66,18048⟩)
private def q111_506 : Point := (71,⟨[47,73,127,191,367,6121,8191],[1],1180694537554095788109,71,8192⟩)
private def q111_507 : Point := (71,⟨[47,73,127,191,6121,8807],[],1153031854066243993,61,8808⟩)
private def q111_508 : Point := (71,⟨[47,73,127,191,367,12241],[1],288267144754305579,59,12242⟩)
private def q111_509 : Point := (71,⟨[47,127,191,367,6121,9343],[1],18448629826535166309,65,9344⟩)
private def q111_510 : Point := (68,⟨[73,3061,6143,11743,388111,98554111],[],158456327393917047453419496109,98,98554112⟩)
private def q111_511 : Point := (68,⟨[47,127,191,3061,6143,8191,524287,1714477],[],40564823711419526368416558805921,106,1714478⟩)
private def q111_512 : Point := (69,⟨[47,73,127,191,3061,6143,8191,11743,524287],[],20282423685796638487734185092147,105,524288⟩)
private def q111_513 : Point := (69,⟨[47,73,3061,6143,8191,11743,388111],[],618970035162997951221690563,90,388112⟩)
private def q111_514 : Point := (69,⟨[47,73,127,191,3061,6143,11743,1048447],[],4951768316967431160930214477,93,1048448⟩)
private def q111_515 : Point := (66,⟨[127,191,367,3061,6143,13723,131071,262111,1048573],[],21267660306359113765653415318012620491,125,1048574⟩)
private def q111_516 : Point := (67,⟨[127,191,367,3061,6143,13723,131071,262111,524287],[],10633840294419273316071586963268063129,124,524288⟩)
private def q111_517 : Point := (65,⟨[191,3061,6143,8191,13723,131071,745741,1048573],[],10633827944894396486504259834444151679,124,1048574⟩)
private def q111_518 : Point := (67,⟨[191,3061,6143,8191,13723,131071,372871,524287],[],2658463086389327900423580632913496031,122,524288⟩)
private def q111_519 : Point := (65,⟨[367,3061,6143,13723,131071,524287,776221,1048447],[],1361130191801507406918250519135369196149,131,1048448⟩)
private def q111_520 : Point := (65,⟨[367,3061,6143,13723,131071,388111,1048447,1048573],[],1361130647256810594100623332761581011461,131,1048574⟩)
private def q111_521 : Point := (68,⟨[367,3061,6143,8191,13723,131071,388111],[],10141252277290364265117013729321,104,388112⟩)
private def q111_522 : Point := (68,⟨[127,191,367,3061,6143,13723,131071,262111],[],20282479432866489758608523505767,105,262112⟩)
private def q111_523 : Point := (63,⟨[191,367,3061,74167,131071,524287,770047,1048447,1572511],[],356812208655054805724027212112007255140174029,149,1572512⟩)
private def q111_524 : Point := (65,⟨[191,367,3061,8191,49141,74167,131071,524287,770047],[],87112494112743185345736706681077086595247,137,770048⟩)
private def q111_525 : Point := (67,⟨[47,191,367,3061,8191,49141,74167,131071],[],10141261549826775336402488834081,104,131072⟩)
private def q111_526 : Point := (62,⟨[47,191,3061,49141,131071,149503,524221,524287,745741],[],1393797602150028049240416767310120961706399,141,745742⟩)
private def q111_527 : Point := (62,⟨[47,367,3061,49141,131071,149503,388111,524221,1048573],[],2787596577415593916826342722558540428667567,142,1048574⟩)
private def q111_528 : Point := (62,⟨[367,3061,49141,131071,149503,388111,524221,524287,770047],[],22835983285038094216975491137393720765795164373,155,770048⟩)
private def q111_529 : Point := (65,⟨[47,191,3061,49141,131071,149503,262111,372871],[],664617914406426043958067990775448417,120,372872⟩)
private def q111_530 : Point := (65,⟨[47,367,3061,49141,131071,149503,262111,388111],[],1329235968794572758185291141847549289,121,388112⟩)
private def q111_531 : Point := (67,⟨[47,127,191,367,3061,8191,49141,131071,149503],[],2596180595634669784756145234356583,112,149504⟩)
private def q111_532 : Point := (68,⟨[47,73,127,191,367,3061,8191,49141,131071],[],1267674785665377245187043752353,101,131072⟩)
private def q111_533 : Point := (70,⟨[47,73,127,191,3061,6143,8191,11743],[],38685726874396348732152781,86,11744⟩)
private def q111_534 : Point := (70,⟨[127,191,367,3061,6143,8191,13723],[],4835775270208146509602937,83,13724⟩)
private def q111_535 : Point := (70,⟨[127,191,3061,6143,11743,13723],[],18890444652336323299703,75,13724⟩)
private def q111_536 : Point := (71,⟨[47,73,127,191,367,3061,6143,8191],[],1209031913727621560478589,81,8192⟩)
private def q111_537 : Point := (69,⟨[127,191,3061,8191,9343,11743,18047],[],309485919617499785223411797,89,18048⟩)
private def q111_538 : Point := (71,⟨[47,73,127,191,3061,8191,11743],[1],18892590041215862965401,75,11744⟩)
private def q111_539 : Point := (71,⟨[47,73,127,191,3061,8191,8807],[],4723013440432260499483,73,8808⟩)
private def q111_540 : Point := (72,⟨[47,73,127,191,367,3061,6143],[],147604921710123496579,68,6144⟩)
private def q111_541 : Point := (72,⟨[47,73,127,191,367,6121],[1],144145347033829299,58,6122⟩)
private def q111_542 : Point := (73,⟨[47,73,127,191,367,3061],[1],72084448173591159,57,3062⟩)
private def q111_543 : Point := (74,⟨[47,73,127,191,367,1531],[1],36053998743472089,56,1532⟩)
private def q111_544 : Point := (74,⟨[73,127,191,367,383,751],[1],144118290375934341,58,752⟩)
private def q111_545 : Point := (68,⟨[73,2251,8191,70351,131071,388111],[],1237944698175938014360939331,91,388112⟩)
private def q111_546 : Point := (69,⟨[73,127,191,2251,8191,70351,131071],[],77371742990159331774552397,87,131072⟩)
private def q111_547 : Point := (68,⟨[73,4397,8191,72031,131071,388111],[],2475890217165909915158282917,92,388112⟩)
private def q111_548 : Point := (69,⟨[73,127,191,4397,8191,72031,131071],[],154743537281327962392187979,88,131072⟩)
private def q111_549 : Point := (70,⟨[73,127,191,4397,8191,72031],[],1180608504408511130549,71,72032⟩)
private def q111_550 : Point := (70,⟨[73,127,191,2251,8191,70351],[],590304056504942601907,70,70352⟩)
private def q111_551 : Point := (67,⟨[73,127,733,4583,131071,144061,262111],[],39614284989511458165727147753,96,262112⟩)
private def q111_552 : Point := (68,⟨[73,127,733,4583,8191,131071,144061],[],1237951128907555782990683593,91,144062⟩)
private def q111_553 : Point := (69,⟨[73,127,733,8191,72031,73327],[],75558611113271188620917,77,73328⟩)
private def q111_554 : Point := (69,⟨[73,127,733,4583,8191,72031,131071],[],618979861075101176616863203,90,131072⟩)
private def q111_555 : Point := (70,⟨[73,127,733,4583,8191,72031],[],4722477596685011761693,73,72032⟩)
private def q111_556 : Point := (64,⟨[73,127,191,733,6143,16381,144061,1048573,4194271],[],21267652492104996560397388538887723289,125,4194272⟩)
private def q111_557 : Point := (65,⟨[73,191,6143,16381,131071,144061,524287,744727],[],2658456160947524528229881719746987527,122,744728⟩)
private def q111_558 : Point := (65,⟨[127,733,6143,16381,131071,144061,524287,892351],[],21267654011942090874624848364419424187,125,892352⟩)
private def q111_559 : Point := (66,⟨[73,127,191,733,6143,16381,131071,144061,524287],[],332307466331643684004269912562545491,119,524288⟩)
private def q111_560 : Point := (67,⟨[127,191,733,6143,16381,72031,131071,149503],[],649039422118004542810309159365833,110,149504⟩)
private def q111_561 : Point := (68,⟨[73,127,191,733,6143,16381,72031,131071],[],316915900113137071665134269103,99,131072⟩)
private def q111_562 : Point := (64,⟨[73,127,191,733,49141,131071,144061,524287,1048447],[],170141260059790459734968167684352498779,128,1048448⟩)
private def q111_563 : Point := (64,⟨[73,127,191,733,8191,49141,131071,144061,1048573],[],2658457188738913442003889058689789073,122,1048574⟩)
private def q111_564 : Point := (64,⟨[127,733,8191,49141,131071,144061,524287,892351],[],85070615836420111215474408626843584259,127,892352⟩)
private def q111_565 : Point := (65,⟨[73,127,191,733,8191,49141,131071,144061,524287],[],1329229862024254593402550879064493787,121,524288⟩)
private def q111_566 : Point := (62,⟨[127,191,733,72031,131071,149503,1048447,1572511,16777183],[],178405962900122149421914184248376402585635261,148,16777184⟩)
private def q111_567 : Point := (65,⟨[127,191,733,8191,49141,72031,131071,149503,524287],[],1361131722634352310474456922094012610847,131,524288⟩)
private def q111_568 : Point := (63,⟨[73,733,49141,72031,131071,524221,776221],[],2596150156225098798713022937383953,112,776222⟩)
private def q111_569 : Point := (62,⟨[73,733,72031,131071,262111,524287,776221,1572511],[],21778072125707277088161475488934665909071,135,1572512⟩)
private def q111_570 : Point := (62,⟨[73,733,72031,131071,262111,388111,1048573,1572511],[],21778079412988466346216322208115857829119,135,1572512⟩)
private def q111_571 : Point := (63,⟨[73,733,49141,72031,131071,262111,388111,1048573],[],680565414444583360446709936928276730389,130,1048574⟩)
private def q111_572 : Point := (64,⟨[73,733,49141,72031,131071,388111,524221],[],1298076750413450962892410853675723,111,524222⟩)
private def q111_573 : Point := (65,⟨[73,733,49141,72031,131071,262111,388111],[],649039613307402880339957196044793,110,388112⟩)
private def q111_574 : Point := (66,⟨[73,127,191,733,8191,49141,131071,144061],[],2535309595744801212699439198501,102,144062⟩)
private def q111_575 : Point := (66,⟨[73,127,191,733,49141,72031,131071,262111],[],40565080350718407023780160068791,106,262112⟩)
private def q111_576 : Point := (66,⟨[127,733,8191,49141,72031,131071,223087],[],20282526639286744424065350194639,105,223088⟩)
private def q111_577 : Point := (65,⟨[73,733,49141,144061,262111,388111],[],9903565365758089202591694773,94,388112⟩)
private def q111_578 : Point := (66,⟨[127,191,733,8191,49141,144061,149503],[],39614249695332438322114476541,96,149504⟩)
private def q111_579 : Point := (67,⟨[73,127,191,733,8191,49141,144061],[],19343024740368206641434331,85,144062⟩)
private def q111_580 : Point := (67,⟨[73,127,191,733,8191,49141,72031,131071],[],1267663597303182514018043085271,101,131072⟩)
private def q111_581 : Point := (68,⟨[73,127,191,733,8191,49141,72031],[],9671579505025387110940201,84,72032⟩)
private def q111_582 : Point := (70,⟨[73,127,191,733,2251,8191,24571],[],151123602973045137157651,78,24572⟩)
private def q111_583 : Point := (72,⟨[73,127,191,733,2251,6143],[],4612677129151258313,63,6144⟩)
private def q111_584 : Point := (72,⟨[73,127,191,2251,4397],[],4504276395937319,53,4398⟩)
private def q111_585 : Point := (73,⟨[73,127,191,733,2251],[1],2252650396785573,52,2252⟩)
private def q111_586 : Point := (68,⟨[73,191,751,6091,16381,70351],[],18889852752829374510121,75,70352⟩)
private def q111_587 : Point := (65,⟨[733,6007,8191,9343,131071,146683,194911],[],324519464689328697429940164839033,109,194912⟩)
private def q111_588 : Point := (71,⟨[73,191,733,6007,6091],[1],288310733832708813,59,6092⟩)
private def q111_589 : Point := (60,⟨[191,733,6091,9343,524287,786271,2096893,4194271,6152191,2147483647],[],98079714661892170478924951836008603452433834471898775101,187,2147483648⟩)
private def q111_590 : Point := (65,⟨[191,733,751,6091,8191,9343,131071,524287,786271],[],680565981039681101693131040182052543281,130,786272⟩)
private def q111_591 : Point := (67,⟨[191,733,751,8191,9343,24571,194911],[],9903594696502488845903838913,94,194912⟩)
private def q111_592 : Point := (71,⟨[73,191,733,751,6091,6143],[],73807819837338771929,67,6144⟩)
private def q111_593 : Point := (72,⟨[73,191,733,1523,6007],[1],72089516931081189,57,6008⟩)
private def q111_594 : Point := (73,⟨[73,191,733,751,1523],[1],9012689731187277,54,1524⟩)
private def q111_595 : Point := (75,⟨[73,127,191,367,563],[1],282090711015951,49,564⟩)
private def q111_596 : Point := (65,⟨[73,127,191,1471,131071,144061,524287,783487],[],5192298676970288820228912731501413,113,783488⟩)
private def q111_597 : Point := (65,⟨[127,1471,6121,131071,144061,524287,892351],[],2596149742731359367246885226935803,112,892352⟩)
private def q111_598 : Point := (67,⟨[73,127,191,1471,6121,131071,144061],[],77371525879084242040747117,87,144062⟩)
private def q111_599 : Point := (64,⟨[73,2251,16381,131071,388111,16777183,36021847],[],21267648428781192854665040153114482271,125,36021848⟩)
private def q111_600 : Point := (65,⟨[73,1471,2251,3061,16381,131071,388111,16777183],[],2658456127398863508683460093361490483,122,16777184⟩)
private def q111_601 : Point := (67,⟨[73,1471,2251,3061,16381,131071,388111],[],158456644801386711266334765101,98,388112⟩)
private def q111_602 : Point := (69,⟨[73,127,191,1471,2251,3061,16381],[],75558787354754467057597,77,16382⟩)
private def q111_603 : Point := (70,⟨[73,127,191,1471,2251,6121],[],9223667075399603557,64,6122⟩)
private def q111_604 : Point := (61,⟨[127,191,9007,9343,24481,524221,12050431,67108351],[],5444518016505100243077696862069573201069,133,67108352⟩)
private def q111_605 : Point := (62,⟨[127,191,9007,9343,24481,131071,524221,12050431],[],10633824409444064479552430149987160749,124,12050432⟩)
private def q111_606 : Point := (62,⟨[127,191,9007,9343,24481,131071,262111,524287,12050431],[],2787593266658709928597328814589927913671633,142,12050432⟩)
private def q111_607 : Point := (63,⟨[127,191,1471,9007,9343,24481,131071,262111,524287],[],340282409422116296501483696828917070353,129,524288⟩)
private def q111_608 : Point := (60,⟨[1471,8191,9343,24481,131071,776221,16777183,73785343],[],89202980976202123619422374770331213329324189,147,73785344⟩)
private def q111_609 : Point := (61,⟨[1471,8191,9007,9343,24481,131071,776221,16777183],[],10889035911273767846279949251660634530861,134,16777184⟩)
private def q111_610 : Point := (59,⟨[9007,9343,24481,388111,524287,1048447,4194271,24100861],[],11417982076035904356378086604841664317695595133,154,24100862⟩)
private def q111_611 : Point := (61,⟨[1471,9007,9343,24481,388111,524287,1048447,4194271],[],696898406818279865944713153431410114822463,140,4194272⟩)
private def q111_612 : Point := (57,⟨[8191,9343,24481,388111,1048573,24100861,33554167,73785343],[],11692013140289060580583123513268614963490346132383,164,73785344⟩)
private def q111_613 : Point := (61,⟨[1471,8191,9007,9343,24481,388111,1048573,4194271],[],10889037607783622592690215356750445528381,134,4194272⟩)
private def q111_614 : Point := (62,⟨[1471,8191,9007,9343,24481,131071,524287,776221],[],340282392509755059763166185485692031629,129,776222⟩)
private def q111_615 : Point := (64,⟨[1471,8191,9007,9343,24481,131071,388111],[],324519615108846826794521066699297,109,388112⟩)
private def q111_616 : Point := (60,⟨[6121,9343,16381,144103,388111,524287,4194271,12050431],[],356811951986875532826759119394875086215927821,149,12050432⟩)
private def q111_617 : Point := (62,⟨[1471,6121,9343,16381,131071,144103,388111,524287],[],1361130015060584308655683259817897785261,131,524288⟩)
private def q111_618 : Point := (67,⟨[127,191,1471,8191,9007,9343,12241],[],77375455686535558477110049,87,12242⟩)
private def q111_619 : Point := (59,⟨[191,1471,18013,18541,24481,2096893,16777183,67108351],[],1393796594648032234604678051448595186162549,141,67108352⟩)
private def q111_620 : Point := (61,⟨[191,1471,18013,18541,24481,131071,524287,2096893],[],85070599273333391688406243105873581781,127,2096894⟩)
private def q111_621 : Point := (62,⟨[191,1471,18013,18541,24481,131071,524287,1048447],[],42535319921583301825860671176652236999,126,1048448⟩)
private def q111_622 : Point := (63,⟨[191,1471,8191,18541,24481,144103,524287],[],20282454414090410102120239361467,105,524288⟩)
private def q111_623 : Point := (67,⟨[73,127,191,1471,8191,12241,18013],[],1209053774705183350430101,81,18014⟩)
private def q111_624 : Point := (68,⟨[73,127,191,1471,8191,9007,12241],[],604560447941463744924439,80,12242⟩)
private def q111_625 : Point := (72,⟨[73,127,191,563,1471,3061],[],1153659027523673081,61,3062⟩)
private def q111_626 : Point := (68,⟨[73,191,761,6007,12241,94207],[],18889989275613498100199,75,94208⟩)
private def q111_627 : Point := (69,⟨[23,191,761,6007,6121,9343],[],295151737153927902481,69,9344⟩)
private def q111_628 : Point := (61,⟨[73,12241,94207,131071,524287,2325613,6152191,33548287],[],713623862392402034464162020465608872740166619,150,33548288⟩)
private def q111_629 : Point := (64,⟨[73,751,12241,16381,94207,131071,524287,1162807],[],21267661646401141358451265041093622163,125,1162808⟩)
private def q111_630 : Point := (65,⟨[73,191,751,761,12241,16381,94207,131071,524287],[],2658459992041716551063288942178709859,122,524288⟩)
private def q111_631 : Point := (64,⟨[23,73,16381,97927,131071,290701,6152191],[],162259311372775796469940171201921,108,6152192⟩)
private def q111_632 : Point := (63,⟨[23,73,761,16381,97927,131071,573763,16777183],[],664614068046429854437477728016936439,120,16777184⟩)
private def q111_633 : Point := (64,⟨[23,73,761,16381,97927,131071,524287,573763],[],20769190864393537883771184089058071,115,573764⟩)
private def q111_634 : Point := (65,⟨[23,73,191,751,761,16381,97927,131071,524287],[],5192306765649708098267093585537197,113,524288⟩)
private def q111_635 : Point := (65,⟨[23,73,751,16381,97927,131071,290701],[],19807048064820260481009947281,95,290702⟩)
private def q111_636 : Point := (54,⟨[23,191,761,149503,1048573,33548287,49217527,200555743,1073733343],[],47890485722658235305652641657650753635845061391163259,176,1073733344⟩)
private def q111_637 : Point := (54,⟨[23,191,761,149503,1048573,33548287,33554167,49217527,1604445943],[],11972621434352866310457346196331796558324995754729771,174,1604445944⟩)
private def q111_638 : Point := (55,⟨[23,149503,1048573,6152191,6267367,33548287,33554167,148839421],[],5986310751725992880689521955575783903329084764720657,173,148839422⟩)
private def q111_639 : Point := (56,⟨[23,149503,1048573,6152191,6267367,33548287,33554167,74419711],[],2993155395972960291003629372235361468412339672330587,172,74419712⟩)
private def q111_640 : Point := (57,⟨[23,191,761,149503,1048573,6152191,6267367,33548287,33554167],[],5846006711314234360002668283457618167788934086467,163,33554168⟩)
private def q111_641 : Point := (58,⟨[23,191,761,16381,149503,1048573,6152191,6267367,33554167],[],2854495549595079863577049676226963338144523721,152,33554168⟩)
private def q111_642 : Point := (62,⟨[23,191,751,761,16381,131071,149503,783421,1048573],[],170141293684890662333634227491622820139,128,1048574⟩)
private def q111_643 : Point := (65,⟨[23,191,751,761,16381,131071,149503,391711],[],81130026646803224654604750537613,107,391712⟩)
private def q111_644 : Point := (67,⟨[23,73,191,751,761,12241,16381,131071],[],1237957404023928860411699173,91,131072⟩)
private def q111_645 : Point := (67,⟨[73,191,751,761,12241,16381,94207],[],38686053380588040452288867,86,94208⟩)
private def q111_646 : Point := (67,⟨[191,751,761,8191,24481,26863],[],151116426895414585709561,78,26864⟩)
private def q111_647 : Point := (68,⟨[23,73,191,751,761,12241,16381],[],9444937507335176052763,74,16382⟩)
private def q111_648 : Point := (72,⟨[23,73,191,751,761,3061],[],144180029514154483,58,3062⟩)
private def q111_649 : Point := (60,⟨[73,191,194911,391711,524287,4194271,6152191,24100861],[],89202990217844567192740464894113238731837317,147,24100862⟩)
private def q111_650 : Point := (62,⟨[73,191,1471,194911,391711,524287,4194271,6152191],[],5444519123630037878751353483149028334487,133,6152192⟩)
private def q111_651 : Point := (65,⟨[751,1471,12241,131071,194911,223087],[],19807052686862496003785753519,95,223088⟩)
private def q111_652 : Point := (65,⟨[73,191,751,1471,12241,131071,194911,524287],[],649039173843805200565260638924617,110,524288⟩)
private def q111_653 : Point := (66,⟨[751,1471,6091,12241,131071,223087],[],618973572121016582743195739,90,223088⟩)
private def q111_654 : Point := (66,⟨[73,191,751,1471,12241,131071,194911],[],1237946342067999398354833591,91,194912⟩)
private def q111_655 : Point := (67,⟨[191,751,1471,6091,12241,149503],[],604469657153083991468011,80,149504⟩)
private def q111_656 : Point := (67,⟨[73,191,751,1471,6091,97927],[],2361201280129956308347,72,97928⟩)
private def q111_657 : Point := (60,⟨[191,751,1471,1523,24481,149503,1048573,2096893,4194271],[],2787593822103675790947656806763866035562757,142,4194272⟩)
private def q111_658 : Point := (63,⟨[1471,1523,8191,24481,131071,149503,524287,573763],[],680565496807779673946923091333837844103,130,573764⟩)
private def q111_659 : Point := (60,⟨[1523,24481,131071,223087,262111,1048573,6152191,12050431],[],5708991089618356828923771878215797136985052841,153,12050432⟩)
private def q111_660 : Point := (65,⟨[751,1471,1523,8191,24481,131071,223087],[],2535318890750571895375061883277,102,223088⟩)
private def q111_661 : Point := (70,⟨[73,191,751,1471,3061,6091],[],73806377388031863121,67,6092⟩)
private def q111_662 : Point := (70,⟨[73,191,751,1471,1523,6121],[],36903218383539182093,66,6122⟩)
private def q111_663 : Point := (73,⟨[73,191,383,751,1471,1523],[],2309088815699314939,62,1524⟩)
private def q111_664 : Point := (74,⟨[73,127,191,383,751,1471],[1],577651240171660533,60,1472⟩)
private def q111_665 : Point := (75,⟨[23,73,127,191,383,563],[],2256981901307459,52,564⟩)
private def q111_666 : Point := (76,⟨[23,73,127,191,281],[1],8823654252453,44,282⟩)
private def q111_667 : Point := (76,⟨[47,73,127,191,367],[1,1],70647940059057,47,368⟩)
private def q111_668 : Point := (68,⟨[127,733,1123,9343,195967,524287,786431],[],20282411138968527641174974382857,105,786432⟩)
private def q111_669 : Point := (69,⟨[127,733,1123,9343,195967,524287],[1],77371356694872891485107941,87,524288⟩)
private def q111_670 : Point := (70,⟨[127,733,1123,1531,9343,131071],[1],151115837475799685940729,78,131072⟩)
private def q111_671 : Point := (71,⟨[127,733,1123,1531,9343],[1],1152931140189665799,61,9344⟩)
private def q111_672 : Point := (65,⟨[73,127,733,3371,12241,131071,262111,524287],[],1298076474107077165886984351451367,111,524288⟩)
private def q111_673 : Point := (61,⟨[73,127,733,3371,524287,783421,2096893,4194271],[],21267649152147852283402248535216741201,125,4194272⟩)
private def q111_674 : Point := (63,⟨[73,127,733,3371,131071,524287,783421,1048447],[],332307255707044410879765463027320379,119,1048448⟩)
private def q111_675 : Point := (64,⟨[73,127,733,3371,8191,131071,524287,783421],[],2596152911397906398240596718438587,112,783422⟩)
private def q111_676 : Point := (65,⟨[73,127,733,3371,8191,131071,391711,524287],[],1298078112632397284679913330350217,111,524288⟩)
private def q111_677 : Point := (66,⟨[73,127,733,3371,12241,131071,262111],[],2475889110557914207079298841,92,262112⟩)
private def q111_678 : Point := (67,⟨[127,733,3371,8191,12241,149503],[],1208935979193287370650161,81,149504⟩)
private def q111_679 : Point := (67,⟨[73,127,733,3371,8191,12241,131071],[],77371829891076205386979321,87,131072⟩)
private def q111_680 : Point := (67,⟨[73,127,733,3371,8191,97927],[],4722389532521117308897,73,97928⟩)
private def q111_681 : Point := (66,⟨[127,4397,12241,16381,82051],[],2361209362388617673893,72,82052⟩)
private def q111_682 : Point := (63,⟨[281,18541,70351,131071,262111,391711],[],1267653325212633896089817558677,101,391712⟩)
private def q111_683 : Point := (64,⟨[281,8191,18541,70351,131071,391711],[],39614317547972745298257973237,96,391712⟩)
private def q111_684 : Point := (67,⟨[73,127,281,4397,12241,16381],[],590309534931660971159,70,16382⟩)
private def q111_685 : Point := (67,⟨[281,4397,8191,12241,18541],[],590313732874901432879,70,18542⟩)
private def q111_686 : Point := (70,⟨[73,127,281,4397,6121],[],18019588513978859,55,6122⟩)
private def q111_687 : Point := (67,⟨[127,281,733,6143,8191,9343,12241],[],38687247054999548054678693,86,12242⟩)
private def q111_688 : Point := (63,⟨[281,733,12241,16381,49141,74167,131071],[],5070631399555370598348071930797,103,131072⟩)
private def q111_689 : Point := (58,⟨[127,733,16381,131071,391711,524287,1312813,6290047],[],87112295521663423347323074027206925593899,137,6290048⟩)
private def q111_690 : Point := (60,⟨[127,733,16381,49141,131071,391711,524287,656407],[],340282717681057164115392767000631515483,129,656408⟩)
private def q111_691 : Point := (61,⟨[127,733,16381,49141,82051,131071,391711,524287],[],42535404510385205174277684310448877719,126,524288⟩)
private def q111_692 : Point := (62,⟨[127,733,16381,49141,82051,131071,391711],[],81130000382205176123530975039337,107,391712⟩)
private def q111_693 : Point := (63,⟨[127,733,16381,49141,82051,97927],[],154743190773049133784636479,88,97928⟩)
private def q111_694 : Point := (60,⟨[127,281,733,16381,97927,131071,149503,524287,6290047],[],696898451348908490288387850416760096927673,140,6290048⟩)
private def q111_695 : Point := (62,⟨[127,281,733,16381,49141,97927,131071,149503],[],10384617617335945206553880567524237,114,149504⟩)
private def q111_696 : Point := (64,⟨[127,733,12241,16381,49141,82051],[],19343096370284951511408857,85,82052⟩)
private def q111_697 : Point := (66,⟨[73,127,281,733,12241,16381,24571],[],2417965718034269270521021,82,24572⟩)
private def q111_698 : Point := (62,⟨[281,733,18541,24481,24571,131071,262111,524287],[],10633824955884819982526718069882033397,124,524288⟩)
private def q111_699 : Point := (58,⟨[281,733,18541,24481,786271,1048573,2096893,4194271],[],174224574236952957670829819282386082401369,138,4194272⟩)
private def q111_700 : Point := (60,⟨[281,733,18541,24481,131071,786271,1048447,1048573],[],2722260919729487546460269359850220277651,132,1048574⟩)
private def q111_701 : Point := (63,⟨[281,733,18541,24481,24571,131071,262111],[],20282450176877969475738895051531,105,262112⟩)
private def q111_702 : Point := (68,⟨[73,127,281,733,6143,8191,12241],[],302276467410357166647923,79,12242⟩)
private def q111_703 : Point := (71,⟨[73,127,281,733,6121],[1],9011843334600753,54,6122⟩)
private def q111_704 : Point := (73,⟨[73,127,281,733,1531],[1],2254065045788883,52,1532⟩)
private def q111_705 : Point := (73,⟨[73,127,383,733,1123],[1],2253530622832077,52,1124⟩)
private def q111_706 : Point := (69,⟨[73,367,1123,3061,6091,8191],[],1180838920275936346541,71,8192⟩)
private def q111_707 : Point := (65,⟨[367,1123,1523,8191,9343,97927,131071],[],158456910809667392277643787071,98,131072⟩)
private def q111_708 : Point := (61,⟨[367,1523,8191,9343,131071,524287,783421,1149943],[],680564968828669100814062997554632304911,130,1149944⟩)
private def q111_709 : Point := (64,⟨[367,1523,8191,9343,131071,143743,391711],[],81129995279720987175001701209923,107,391712⟩)
private def q111_710 : Point := (65,⟨[367,1523,8191,9343,12241,131071,143743],[],2535318824896580907886671103213,102,143744⟩)
private def q111_711 : Point := (67,⟨[1123,1523,6121,8191,9343,11743],[],2417895339144414399071167,82,11744⟩)
private def q111_712 : Point := (68,⟨[367,1123,1523,6121,8191,9343],[],75565663754236573657423,77,9344⟩)
private def q111_713 : Point := (70,⟨[73,367,1123,1523,6121],[],72081545006098183,57,6122⟩)
private def q111_714 : Point := (74,⟨[73,281,367,383,761],[],563912599771561,50,762⟩)
private def q111_715 : Point := (74,⟨[73,127,281,383,733],[1],563884332160119,50,734⟩)
private def q111_716 : Point := (77,⟨[47,73,127,137],[1,1],138076776297,38,138⟩)
private def q111_717 : Point := (77,⟨[23,73,127,281],[1,1],138591428049,38,282⟩)
private def q111_718 : Point := (77,⟨[23,47,73,127,191],[1,1],4427527578633,43,192⟩)
private def q111_719 : Point := (78,⟨[47,73,137],[1,1],1087218711,31,138⟩)
private def q111_720 : Point := (80,⟨[37,23,47],[1,1,1],277539183,29,48⟩)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20784000000 in
private theorem arithmeticFacts0 :
  (((((((((Pass false q3_0 ∧
  (Pass false q3_1 ∧
  Pass false q3_2)) ∧
  (Pass false q3_3 ∧
  (Pass false q3_4 ∧
  Slice false [q3_1,q3_0,q3_2,q3_3] q3_5))) ∧
  ((Pass false q3_6 ∧
  (Slice false [q3_5,q3_4,q3_6] q3_7 ∧
  Slice false [q3_7] q3_8)) ∧
  ((Pass false q21_0 ∧
  Pass false q21_1) ∧
  (Slice false [q21_1] q21_2 ∧
  Pass false q21_3)))) ∧
  (((Pass false q21_4 ∧
  (Pass false q21_5 ∧
  Slice false [q21_4] q21_6)) ∧
  ((Pass false q21_7 ∧
  Slice false [q21_7] q21_8) ∧
  (Slice false [q21_8] q21_9 ∧
  Slice false [q21_9] q21_10))) ∧
  ((Slice false [q21_3,q21_2] q21_11 ∧
  (Slice false [q21_6,q21_5] q21_12 ∧
  Slice false [q21_10,q21_12,q21_11] q21_13)) ∧
  ((Pass false q21_14 ∧
  Slice false [q21_14] q21_15) ∧
  (Pass false q21_16 ∧
  Pass false q21_17))))) ∧
  ((((Pass false q21_18 ∧
  (Pass false q21_19 ∧
  Slice false [q21_17,q21_18,q21_19] q21_20)) ∧
  (Pass false q21_21 ∧
  (Slice false [q21_21] q21_22 ∧
  Pass false q21_23))) ∧
  ((Pass false q21_24 ∧
  (Slice false [q21_24] q21_25 ∧
  Slice false [q21_25] q21_26)) ∧
  ((Slice false [q21_23,q21_26] q21_27 ∧
  Slice false [q21_22] q21_28) ∧
  (Slice false [q21_28,q21_27] q21_29 ∧
  Slice false [q21_29] q21_30)))) ∧
  (((Pass false q21_31 ∧
  (Slice false [q21_15,q21_16] q21_32 ∧
  Slice false [q21_20,q21_30] q21_33)) ∧
  ((Pass false q21_34 ∧
  Pass false q21_35) ∧
  (Pass false q21_36 ∧
  Slice false [q21_36] q21_37))) ∧
  ((Pass false q21_38 ∧
  (Slice false [q21_33,q21_32,q21_31,q21_34] q21_39 ∧
  Slice false [q21_35,q21_37] q21_40)) ∧
  ((Pass false q21_41 ∧
  Pass false q21_42) ∧
  (Pass false q21_43 ∧
  Slice false [q21_42,q21_43] q21_44)))))) ∧
  (((((Pass false q21_45 ∧
  (Slice false [q21_45] q21_46 ∧
  Pass false q21_47)) ∧
  (Pass false q21_48 ∧
  (Pass false q21_49 ∧
  Pass false q21_50))) ∧
  ((Slice false [q21_49] q21_51 ∧
  (Slice false [q21_50] q21_52 ∧
  Slice false [q21_52,q21_51] q21_53)) ∧
  ((Slice false [q21_53] q21_54 ∧
  Slice false [q21_48,q21_47] q21_55) ∧
  (Slice false [q21_54,q21_55] q21_56 ∧
  Pass false q21_57)))) ∧
  (((Slice false [q21_57] q21_58 ∧
  (Pass false q21_59 ∧
  Pass false q21_60)) ∧
  ((Slice false [q21_59,q21_58] q21_61 ∧
  Pass false q21_62) ∧
  (Pass false q21_63 ∧
  Slice false [q21_63] q21_64))) ∧
  ((Slice false [q21_64] q21_65 ∧
  (Slice false [q21_62,q21_61,q21_60] q21_66 ∧
  Pass false q21_67)) ∧
  ((Slice false [q21_66,q21_65] q21_68 ∧
  Pass false q21_69) ∧
  (Slice false [q21_67] q21_70 ∧
  Pass false q21_71))))) ∧
  ((((Pass false q21_72 ∧
  (Slice false [q21_72,q21_71] q21_73 ∧
  Pass false q21_74)) ∧
  (Slice false [q21_70,q21_69,q21_68] q21_75 ∧
  (Pass false q21_76 ∧
  Slice false [q21_76] q21_77))) ∧
  ((Slice false [q21_77] q21_78 ∧
  (Slice false [q21_73,q21_75,q21_74] q21_79 ∧
  Slice false [q21_78,q21_79] q21_80)) ∧
  ((Pass false q21_81 ∧
  Pass false q21_82) ∧
  (Slice false [q21_82] q21_83 ∧
  Slice false [q21_83] q21_84)))) ∧
  (((Slice false [q21_81] q21_85 ∧
  (Pass false q21_86 ∧
  Pass false q21_87)) ∧
  ((Slice false [q21_87] q21_88 ∧
  Pass false q21_89) ∧
  (Pass false q21_90 ∧
  Pass false q21_91))) ∧
  ((Slice false [q21_89,q21_88] q21_92 ∧
  (Slice false [q21_90,q21_92,q21_91] q21_93 ∧
  Slice false [q21_86] q21_94)) ∧
  ((Pass false q21_95 ∧
  Pass false q21_96) ∧
  (Pass false q21_97 ∧
  Pass false q21_98))))))) ∧
  ((((((Slice false [q21_95,q21_94,q21_93,q21_97,q21_96] q21_99 ∧
  (Pass false q21_100 ∧
  Pass false q21_101)) ∧
  (Slice false [q21_98] q21_102 ∧
  (Slice false [q21_102,q21_101,q21_100,q21_99] q21_103 ∧
  Pass false q21_104))) ∧
  ((Slice false [q21_104] q21_105 ∧
  (Pass false q21_106 ∧
  Pass false q21_107)) ∧
  ((Slice false [q21_106,q21_107] q21_108 ∧
  Slice false [q21_108] q21_109) ∧
  (Slice false [q21_103] q21_110 ∧
  Pass false q21_111)))) ∧
  (((Slice false [q21_111] q21_112 ∧
  (Slice false [q21_84,q21_85] q21_113 ∧
  Slice false [q21_105,q21_110,q21_109,q21_113,q21_112] q21_114)) ∧
  ((Slice false [q21_80] q21_115 ∧
  Pass false q21_116) ∧
  (Slice false [q21_114,q21_115] q21_117 ∧
  Pass false q21_118))) ∧
  ((Slice false [q21_116,q21_117] q21_119 ∧
  (Slice false [q21_44,q21_41,q21_46] q21_120 ∧
  Slice false [q21_0,q21_13,q21_40,q21_39,q21_38] q21_121)) ∧
  ((Slice false [q21_56,q21_120,q21_119,q21_118] q21_122 ∧
  Pass false q21_123) ∧
  (Pass false q21_124 ∧
  Slice false [q21_124] q21_125))))) ∧
  ((((Slice false [q21_125] q21_126 ∧
  (Pass false q21_127 ∧
  Slice false [q21_127,q21_126] q21_128)) ∧
  (Pass false q21_129 ∧
  (Slice false [q21_128] q21_130 ∧
  Pass false q21_131))) ∧
  ((Slice false [q21_129,q21_130,q21_131] q21_132 ∧
  (Slice false [q21_123] q21_133 ∧
  Slice false [q21_132,q21_133] q21_134)) ∧
  ((Slice false [q21_122,q21_121,q21_134] q21_135 ∧
  Pass true q111_0) ∧
  (Pass true q111_1 ∧
  Pass true q111_2)))) ∧
  (((Slice true [q111_1,q111_0] q111_3 ∧
  (Slice true [q111_3,q111_2] q111_4 ∧
  Pass true q111_5)) ∧
  ((Slice true [q111_5] q111_6 ∧
  Pass true q111_7) ∧
  (Slice true [q111_7,q111_6] q111_8 ∧
  Slice true [q111_4,q111_8] q111_9))) ∧
  ((Slice true [q111_9] q111_10 ∧
  (Pass true q111_11 ∧
  Pass true q111_12)) ∧
  ((Slice true [q111_12] q111_13 ∧
  Pass true q111_14) ∧
  (Slice true [q111_14] q111_15 ∧
  Slice true [q111_13,q111_15] q111_16)))))) ∧
  (((((Slice true [q111_16] q111_17 ∧
  (Pass true q111_18 ∧
  Pass true q111_19)) ∧
  (Pass true q111_20 ∧
  (Pass true q111_21 ∧
  Pass true q111_22))) ∧
  ((Pass true q111_23 ∧
  (Pass true q111_24 ∧
  Slice true [q111_24] q111_25)) ∧
  ((Pass true q111_26 ∧
  Pass true q111_27) ∧
  (Pass true q111_28 ∧
  Slice true [q111_27] q111_29)))) ∧
  (((Pass true q111_30 ∧
  (Pass true q111_31 ∧
  Slice true [q111_29,q111_28] q111_32)) ∧
  ((Slice true [q111_25,q111_26] q111_33 ∧
  Pass true q111_34) ∧
  (Pass true q111_35 ∧
  Slice true [q111_35] q111_36))) ∧
  ((Slice true [q111_36] q111_37 ∧
  (Pass true q111_38 ∧
  Pass true q111_39)) ∧
  ((Slice true [q111_23,q111_22] q111_40 ∧
  Slice true [q111_33,q111_32,q111_31,q111_30] q111_41) ∧
  (Slice true [q111_34] q111_42 ∧
  Pass true q111_43))))) ∧
  ((((Slice true [q111_37,q111_43,q111_42,q111_41,q111_40,q111_39,q111_38] q111_44 ∧
  (Slice true [q111_19] q111_45 ∧
  Pass true q111_46)) ∧
  (Slice true [q111_20] q111_47 ∧
  (Slice true [q111_21] q111_48 ∧
  Pass true q111_49))) ∧
  ((Pass true q111_50 ∧
  (Pass true q111_51 ∧
  Pass true q111_52)) ∧
  ((Slice true [q111_49,q111_48,q111_47,q111_46,q111_45,q111_44] q111_53 ∧
  Slice true [q111_51] q111_54) ∧
  (Slice true [q111_50] q111_55 ∧
  Slice true [q111_18] q111_56)))) ∧
  (((Pass true q111_57 ∧
  (Pass true q111_58 ∧
  Pass true q111_59)) ∧
  ((Pass true q111_60 ∧
  Slice true [q111_58] q111_61) ∧
  (Slice true [q111_59,q111_61,q111_60] q111_62 ∧
  Pass true q111_63))) ∧
  ((Pass true q111_64 ∧
  (Pass true q111_65 ∧
  Pass true q111_66)) ∧
  ((Pass true q111_67 ∧
  Slice true [q111_67,q111_66] q111_68) ∧
  (Pass true q111_69 ∧
  Pass true q111_70)))))))) ∧
  (((((((Slice true [q111_69,q111_68] q111_71 ∧
  (Pass true q111_72 ∧
  Pass true q111_73)) ∧
  (Pass true q111_74 ∧
  (Slice true [q111_74] q111_75 ∧
  Slice true [q111_75] q111_76))) ∧
  ((Pass true q111_77 ∧
  (Pass true q111_78 ∧
  Pass true q111_79)) ∧
  ((Slice true [q111_77] q111_80 ∧
  Slice true [q111_76] q111_81) ∧
  (Slice true [q111_71,q111_70,q111_72] q111_82 ∧
  Slice true [q111_80,q111_79,q111_78,q111_81] q111_83)))) ∧
  (((Pass true q111_84 ∧
  (Slice true [q111_57,q111_56,q111_55,q111_54,q111_53,q111_52] q111_85 ∧
  Slice true [q111_73,q111_84,q111_83,q111_82] q111_86)) ∧
  ((Slice true [q111_65,q111_64,q111_63,q111_62] q111_87 ∧
  Pass true q111_88) ∧
  (Slice true [q111_88,q111_87,q111_86,q111_85] q111_89 ∧
  Pass true q111_90))) ∧
  ((Pass true q111_91 ∧
  (Slice true [q111_91] q111_92 ∧
  Slice true [q111_92] q111_93)) ∧
  ((Pass true q111_94 ∧
  Pass true q111_95) ∧
  (Slice true [q111_95,q111_94] q111_96 ∧
  Pass true q111_97))))) ∧
  ((((Slice true [q111_97,q111_96] q111_98 ∧
  (Pass true q111_99 ∧
  Pass true q111_100)) ∧
  (Slice true [q111_99,q111_98] q111_101 ∧
  (Slice true [q111_100] q111_102 ∧
  Slice true [q111_102,q111_101] q111_103))) ∧
  ((Pass true q111_104 ∧
  (Slice true [q111_93,q111_104,q111_103] q111_105 ∧
  Pass true q111_106)) ∧
  ((Slice true [q111_106] q111_107 ∧
  Pass true q111_108) ∧
  (Slice true [q111_108,q111_107] q111_109 ∧
  Pass true q111_110)))) ∧
  (((Pass true q111_111 ∧
  (Slice true [q111_111] q111_112 ∧
  Pass true q111_113)) ∧
  ((Pass true q111_114 ∧
  Pass true q111_115) ∧
  (Slice true [q111_115,q111_114,q111_113] q111_116 ∧
  Pass true q111_117))) ∧
  ((Pass true q111_118 ∧
  (Pass true q111_119 ∧
  Pass true q111_120)) ∧
  ((Slice true [q111_119,q111_118] q111_121 ∧
  Pass true q111_122) ∧
  (Slice true [q111_122,q111_121,q111_120] q111_123 ∧
  Slice true [q111_117,q111_116] q111_124)))))) ∧
  (((((Pass true q111_125 ∧
  (Slice true [q111_125] q111_126 ∧
  Slice true [q111_112] q111_127)) ∧
  (Slice true [q111_124,q111_123,q111_126] q111_128 ∧
  (Pass true q111_129 ∧
  Pass true q111_130))) ∧
  ((Pass true q111_131 ∧
  (Slice true [q111_131,q111_130] q111_132 ∧
  Pass true q111_133)) ∧
  ((Slice true [q111_129] q111_134 ∧
  Slice true [q111_132] q111_135) ∧
  (Pass true q111_136 ∧
  Pass true q111_137)))) ∧
  (((Pass true q111_138 ∧
  (Pass true q111_139 ∧
  Slice true [q111_137] q111_140)) ∧
  ((Pass true q111_141 ∧
  Slice true [q111_141] q111_142) ∧
  (Slice true [q111_142] q111_143 ∧
  Slice true [q111_139,q111_138,q111_140] q111_144))) ∧
  ((Slice true [q111_143] q111_145 ∧
  (Slice true [q111_136] q111_146 ∧
  Pass true q111_147)) ∧
  ((Slice true [q111_145,q111_144,q111_147,q111_146] q111_148 ∧
  Pass true q111_149) ∧
  (Slice true [q111_110,q111_109,q111_128,q111_127] q111_150 ∧
  Slice true [q111_135,q111_134,q111_133] q111_151))))) ∧
  ((((Slice true [q111_17,q111_90,q111_89] q111_152 ∧
  (Slice true [q111_148,q111_149] q111_153 ∧
  Pass true q111_154)) ∧
  (Pass true q111_155 ∧
  (Pass true q111_156 ∧
  Pass true q111_157))) ∧
  ((Slice true [q111_157] q111_158 ∧
  (Slice true [q111_158] q111_159 ∧
  Pass true q111_160)) ∧
  ((Slice true [q111_159,q111_160] q111_161 ∧
  Pass true q111_162) ∧
  (Pass true q111_163 ∧
  Pass true q111_164)))) ∧
  (((Pass true q111_165 ∧
  (Pass true q111_166 ∧
  Slice true [q111_166] q111_167)) ∧
  ((Pass true q111_168 ∧
  Pass true q111_169) ∧
  (Pass true q111_170 ∧
  Pass true q111_171))) ∧
  ((Slice true [q111_170,q111_169] q111_172 ∧
  (Pass true q111_173 ∧
  Slice true [q111_171,q111_172] q111_174)) ∧
  ((Slice true [q111_173,q111_174] q111_175 ∧
  Pass true q111_176) ∧
  (Slice true [q111_176,q111_175] q111_177 ∧
  Pass true q111_178))))))) ∧
  ((((((Pass true q111_179 ∧
  (Slice true [q111_179] q111_180 ∧
  Slice true [q111_180] q111_181)) ∧
  (Slice true [q111_164] q111_182 ∧
  (Slice true [q111_165,q111_168,q111_167] q111_183 ∧
  Slice true [q111_181,q111_178,q111_177,q111_183,q111_182] q111_184))) ∧
  ((Pass true q111_185 ∧
  (Slice true [q111_161,q111_163,q111_162] q111_186 ∧
  Slice true [q111_184,q111_185,q111_186] q111_187)) ∧
  ((Slice true [q111_155,q111_156] q111_188 ∧
  Slice true [q111_105,q111_154,q111_153,q111_152,q111_151,q111_150] q111_189) ∧
  (Pass true q111_190 ∧
  Slice true [q111_190] q111_191)))) ∧
  (((Pass true q111_192 ∧
  (Pass true q111_193 ∧
  Pass true q111_194)) ∧
  ((Slice true [q111_194] q111_195 ∧
  Pass true q111_196) ∧
  (Pass true q111_197 ∧
  Slice true [q111_192,q111_193] q111_198))) ∧
  ((Slice true [q111_195] q111_199 ∧
  (Slice true [q111_196,q111_197] q111_200 ∧
  Pass true q111_201)) ∧
  ((Pass true q111_202 ∧
  Slice true [q111_201,q111_202] q111_203) ∧
  (Pass true q111_204 ∧
  Slice true [q111_200,q111_199,q111_198] q111_205))))) ∧
  ((((Slice true [q111_203,q111_204,q111_205] q111_206 ∧
  (Pass true q111_207 ∧
  Slice true [q111_207] q111_208)) ∧
  (Slice true [q111_191] q111_209 ∧
  (Slice true [q111_208] q111_210 ∧
  Pass true q111_211))) ∧
  ((Pass true q111_212 ∧
  (Slice true [q111_211,q111_212] q111_213 ∧
  Pass true q111_214)) ∧
  ((Slice true [q111_214] q111_215 ∧
  Pass true q111_216) ∧
  (Slice true [q111_216] q111_217 ∧
  Pass true q111_218)))) ∧
  (((Pass true q111_219 ∧
  (Slice true [q111_218] q111_220 ∧
  Slice true [q111_217] q111_221)) ∧
  ((Pass true q111_222 ∧
  Slice true [q111_222] q111_223) ∧
  (Pass true q111_224 ∧
  Slice true [q111_224] q111_225))) ∧
  ((Pass true q111_226 ∧
  (Slice true [q111_225] q111_227 ∧
  Pass true q111_228)) ∧
  ((Slice true [q111_226,q111_228,q111_227] q111_229 ∧
  Slice true [q111_221,q111_220,q111_219] q111_230) ∧
  (Pass true q111_231 ∧
  Slice true [q111_223,q111_231,q111_230,q111_229] q111_232)))))) ∧
  (((((Pass true q111_233 ∧
  (Slice true [q111_232] q111_234 ∧
  Slice true [q111_233] q111_235)) ∧
  (Pass true q111_236 ∧
  (Pass true q111_237 ∧
  Pass true q111_238))) ∧
  ((Pass true q111_239 ∧
  (Pass true q111_240 ∧
  Pass true q111_241)) ∧
  ((Pass true q111_242 ∧
  Slice true [q111_241] q111_243) ∧
  (Pass true q111_244 ∧
  Slice true [q111_244,q111_243,q111_242] q111_245)))) ∧
  (((Pass true q111_246 ∧
  (Pass true q111_247 ∧
  Pass true q111_248)) ∧
  ((Slice true [q111_247,q111_246,q111_248] q111_249 ∧
  Slice true [q111_249] q111_250) ∧
  (Slice true [q111_250] q111_251 ∧
  Pass true q111_252))) ∧
  ((Pass true q111_253 ∧
  (Slice true [q111_251] q111_254 ∧
  Pass true q111_255)) ∧
  ((Slice true [q111_252,q111_253] q111_256 ∧
  Pass true q111_257) ∧
  (Slice true [q111_256,q111_255,q111_254] q111_258 ∧
  Slice true [q111_245] q111_259))))) ∧
  ((((Slice true [q111_239,q111_240] q111_260 ∧
  (Slice true [q111_238] q111_261 ∧
  Pass true q111_262)) ∧
  ((Slice true [q111_261,q111_260,q111_259,q111_258,q111_257] q111_263 ∧
  Pass true q111_264) ∧
  (Pass true q111_265 ∧
  Slice true [q111_265,q111_264,q111_263,q111_262] q111_266))) ∧
  ((Slice true [q111_237,q111_236,q111_235,q111_234] q111_267 ∧
  (Slice true [q111_215] q111_268 ∧
  Pass true q111_269)) ∧
  ((Pass true q111_270 ∧
  Pass true q111_271) ∧
  (Slice true [q111_270] q111_272 ∧
  Slice true [q111_271,q111_272] q111_273)))) ∧
  (((Pass true q111_274 ∧
  (Slice true [q111_274,q111_273] q111_275 ∧
  Slice true [q111_275] q111_276)) ∧
  ((Slice true [q111_276] q111_277 ∧
  Pass true q111_278) ∧
  (Pass true q111_279 ∧
  Slice true [q111_278] q111_280))) ∧
  ((Slice true [q111_279,q111_280] q111_281 ∧
  (Pass true q111_282 ∧
  Pass true q111_283)) ∧
  ((Pass true q111_284 ∧
  Slice true [q111_283] q111_285) ∧
  (Pass true q111_286 ∧
  Pass true q111_287))))))))) ∧
  ((((((((Pass true q111_288 ∧
  (Pass true q111_289 ∧
  Slice true [q111_289,q111_288,q111_287] q111_290)) ∧
  (Slice true [q111_286,q111_285,q111_284] q111_291 ∧
  (Pass true q111_292 ∧
  Slice true [q111_292] q111_293))) ∧
  ((Slice true [q111_282,q111_291,q111_290] q111_294 ∧
  (Slice true [q111_293] q111_295 ∧
  Pass true q111_296)) ∧
  ((Pass true q111_297 ∧
  Pass true q111_298) ∧
  (Slice true [q111_298] q111_299 ∧
  Slice true [q111_299] q111_300)))) ∧
  (((Slice true [q111_300] q111_301 ∧
  (Pass true q111_302 ∧
  Pass true q111_303)) ∧
  ((Slice true [q111_303] q111_304 ∧
  Pass true q111_305) ∧
  (Pass true q111_306 ∧
  Pass true q111_307))) ∧
  ((Pass true q111_308 ∧
  (Slice true [q111_305,q111_307,q111_306] q111_309 ∧
  Pass true q111_310)) ∧
  ((Pass true q111_311 ∧
  Slice true [q111_304] q111_312) ∧
  (Slice true [q111_310,q111_309,q111_308] q111_313 ∧
  Slice true [q111_311] q111_314))))) ∧
  ((((Pass true q111_315 ∧
  (Slice true [q111_315] q111_316 ∧
  Pass true q111_317)) ∧
  (Pass true q111_318 ∧
  (Slice true [q111_314,q111_313,q111_312] q111_319 ∧
  Pass true q111_320))) ∧
  ((Pass true q111_321 ∧
  (Pass true q111_322 ∧
  Pass true q111_323)) ∧
  ((Pass true q111_324 ∧
  Pass true q111_325) ∧
  (Pass true q111_326 ∧
  Pass true q111_327)))) ∧
  (((Pass true q111_328 ∧
  (Slice true [q111_328,q111_327] q111_329 ∧
  Slice true [q111_326,q111_325,q111_324,q111_323,q111_322,q111_321,q111_320] q111_330)) ∧
  ((Pass true q111_331 ∧
  Pass true q111_332) ∧
  (Pass true q111_333 ∧
  Pass true q111_334))) ∧
  ((Pass true q111_335 ∧
  (Pass true q111_336 ∧
  Slice true [q111_336,q111_335,q111_334] q111_337)) ∧
  ((Slice true [q111_333,q111_332,q111_337] q111_338 ∧
  Pass true q111_339) ∧
  (Pass true q111_340 ∧
  Pass true q111_341)))))) ∧
  (((((Pass true q111_342 ∧
  (Pass true q111_343 ∧
  Slice true [q111_343,q111_342,q111_341,q111_340,q111_339,q111_338] q111_344)) ∧
  (Slice true [q111_329,q111_331,q111_330] q111_345 ∧
  (Pass true q111_346 ∧
  Pass true q111_347))) ∧
  ((Pass true q111_348 ∧
  (Pass true q111_349 ∧
  Slice true [q111_347,q111_349,q111_348] q111_350)) ∧
  ((Slice true [q111_350] q111_351 ∧
  Slice true [q111_351] q111_352) ∧
  (Slice true [q111_352] q111_353 ∧
  Slice true [q111_346] q111_354)))) ∧
  (((Slice true [q111_345,q111_344] q111_355 ∧
  (Pass true q111_356 ∧
  Pass true q111_357)) ∧
  ((Pass true q111_358 ∧
  Slice true [q111_358] q111_359) ∧
  (Slice true [q111_357] q111_360 ∧
  Slice true [q111_356] q111_361))) ∧
  ((Pass true q111_362 ∧
  (Pass true q111_363 ∧
  Slice true [q111_363,q111_362] q111_364)) ∧
  ((Pass true q111_365 ∧
  Pass true q111_366) ∧
  (Slice true [q111_361,q111_360,q111_359] q111_367 ∧
  Slice true [q111_364] q111_368))))) ∧
  ((((Slice true [q111_368,q111_367,q111_366,q111_365] q111_369 ∧
  (Slice true [q111_302,q111_301] q111_370 ∧
  Slice true [q111_319,q111_318,q111_317,q111_316] q111_371)) ∧
  (Slice true [q111_355,q111_354,q111_353] q111_372 ∧
  (Pass true q111_373 ∧
  Pass true q111_374))) ∧
  ((Slice true [q111_297] q111_375 ∧
  (Pass true q111_376 ∧
  Pass true q111_377)) ∧
  ((Pass true q111_378 ∧
  Pass true q111_379) ∧
  (Pass true q111_380 ∧
  Pass true q111_381)))) ∧
  (((Pass true q111_382 ∧
  (Slice true [q111_380,q111_381] q111_383 ∧
  Slice true [q111_379] q111_384)) ∧
  ((Pass true q111_385 ∧
  Slice true [q111_385] q111_386) ∧
  (Slice true [q111_386] q111_387 ∧
  Pass true q111_388))) ∧
  ((Pass true q111_389 ∧
  (Slice true [q111_388] q111_390 ∧
  Slice true [q111_389] q111_391)) ∧
  ((Pass true q111_392 ∧
  Pass true q111_393) ∧
  (Slice true [q111_393] q111_394 ∧
  Slice true [q111_394] q111_395))))))) ∧
  ((((((Slice true [q111_395] q111_396 ∧
  (Slice true [q111_392,q111_391,q111_390] q111_397 ∧
  Slice true [q111_397,q111_396] q111_398)) ∧
  (Pass true q111_399 ∧
  (Pass true q111_400 ∧
  Pass true q111_401))) ∧
  ((Slice true [q111_401,q111_400,q111_399,q111_398] q111_402 ∧
  (Pass true q111_403 ∧
  Pass true q111_404)) ∧
  ((Pass true q111_405 ∧
  Pass true q111_406) ∧
  (Pass true q111_407 ∧
  Slice true [q111_384,q111_383,q111_382] q111_408)))) ∧
  (((Slice true [q111_387] q111_409 ∧
  (Slice true [q111_407,q111_406,q111_405] q111_410 ∧
  Slice true [q111_378] q111_411)) ∧
  ((Pass true q111_412 ∧
  Slice true [q111_404,q111_403,q111_402,q111_411,q111_410,q111_409,q111_408] q111_413) ∧
  (Slice true [q111_412] q111_414 ∧
  Pass true q111_415))) ∧
  ((Pass true q111_416 ∧
  (Slice true [q111_415] q111_417 ∧
  Slice true [q111_416] q111_418)) ∧
  ((Pass true q111_419 ∧
  Slice true [q111_418,q111_417] q111_420) ∧
  (Pass true q111_421 ∧
  Pass true q111_422))))) ∧
  ((((Pass true q111_423 ∧
  (Slice true [q111_423] q111_424 ∧
  Slice true [q111_424] q111_425)) ∧
  (Slice true [q111_422,q111_425] q111_426 ∧
  (Pass true q111_427 ∧
  Pass true q111_428))) ∧
  ((Pass true q111_429 ∧
  (Slice true [q111_429,q111_428] q111_430 ∧
  Slice true [q111_427,q111_426] q111_431)) ∧
  ((Slice true [q111_431,q111_430] q111_432 ∧
  Slice true [q111_421,q111_420,q111_419] q111_433) ∧
  (Pass true q111_434 ∧
  Pass true q111_435)))) ∧
  (((Pass true q111_436 ∧
  (Pass true q111_437 ∧
  Slice true [q111_437] q111_438)) ∧
  ((Slice true [q111_296,q111_295,q111_294] q111_439 ∧
  Slice true [q111_414,q111_413] q111_440) ∧
  (Slice true [q111_377,q111_376,q111_375,q111_374,q111_373,q111_372,q111_371,q111_370,q111_369] q111_441 ∧
  Slice true [q111_435,q111_434,q111_433,q111_432] q111_442))) ∧
  ((Pass true q111_443 ∧
  (Pass true q111_444 ∧
  Slice true [q111_444,q111_443] q111_445)) ∧
  ((Pass true q111_446 ∧
  Slice true [q111_446] q111_447) ∧
  (Pass true q111_448 ∧
  Slice true [q111_445,q111_447] q111_449)))))) ∧
  (((((Slice true [q111_448] q111_450 ∧
  (Slice true [q111_450,q111_449] q111_451 ∧
  Pass true q111_452)) ∧
  (Pass true q111_453 ∧
  (Slice true [q111_452] q111_454 ∧
  Slice true [q111_454,q111_453] q111_455))) ∧
  ((Pass true q111_456 ∧
  (Pass true q111_457 ∧
  Slice true [q111_456,q111_455] q111_458)) ∧
  ((Pass true q111_459 ∧
  Pass true q111_460) ∧
  (Slice true [q111_459] q111_461 ∧
  Slice true [q111_461,q111_460] q111_462)))) ∧
  (((Pass true q111_463 ∧
  (Pass true q111_464 ∧
  Slice true [q111_464] q111_465)) ∧
  ((Pass true q111_466 ∧
  Pass true q111_467) ∧
  (Pass true q111_468 ∧
  Pass true q111_469))) ∧
  ((Pass true q111_470 ∧
  (Pass true q111_471 ∧
  Slice true [q111_471] q111_472)) ∧
  ((Slice true [q111_469] q111_473 ∧
  Pass true q111_474) ∧
  (Slice true [q111_470] q111_475 ∧
  Slice true [q111_465,q111_467,q111_466] q111_476))))) ∧
  ((((Slice true [q111_468] q111_477 ∧
  (Slice true [q111_463,q111_462] q111_478 ∧
  Slice true [q111_477,q111_476,q111_475,q111_474,q111_473,q111_472] q111_479)) ∧
  (Slice true [q111_479,q111_478] q111_480 ∧
  (Pass true q111_481 ∧
  Pass true q111_482))) ∧
  ((Slice true [q111_482] q111_483 ∧
  (Pass true q111_484 ∧
  Pass true q111_485)) ∧
  ((Pass true q111_486 ∧
  Slice true [q111_486] q111_487) ∧
  (Slice true [q111_485] q111_488 ∧
  Pass true q111_489)))) ∧
  (((Pass true q111_490 ∧
  (Pass true q111_491 ∧
  Slice true [q111_481] q111_492)) ∧
  ((Pass true q111_493 ∧
  Slice true [q111_484,q111_483,q111_493,q111_492,q111_491,q111_490,q111_489,q111_488,q111_487] q111_494) ∧
  (Pass true q111_495 ∧
  Pass true q111_496))) ∧
  ((Slice true [q111_496] q111_497 ∧
  (Pass true q111_498 ∧
  Slice true [q111_497] q111_499)) ∧
  ((Slice true [q111_498] q111_500 ∧
  Slice true [q111_500,q111_499] q111_501) ∧
  (Slice true [q111_495,q111_501] q111_502 ∧
  Pass true q111_503)))))))) ∧
  (((((((Slice true [q111_502] q111_504 ∧
  (Slice true [q111_503] q111_505 ∧
  Slice true [q111_436,q111_442,q111_441,q111_440,q111_439,q111_438] q111_506)) ∧
  (Slice true [q111_451] q111_507 ∧
  (Slice true [q111_505,q111_504] q111_508 ∧
  Slice true [q111_458,q111_457,q111_480] q111_509))) ∧
  ((Pass true q111_510 ∧
  (Pass true q111_511 ∧
  Slice true [q111_511] q111_512)) ∧
  ((Slice true [q111_510] q111_513 ∧
  Pass true q111_514) ∧
  (Pass true q111_515 ∧
  Slice true [q111_515] q111_516)))) ∧
  (((Pass true q111_517 ∧
  (Slice true [q111_517] q111_518 ∧
  Pass true q111_519)) ∧
  ((Pass true q111_520 ∧
  Slice true [q111_519,q111_520] q111_521) ∧
  (Slice true [q111_516] q111_522 ∧
  Pass true q111_523))) ∧
  ((Slice true [q111_523] q111_524 ∧
  (Slice true [q111_524] q111_525 ∧
  Pass true q111_526)) ∧
  ((Pass true q111_527 ∧
  Pass true q111_528) ∧
  (Slice true [q111_526] q111_529 ∧
  Slice true [q111_528,q111_527] q111_530))))) ∧
  ((((Slice true [q111_530,q111_529] q111_531 ∧
  (Slice true [q111_531] q111_532 ∧
  Slice true [q111_514,q111_513,q111_512] q111_533)) ∧
  (Slice true [q111_518,q111_522,q111_521] q111_534 ∧
  (Pass true q111_535 ∧
  Slice true [q111_525,q111_532,q111_534,q111_533] q111_536))) ∧
  ((Pass true q111_537 ∧
  (Pass true q111_538 ∧
  Pass true q111_539)) ∧
  ((Slice true [q111_535,q111_536] q111_540 ∧
  Slice true [q111_281,q111_494,q111_509,q111_508,q111_507,q111_506] q111_541) ∧
  (Slice true [q111_277,q111_537,q111_539,q111_538,q111_541,q111_540] q111_542 ∧
  Slice true [q111_542] q111_543)))) ∧
  (((Slice true [q111_269,q111_268,q111_267,q111_266] q111_544 ∧
  (Pass true q111_545 ∧
  Slice true [q111_545] q111_546)) ∧
  ((Pass true q111_547 ∧
  Slice true [q111_547] q111_548) ∧
  (Slice true [q111_548] q111_549 ∧
  Slice true [q111_546] q111_550))) ∧
  ((Pass true q111_551 ∧
  (Slice true [q111_551] q111_552 ∧
  Pass true q111_553)) ∧
  ((Slice true [q111_552] q111_554 ∧
  Slice true [q111_554,q111_553] q111_555) ∧
  (Pass true q111_556 ∧
  Pass true q111_557)))))) ∧
  (((((Pass true q111_558 ∧
  (Slice true [q111_556,q111_558,q111_557] q111_559 ∧
  Pass true q111_560)) ∧
  (Slice true [q111_559,q111_560] q111_561 ∧
  (Pass true q111_562 ∧
  Pass true q111_563))) ∧
  ((Pass true q111_564 ∧
  (Slice true [q111_564,q111_563,q111_562] q111_565 ∧
  Pass true q111_566)) ∧
  ((Slice true [q111_566] q111_567 ∧
  Pass true q111_568) ∧
  (Pass true q111_569 ∧
  Pass true q111_570)))) ∧
  (((Slice true [q111_570] q111_571 ∧
  (Slice true [q111_568] q111_572 ∧
  Slice true [q111_569,q111_571,q111_572] q111_573)) ∧
  ((Slice true [q111_565] q111_574 ∧
  Slice true [q111_573] q111_575) ∧
  (Pass true q111_576 ∧
  Pass true q111_577))) ∧
  ((Pass true q111_578 ∧
  (Slice true [q111_577,q111_578] q111_579 ∧
  Slice true [q111_567,q111_576,q111_575,q111_574] q111_580)) ∧
  ((Slice true [q111_580,q111_579] q111_581 ∧
  Slice true [q111_581] q111_582) ∧
  (Slice true [q111_561,q111_582] q111_583 ∧
  Slice true [q111_550,q111_549] q111_584))))) ∧
  ((((Slice true [q111_555,q111_584,q111_583] q111_585 ∧
  (Pass true q111_586 ∧
  Pass true q111_587)) ∧
  (Slice true [q111_587] q111_588 ∧
  (Pass true q111_589 ∧
  Slice true [q111_589] q111_590))) ∧
  ((Pass true q111_591 ∧
  (Slice true [q111_590,q111_591] q111_592 ∧
  Slice true [q111_588] q111_593)) ∧
  ((Slice true [q111_592,q111_586,q111_593] q111_594 ∧
  Slice true [q111_585] q111_595) ∧
  (Pass true q111_596 ∧
  Pass true q111_597)))) ∧
  (((Slice true [q111_597,q111_596] q111_598 ∧
  (Pass true q111_599 ∧
  Slice true [q111_599] q111_600)) ∧
  ((Slice true [q111_600] q111_601 ∧
  Slice true [q111_601] q111_602) ∧
  (Slice true [q111_598] q111_603 ∧
  Pass true q111_604))) ∧
  ((Slice true [q111_604] q111_605 ∧
  (Pass true q111_606 ∧
  Slice true [q111_606] q111_607)) ∧
  ((Pass true q111_608 ∧
  Slice true [q111_608] q111_609) ∧
  (Pass true q111_610 ∧
  Slice true [q111_610] q111_611))))))) ∧
  ((((((Pass true q111_612 ∧
  (Slice true [q111_612] q111_613 ∧
  Slice true [q111_609] q111_614)) ∧
  (Slice true [q111_611,q111_613,q111_614] q111_615 ∧
  (Pass true q111_616 ∧
  Slice true [q111_616] q111_617))) ∧
  ((Slice true [q111_605,q111_607,q111_615] q111_618 ∧
  (Pass true q111_619 ∧
  Slice true [q111_619] q111_620)) ∧
  ((Slice true [q111_620] q111_621 ∧
  Pass true q111_622) ∧
  (Slice true [q111_622,q111_621] q111_623 ∧
  Slice true [q111_623] q111_624)))) ∧
  (((Slice true [q111_617,q111_618,q111_624] q111_625 ∧
  (Pass true q111_626 ∧
  Pass true q111_627)) ∧
  ((Pass true q111_628 ∧
  Slice true [q111_628] q111_629) ∧
  (Slice true [q111_629] q111_630 ∧
  Pass true q111_631))) ∧
  ((Pass true q111_632 ∧
  (Slice true [q111_632] q111_633 ∧
  Slice true [q111_633] q111_634)) ∧
  ((Slice true [q111_631] q111_635 ∧
  Pass true q111_636) ∧
  (Pass true q111_637 ∧
  Pass true q111_638))))) ∧
  ((((Slice true [q111_638] q111_639 ∧
  (Slice true [q111_637,q111_636,q111_639] q111_640 ∧
  Pass true q111_641)) ∧
  (Slice true [q111_640,q111_641] q111_642 ∧
  (Slice true [q111_642] q111_643 ∧
  Slice true [q111_643] q111_644))) ∧
  ((Slice true [q111_630] q111_645 ∧
  (Pass true q111_646 ∧
  Slice true [q111_635,q111_634,q111_645,q111_644] q111_647)) ∧
  ((Slice true [q111_626,q111_627,q111_646,q111_647] q111_648 ∧
  Pass true q111_649) ∧
  (Slice true [q111_649] q111_650 ∧
  Pass true q111_651)))) ∧
  (((Pass true q111_652 ∧
  (Pass true q111_653 ∧
  Slice true [q111_650,q111_652,q111_651] q111_654)) ∧
  ((Pass true q111_655 ∧
  Pass true q111_656) ∧
  (Pass true q111_657 ∧
  Pass true q111_658))) ∧
  ((Pass true q111_659 ∧
  (Slice true [q111_659] q111_660 ∧
  Slice true [q111_654,q111_653,q111_656,q111_655] q111_661)) ∧
  ((Slice true [q111_657,q111_658,q111_660] q111_662 ∧
  Slice true [q111_662,q111_661] q111_663) ∧
  (Slice true [q111_663] q111_664 ∧
  Slice true [q111_602,q111_603,q111_625] q111_665)))))) ∧
  (((((Slice true [q111_206,q111_210,q111_209,q111_213] q111_666 ∧
  (Slice true [q111_594,q111_544,q111_543,q111_595] q111_667 ∧
  Pass true q111_668)) ∧
  (Slice true [q111_668] q111_669 ∧
  (Pass true q111_670 ∧
  Slice true [q111_669,q111_670] q111_671))) ∧
  ((Pass true q111_672 ∧
  (Pass true q111_673 ∧
  Slice true [q111_673] q111_674)) ∧
  ((Slice true [q111_674] q111_675 ∧
  Slice true [q111_675] q111_676) ∧
  (Slice true [q111_672] q111_677 ∧
  Pass true q111_678)))) ∧
  (((Slice true [q111_676,q111_677] q111_679 ∧
  (Pass true q111_680 ∧
  Pass true q111_681)) ∧
  ((Pass true q111_682 ∧
  Pass true q111_683) ∧
  (Slice true [q111_681] q111_684 ∧
  Slice true [q111_682,q111_683] q111_685))) ∧
  ((Slice true [q111_685,q111_684] q111_686 ∧
  (Pass true q111_687 ∧
  Pass true q111_688)) ∧
  ((Pass true q111_689 ∧
  Slice true [q111_689] q111_690) ∧
  (Slice true [q111_690] q111_691 ∧
  Slice true [q111_691] q111_692))))) ∧
  ((((Pass true q111_693 ∧
  (Pass true q111_694 ∧
  Slice true [q111_694] q111_695)) ∧
  ((Slice true [q111_692,q111_693] q111_696 ∧
  Slice true [q111_695,q111_688,q111_696] q111_697) ∧
  (Pass true q111_698 ∧
  Pass true q111_699))) ∧
  ((Slice true [q111_699] q111_700 ∧
  (Slice true [q111_698] q111_701 ∧
  Slice true [q111_697,q111_700,q111_701] q111_702)) ∧
  ((Slice true [q111_687,q111_702] q111_703 ∧
  Slice true [q111_686,q111_680,q111_679,q111_678,q111_703] q111_704) ∧
  (Slice true [q111_671] q111_705 ∧
  Pass true q111_706)))) ∧
  (((Pass true q111_707 ∧
  (Pass true q111_708 ∧
  Slice true [q111_708] q111_709)) ∧
  ((Slice true [q111_709] q111_710 ∧
  Pass true q111_711) ∧
  (Slice true [q111_710,q111_707,q111_711] q111_712 ∧
  Slice true [q111_712] q111_713))) ∧
  ((Pass true q111_714 ∧
  (Slice true [q111_705,q111_704] q111_715 ∧
  Slice true [q111_188,q111_187,q111_11,q111_10,q111_189] q111_716)) ∧
  ((Slice true [q111_706,q111_713,q111_715,q111_714] q111_717 ∧
  Slice true [q111_648,q111_664,q111_665,q111_667,q111_666] q111_718) ∧
  (Pass true q111_719 ∧
  Slice true [q111_718,q111_717,q111_716,q111_719] q111_720)))))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩,
   ⟨⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩,
   ⟨⟨by decide +kernel,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel,
   by decide +kernel⟩,
   ⟨by decide +kernel,
   by decide +kernel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem t3_5 : Pass false q3_5 :=
  linkSlices false q3_5 [⟨q3_1,arithmeticFacts0.1.1.1.1.1.1.1.1.2.1⟩,⟨q3_0,arithmeticFacts0.1.1.1.1.1.1.1.1.1⟩,⟨q3_2,arithmeticFacts0.1.1.1.1.1.1.1.1.2.2⟩,⟨q3_3,arithmeticFacts0.1.1.1.1.1.1.1.2.1⟩] arithmeticFacts0.1.1.1.1.1.1.1.2.2.2

private theorem t3_7 : Pass false q3_7 :=
  linkSlices false q3_7 [⟨q3_5,t3_5⟩,⟨q3_4,arithmeticFacts0.1.1.1.1.1.1.1.2.2.1⟩,⟨q3_6,arithmeticFacts0.1.1.1.1.1.1.2.1.1⟩] arithmeticFacts0.1.1.1.1.1.1.2.1.2.1

private theorem t3_8 : Pass false q3_8 :=
  linkSlices false q3_8 [⟨q3_7,t3_7⟩] arithmeticFacts0.1.1.1.1.1.1.2.1.2.2

private theorem t21_2 : Pass false q21_2 :=
  linkSlices false q21_2 [⟨q21_1,arithmeticFacts0.1.1.1.1.1.1.2.2.1.2⟩] arithmeticFacts0.1.1.1.1.1.1.2.2.2.1

private theorem t21_6 : Pass false q21_6 :=
  linkSlices false q21_6 [⟨q21_4,arithmeticFacts0.1.1.1.1.1.2.1.1.1⟩] arithmeticFacts0.1.1.1.1.1.2.1.1.2.2

private theorem t21_8 : Pass false q21_8 :=
  linkSlices false q21_8 [⟨q21_7,arithmeticFacts0.1.1.1.1.1.2.1.2.1.1⟩] arithmeticFacts0.1.1.1.1.1.2.1.2.1.2

private theorem t21_9 : Pass false q21_9 :=
  linkSlices false q21_9 [⟨q21_8,t21_8⟩] arithmeticFacts0.1.1.1.1.1.2.1.2.2.1

private theorem t21_10 : Pass false q21_10 :=
  linkSlices false q21_10 [⟨q21_9,t21_9⟩] arithmeticFacts0.1.1.1.1.1.2.1.2.2.2

private theorem t21_11 : Pass false q21_11 :=
  linkSlices false q21_11 [⟨q21_3,arithmeticFacts0.1.1.1.1.1.1.2.2.2.2⟩,⟨q21_2,t21_2⟩] arithmeticFacts0.1.1.1.1.1.2.2.1.1

private theorem t21_12 : Pass false q21_12 :=
  linkSlices false q21_12 [⟨q21_6,t21_6⟩,⟨q21_5,arithmeticFacts0.1.1.1.1.1.2.1.1.2.1⟩] arithmeticFacts0.1.1.1.1.1.2.2.1.2.1

private theorem t21_13 : Pass false q21_13 :=
  linkSlices false q21_13 [⟨q21_10,t21_10⟩,⟨q21_12,t21_12⟩,⟨q21_11,t21_11⟩] arithmeticFacts0.1.1.1.1.1.2.2.1.2.2

private theorem t21_15 : Pass false q21_15 :=
  linkSlices false q21_15 [⟨q21_14,arithmeticFacts0.1.1.1.1.1.2.2.2.1.1⟩] arithmeticFacts0.1.1.1.1.1.2.2.2.1.2

private theorem t21_20 : Pass false q21_20 :=
  linkSlices false q21_20 [⟨q21_17,arithmeticFacts0.1.1.1.1.1.2.2.2.2.2⟩,⟨q21_18,arithmeticFacts0.1.1.1.1.2.1.1.1.1⟩,⟨q21_19,arithmeticFacts0.1.1.1.1.2.1.1.1.2.1⟩] arithmeticFacts0.1.1.1.1.2.1.1.1.2.2

private theorem t21_22 : Pass false q21_22 :=
  linkSlices false q21_22 [⟨q21_21,arithmeticFacts0.1.1.1.1.2.1.1.2.1⟩] arithmeticFacts0.1.1.1.1.2.1.1.2.2.1

private theorem t21_25 : Pass false q21_25 :=
  linkSlices false q21_25 [⟨q21_24,arithmeticFacts0.1.1.1.1.2.1.2.1.1⟩] arithmeticFacts0.1.1.1.1.2.1.2.1.2.1

private theorem t21_26 : Pass false q21_26 :=
  linkSlices false q21_26 [⟨q21_25,t21_25⟩] arithmeticFacts0.1.1.1.1.2.1.2.1.2.2

private theorem t21_27 : Pass false q21_27 :=
  linkSlices false q21_27 [⟨q21_23,arithmeticFacts0.1.1.1.1.2.1.1.2.2.2⟩,⟨q21_26,t21_26⟩] arithmeticFacts0.1.1.1.1.2.1.2.2.1.1

private theorem t21_28 : Pass false q21_28 :=
  linkSlices false q21_28 [⟨q21_22,t21_22⟩] arithmeticFacts0.1.1.1.1.2.1.2.2.1.2

private theorem t21_29 : Pass false q21_29 :=
  linkSlices false q21_29 [⟨q21_28,t21_28⟩,⟨q21_27,t21_27⟩] arithmeticFacts0.1.1.1.1.2.1.2.2.2.1

private theorem t21_30 : Pass false q21_30 :=
  linkSlices false q21_30 [⟨q21_29,t21_29⟩] arithmeticFacts0.1.1.1.1.2.1.2.2.2.2

private theorem t21_32 : Pass false q21_32 :=
  linkSlices false q21_32 [⟨q21_15,t21_15⟩,⟨q21_16,arithmeticFacts0.1.1.1.1.1.2.2.2.2.1⟩] arithmeticFacts0.1.1.1.1.2.2.1.1.2.1

private theorem t21_33 : Pass false q21_33 :=
  linkSlices false q21_33 [⟨q21_20,t21_20⟩,⟨q21_30,t21_30⟩] arithmeticFacts0.1.1.1.1.2.2.1.1.2.2

private theorem t21_37 : Pass false q21_37 :=
  linkSlices false q21_37 [⟨q21_36,arithmeticFacts0.1.1.1.1.2.2.1.2.2.1⟩] arithmeticFacts0.1.1.1.1.2.2.1.2.2.2

private theorem t21_39 : Pass false q21_39 :=
  linkSlices false q21_39 [⟨q21_33,t21_33⟩,⟨q21_32,t21_32⟩,⟨q21_31,arithmeticFacts0.1.1.1.1.2.2.1.1.1⟩,⟨q21_34,arithmeticFacts0.1.1.1.1.2.2.1.2.1.1⟩] arithmeticFacts0.1.1.1.1.2.2.2.1.2.1

private theorem t21_40 : Pass false q21_40 :=
  linkSlices false q21_40 [⟨q21_35,arithmeticFacts0.1.1.1.1.2.2.1.2.1.2⟩,⟨q21_37,t21_37⟩] arithmeticFacts0.1.1.1.1.2.2.2.1.2.2

private theorem t21_44 : Pass false q21_44 :=
  linkSlices false q21_44 [⟨q21_42,arithmeticFacts0.1.1.1.1.2.2.2.2.1.2⟩,⟨q21_43,arithmeticFacts0.1.1.1.1.2.2.2.2.2.1⟩] arithmeticFacts0.1.1.1.1.2.2.2.2.2.2

private theorem t21_46 : Pass false q21_46 :=
  linkSlices false q21_46 [⟨q21_45,arithmeticFacts0.1.1.1.2.1.1.1.1.1⟩] arithmeticFacts0.1.1.1.2.1.1.1.1.2.1

private theorem t21_51 : Pass false q21_51 :=
  linkSlices false q21_51 [⟨q21_49,arithmeticFacts0.1.1.1.2.1.1.1.2.2.1⟩] arithmeticFacts0.1.1.1.2.1.1.2.1.1

private theorem t21_52 : Pass false q21_52 :=
  linkSlices false q21_52 [⟨q21_50,arithmeticFacts0.1.1.1.2.1.1.1.2.2.2⟩] arithmeticFacts0.1.1.1.2.1.1.2.1.2.1

private theorem t21_53 : Pass false q21_53 :=
  linkSlices false q21_53 [⟨q21_52,t21_52⟩,⟨q21_51,t21_51⟩] arithmeticFacts0.1.1.1.2.1.1.2.1.2.2

private theorem t21_54 : Pass false q21_54 :=
  linkSlices false q21_54 [⟨q21_53,t21_53⟩] arithmeticFacts0.1.1.1.2.1.1.2.2.1.1

private theorem t21_55 : Pass false q21_55 :=
  linkSlices false q21_55 [⟨q21_48,arithmeticFacts0.1.1.1.2.1.1.1.2.1⟩,⟨q21_47,arithmeticFacts0.1.1.1.2.1.1.1.1.2.2⟩] arithmeticFacts0.1.1.1.2.1.1.2.2.1.2

private theorem t21_56 : Pass false q21_56 :=
  linkSlices false q21_56 [⟨q21_54,t21_54⟩,⟨q21_55,t21_55⟩] arithmeticFacts0.1.1.1.2.1.1.2.2.2.1

private theorem t21_58 : Pass false q21_58 :=
  linkSlices false q21_58 [⟨q21_57,arithmeticFacts0.1.1.1.2.1.1.2.2.2.2⟩] arithmeticFacts0.1.1.1.2.1.2.1.1.1

private theorem t21_61 : Pass false q21_61 :=
  linkSlices false q21_61 [⟨q21_59,arithmeticFacts0.1.1.1.2.1.2.1.1.2.1⟩,⟨q21_58,t21_58⟩] arithmeticFacts0.1.1.1.2.1.2.1.2.1.1

private theorem t21_64 : Pass false q21_64 :=
  linkSlices false q21_64 [⟨q21_63,arithmeticFacts0.1.1.1.2.1.2.1.2.2.1⟩] arithmeticFacts0.1.1.1.2.1.2.1.2.2.2

private theorem t21_65 : Pass false q21_65 :=
  linkSlices false q21_65 [⟨q21_64,t21_64⟩] arithmeticFacts0.1.1.1.2.1.2.2.1.1

private theorem t21_66 : Pass false q21_66 :=
  linkSlices false q21_66 [⟨q21_62,arithmeticFacts0.1.1.1.2.1.2.1.2.1.2⟩,⟨q21_61,t21_61⟩,⟨q21_60,arithmeticFacts0.1.1.1.2.1.2.1.1.2.2⟩] arithmeticFacts0.1.1.1.2.1.2.2.1.2.1

private theorem t21_68 : Pass false q21_68 :=
  linkSlices false q21_68 [⟨q21_66,t21_66⟩,⟨q21_65,t21_65⟩] arithmeticFacts0.1.1.1.2.1.2.2.2.1.1

private theorem t21_70 : Pass false q21_70 :=
  linkSlices false q21_70 [⟨q21_67,arithmeticFacts0.1.1.1.2.1.2.2.1.2.2⟩] arithmeticFacts0.1.1.1.2.1.2.2.2.2.1

private theorem t21_73 : Pass false q21_73 :=
  linkSlices false q21_73 [⟨q21_72,arithmeticFacts0.1.1.1.2.2.1.1.1.1⟩,⟨q21_71,arithmeticFacts0.1.1.1.2.1.2.2.2.2.2⟩] arithmeticFacts0.1.1.1.2.2.1.1.1.2.1

private theorem t21_75 : Pass false q21_75 :=
  linkSlices false q21_75 [⟨q21_70,t21_70⟩,⟨q21_69,arithmeticFacts0.1.1.1.2.1.2.2.2.1.2⟩,⟨q21_68,t21_68⟩] arithmeticFacts0.1.1.1.2.2.1.1.2.1

private theorem t21_77 : Pass false q21_77 :=
  linkSlices false q21_77 [⟨q21_76,arithmeticFacts0.1.1.1.2.2.1.1.2.2.1⟩] arithmeticFacts0.1.1.1.2.2.1.1.2.2.2

private theorem t21_78 : Pass false q21_78 :=
  linkSlices false q21_78 [⟨q21_77,t21_77⟩] arithmeticFacts0.1.1.1.2.2.1.2.1.1

private theorem t21_79 : Pass false q21_79 :=
  linkSlices false q21_79 [⟨q21_73,t21_73⟩,⟨q21_75,t21_75⟩,⟨q21_74,arithmeticFacts0.1.1.1.2.2.1.1.1.2.2⟩] arithmeticFacts0.1.1.1.2.2.1.2.1.2.1

private theorem t21_80 : Pass false q21_80 :=
  linkSlices false q21_80 [⟨q21_78,t21_78⟩,⟨q21_79,t21_79⟩] arithmeticFacts0.1.1.1.2.2.1.2.1.2.2

private theorem t21_83 : Pass false q21_83 :=
  linkSlices false q21_83 [⟨q21_82,arithmeticFacts0.1.1.1.2.2.1.2.2.1.2⟩] arithmeticFacts0.1.1.1.2.2.1.2.2.2.1

private theorem t21_84 : Pass false q21_84 :=
  linkSlices false q21_84 [⟨q21_83,t21_83⟩] arithmeticFacts0.1.1.1.2.2.1.2.2.2.2

private theorem t21_85 : Pass false q21_85 :=
  linkSlices false q21_85 [⟨q21_81,arithmeticFacts0.1.1.1.2.2.1.2.2.1.1⟩] arithmeticFacts0.1.1.1.2.2.2.1.1.1

private theorem t21_88 : Pass false q21_88 :=
  linkSlices false q21_88 [⟨q21_87,arithmeticFacts0.1.1.1.2.2.2.1.1.2.2⟩] arithmeticFacts0.1.1.1.2.2.2.1.2.1.1

private theorem t21_92 : Pass false q21_92 :=
  linkSlices false q21_92 [⟨q21_89,arithmeticFacts0.1.1.1.2.2.2.1.2.1.2⟩,⟨q21_88,t21_88⟩] arithmeticFacts0.1.1.1.2.2.2.2.1.1

private theorem t21_93 : Pass false q21_93 :=
  linkSlices false q21_93 [⟨q21_90,arithmeticFacts0.1.1.1.2.2.2.1.2.2.1⟩,⟨q21_92,t21_92⟩,⟨q21_91,arithmeticFacts0.1.1.1.2.2.2.1.2.2.2⟩] arithmeticFacts0.1.1.1.2.2.2.2.1.2.1

private theorem t21_94 : Pass false q21_94 :=
  linkSlices false q21_94 [⟨q21_86,arithmeticFacts0.1.1.1.2.2.2.1.1.2.1⟩] arithmeticFacts0.1.1.1.2.2.2.2.1.2.2

private theorem t21_99 : Pass false q21_99 :=
  linkSlices false q21_99 [⟨q21_95,arithmeticFacts0.1.1.1.2.2.2.2.2.1.1⟩,⟨q21_94,t21_94⟩,⟨q21_93,t21_93⟩,⟨q21_97,arithmeticFacts0.1.1.1.2.2.2.2.2.2.1⟩,⟨q21_96,arithmeticFacts0.1.1.1.2.2.2.2.2.1.2⟩] arithmeticFacts0.1.1.2.1.1.1.1.1.1

private theorem t21_102 : Pass false q21_102 :=
  linkSlices false q21_102 [⟨q21_98,arithmeticFacts0.1.1.1.2.2.2.2.2.2.2⟩] arithmeticFacts0.1.1.2.1.1.1.1.2.1

private theorem t21_103 : Pass false q21_103 :=
  linkSlices false q21_103 [⟨q21_102,t21_102⟩,⟨q21_101,arithmeticFacts0.1.1.2.1.1.1.1.1.2.2⟩,⟨q21_100,arithmeticFacts0.1.1.2.1.1.1.1.1.2.1⟩,⟨q21_99,t21_99⟩] arithmeticFacts0.1.1.2.1.1.1.1.2.2.1

private theorem t21_105 : Pass false q21_105 :=
  linkSlices false q21_105 [⟨q21_104,arithmeticFacts0.1.1.2.1.1.1.1.2.2.2⟩] arithmeticFacts0.1.1.2.1.1.1.2.1.1

private theorem t21_108 : Pass false q21_108 :=
  linkSlices false q21_108 [⟨q21_106,arithmeticFacts0.1.1.2.1.1.1.2.1.2.1⟩,⟨q21_107,arithmeticFacts0.1.1.2.1.1.1.2.1.2.2⟩] arithmeticFacts0.1.1.2.1.1.1.2.2.1.1

private theorem t21_109 : Pass false q21_109 :=
  linkSlices false q21_109 [⟨q21_108,t21_108⟩] arithmeticFacts0.1.1.2.1.1.1.2.2.1.2

private theorem t21_110 : Pass false q21_110 :=
  linkSlices false q21_110 [⟨q21_103,t21_103⟩] arithmeticFacts0.1.1.2.1.1.1.2.2.2.1

private theorem t21_112 : Pass false q21_112 :=
  linkSlices false q21_112 [⟨q21_111,arithmeticFacts0.1.1.2.1.1.1.2.2.2.2⟩] arithmeticFacts0.1.1.2.1.1.2.1.1.1

private theorem t21_113 : Pass false q21_113 :=
  linkSlices false q21_113 [⟨q21_84,t21_84⟩,⟨q21_85,t21_85⟩] arithmeticFacts0.1.1.2.1.1.2.1.1.2.1

private theorem t21_114 : Pass false q21_114 :=
  linkSlices false q21_114 [⟨q21_105,t21_105⟩,⟨q21_110,t21_110⟩,⟨q21_109,t21_109⟩,⟨q21_113,t21_113⟩,⟨q21_112,t21_112⟩] arithmeticFacts0.1.1.2.1.1.2.1.1.2.2

private theorem t21_115 : Pass false q21_115 :=
  linkSlices false q21_115 [⟨q21_80,t21_80⟩] arithmeticFacts0.1.1.2.1.1.2.1.2.1.1

private theorem t21_117 : Pass false q21_117 :=
  linkSlices false q21_117 [⟨q21_114,t21_114⟩,⟨q21_115,t21_115⟩] arithmeticFacts0.1.1.2.1.1.2.1.2.2.1

private theorem t21_119 : Pass false q21_119 :=
  linkSlices false q21_119 [⟨q21_116,arithmeticFacts0.1.1.2.1.1.2.1.2.1.2⟩,⟨q21_117,t21_117⟩] arithmeticFacts0.1.1.2.1.1.2.2.1.1

private theorem t21_120 : Pass false q21_120 :=
  linkSlices false q21_120 [⟨q21_44,t21_44⟩,⟨q21_41,arithmeticFacts0.1.1.1.1.2.2.2.2.1.1⟩,⟨q21_46,t21_46⟩] arithmeticFacts0.1.1.2.1.1.2.2.1.2.1

private theorem t21_121 : Pass false q21_121 :=
  linkSlices false q21_121 [⟨q21_0,arithmeticFacts0.1.1.1.1.1.1.2.2.1.1⟩,⟨q21_13,t21_13⟩,⟨q21_40,t21_40⟩,⟨q21_39,t21_39⟩,⟨q21_38,arithmeticFacts0.1.1.1.1.2.2.2.1.1⟩] arithmeticFacts0.1.1.2.1.1.2.2.1.2.2

private theorem t21_122 : Pass false q21_122 :=
  linkSlices false q21_122 [⟨q21_56,t21_56⟩,⟨q21_120,t21_120⟩,⟨q21_119,t21_119⟩,⟨q21_118,arithmeticFacts0.1.1.2.1.1.2.1.2.2.2⟩] arithmeticFacts0.1.1.2.1.1.2.2.2.1.1

private theorem t21_125 : Pass false q21_125 :=
  linkSlices false q21_125 [⟨q21_124,arithmeticFacts0.1.1.2.1.1.2.2.2.2.1⟩] arithmeticFacts0.1.1.2.1.1.2.2.2.2.2

private theorem t21_126 : Pass false q21_126 :=
  linkSlices false q21_126 [⟨q21_125,t21_125⟩] arithmeticFacts0.1.1.2.1.2.1.1.1.1

private theorem t21_128 : Pass false q21_128 :=
  linkSlices false q21_128 [⟨q21_127,arithmeticFacts0.1.1.2.1.2.1.1.1.2.1⟩,⟨q21_126,t21_126⟩] arithmeticFacts0.1.1.2.1.2.1.1.1.2.2

private theorem t21_130 : Pass false q21_130 :=
  linkSlices false q21_130 [⟨q21_128,t21_128⟩] arithmeticFacts0.1.1.2.1.2.1.1.2.2.1

private theorem t21_132 : Pass false q21_132 :=
  linkSlices false q21_132 [⟨q21_129,arithmeticFacts0.1.1.2.1.2.1.1.2.1⟩,⟨q21_130,t21_130⟩,⟨q21_131,arithmeticFacts0.1.1.2.1.2.1.1.2.2.2⟩] arithmeticFacts0.1.1.2.1.2.1.2.1.1

private theorem t21_133 : Pass false q21_133 :=
  linkSlices false q21_133 [⟨q21_123,arithmeticFacts0.1.1.2.1.1.2.2.2.1.2⟩] arithmeticFacts0.1.1.2.1.2.1.2.1.2.1

private theorem t21_134 : Pass false q21_134 :=
  linkSlices false q21_134 [⟨q21_132,t21_132⟩,⟨q21_133,t21_133⟩] arithmeticFacts0.1.1.2.1.2.1.2.1.2.2

private theorem t21_135 : Pass false q21_135 :=
  linkSlices false q21_135 [⟨q21_122,t21_122⟩,⟨q21_121,t21_121⟩,⟨q21_134,t21_134⟩] arithmeticFacts0.1.1.2.1.2.1.2.2.1.1

private theorem t111_3 : Pass true q111_3 :=
  linkSlices true q111_3 [⟨q111_1,arithmeticFacts0.1.1.2.1.2.1.2.2.2.1⟩,⟨q111_0,arithmeticFacts0.1.1.2.1.2.1.2.2.1.2⟩] arithmeticFacts0.1.1.2.1.2.2.1.1.1

private theorem t111_4 : Pass true q111_4 :=
  linkSlices true q111_4 [⟨q111_3,t111_3⟩,⟨q111_2,arithmeticFacts0.1.1.2.1.2.1.2.2.2.2⟩] arithmeticFacts0.1.1.2.1.2.2.1.1.2.1

private theorem t111_6 : Pass true q111_6 :=
  linkSlices true q111_6 [⟨q111_5,arithmeticFacts0.1.1.2.1.2.2.1.1.2.2⟩] arithmeticFacts0.1.1.2.1.2.2.1.2.1.1

private theorem t111_8 : Pass true q111_8 :=
  linkSlices true q111_8 [⟨q111_7,arithmeticFacts0.1.1.2.1.2.2.1.2.1.2⟩,⟨q111_6,t111_6⟩] arithmeticFacts0.1.1.2.1.2.2.1.2.2.1

private theorem t111_9 : Pass true q111_9 :=
  linkSlices true q111_9 [⟨q111_4,t111_4⟩,⟨q111_8,t111_8⟩] arithmeticFacts0.1.1.2.1.2.2.1.2.2.2

private theorem t111_10 : Pass true q111_10 :=
  linkSlices true q111_10 [⟨q111_9,t111_9⟩] arithmeticFacts0.1.1.2.1.2.2.2.1.1

private theorem t111_13 : Pass true q111_13 :=
  linkSlices true q111_13 [⟨q111_12,arithmeticFacts0.1.1.2.1.2.2.2.1.2.2⟩] arithmeticFacts0.1.1.2.1.2.2.2.2.1.1

private theorem t111_15 : Pass true q111_15 :=
  linkSlices true q111_15 [⟨q111_14,arithmeticFacts0.1.1.2.1.2.2.2.2.1.2⟩] arithmeticFacts0.1.1.2.1.2.2.2.2.2.1

private theorem t111_16 : Pass true q111_16 :=
  linkSlices true q111_16 [⟨q111_13,t111_13⟩,⟨q111_15,t111_15⟩] arithmeticFacts0.1.1.2.1.2.2.2.2.2.2

private theorem t111_17 : Pass true q111_17 :=
  linkSlices true q111_17 [⟨q111_16,t111_16⟩] arithmeticFacts0.1.1.2.2.1.1.1.1.1

private theorem t111_25 : Pass true q111_25 :=
  linkSlices true q111_25 [⟨q111_24,arithmeticFacts0.1.1.2.2.1.1.2.1.2.1⟩] arithmeticFacts0.1.1.2.2.1.1.2.1.2.2

private theorem t111_29 : Pass true q111_29 :=
  linkSlices true q111_29 [⟨q111_27,arithmeticFacts0.1.1.2.2.1.1.2.2.1.2⟩] arithmeticFacts0.1.1.2.2.1.1.2.2.2.2

private theorem t111_32 : Pass true q111_32 :=
  linkSlices true q111_32 [⟨q111_29,t111_29⟩,⟨q111_28,arithmeticFacts0.1.1.2.2.1.1.2.2.2.1⟩] arithmeticFacts0.1.1.2.2.1.2.1.1.2.2

private theorem t111_33 : Pass true q111_33 :=
  linkSlices true q111_33 [⟨q111_25,t111_25⟩,⟨q111_26,arithmeticFacts0.1.1.2.2.1.1.2.2.1.1⟩] arithmeticFacts0.1.1.2.2.1.2.1.2.1.1

private theorem t111_36 : Pass true q111_36 :=
  linkSlices true q111_36 [⟨q111_35,arithmeticFacts0.1.1.2.2.1.2.1.2.2.1⟩] arithmeticFacts0.1.1.2.2.1.2.1.2.2.2

private theorem t111_37 : Pass true q111_37 :=
  linkSlices true q111_37 [⟨q111_36,t111_36⟩] arithmeticFacts0.1.1.2.2.1.2.2.1.1

private theorem t111_40 : Pass true q111_40 :=
  linkSlices true q111_40 [⟨q111_23,arithmeticFacts0.1.1.2.2.1.1.2.1.1⟩,⟨q111_22,arithmeticFacts0.1.1.2.2.1.1.1.2.2.2⟩] arithmeticFacts0.1.1.2.2.1.2.2.2.1.1

private theorem t111_41 : Pass true q111_41 :=
  linkSlices true q111_41 [⟨q111_33,t111_33⟩,⟨q111_32,t111_32⟩,⟨q111_31,arithmeticFacts0.1.1.2.2.1.2.1.1.2.1⟩,⟨q111_30,arithmeticFacts0.1.1.2.2.1.2.1.1.1⟩] arithmeticFacts0.1.1.2.2.1.2.2.2.1.2

private theorem t111_42 : Pass true q111_42 :=
  linkSlices true q111_42 [⟨q111_34,arithmeticFacts0.1.1.2.2.1.2.1.2.1.2⟩] arithmeticFacts0.1.1.2.2.1.2.2.2.2.1

private theorem t111_44 : Pass true q111_44 :=
  linkSlices true q111_44 [⟨q111_37,t111_37⟩,⟨q111_43,arithmeticFacts0.1.1.2.2.1.2.2.2.2.2⟩,⟨q111_42,t111_42⟩,⟨q111_41,t111_41⟩,⟨q111_40,t111_40⟩,⟨q111_39,arithmeticFacts0.1.1.2.2.1.2.2.1.2.2⟩,⟨q111_38,arithmeticFacts0.1.1.2.2.1.2.2.1.2.1⟩] arithmeticFacts0.1.1.2.2.2.1.1.1.1

private theorem t111_45 : Pass true q111_45 :=
  linkSlices true q111_45 [⟨q111_19,arithmeticFacts0.1.1.2.2.1.1.1.1.2.2⟩] arithmeticFacts0.1.1.2.2.2.1.1.1.2.1

private theorem t111_47 : Pass true q111_47 :=
  linkSlices true q111_47 [⟨q111_20,arithmeticFacts0.1.1.2.2.1.1.1.2.1⟩] arithmeticFacts0.1.1.2.2.2.1.1.2.1

private theorem t111_48 : Pass true q111_48 :=
  linkSlices true q111_48 [⟨q111_21,arithmeticFacts0.1.1.2.2.1.1.1.2.2.1⟩] arithmeticFacts0.1.1.2.2.2.1.1.2.2.1

private theorem t111_53 : Pass true q111_53 :=
  linkSlices true q111_53 [⟨q111_49,arithmeticFacts0.1.1.2.2.2.1.1.2.2.2⟩,⟨q111_48,t111_48⟩,⟨q111_47,t111_47⟩,⟨q111_46,arithmeticFacts0.1.1.2.2.2.1.1.1.2.2⟩,⟨q111_45,t111_45⟩,⟨q111_44,t111_44⟩] arithmeticFacts0.1.1.2.2.2.1.2.2.1.1

private theorem t111_54 : Pass true q111_54 :=
  linkSlices true q111_54 [⟨q111_51,arithmeticFacts0.1.1.2.2.2.1.2.1.2.1⟩] arithmeticFacts0.1.1.2.2.2.1.2.2.1.2

private theorem t111_55 : Pass true q111_55 :=
  linkSlices true q111_55 [⟨q111_50,arithmeticFacts0.1.1.2.2.2.1.2.1.1⟩] arithmeticFacts0.1.1.2.2.2.1.2.2.2.1

private theorem t111_56 : Pass true q111_56 :=
  linkSlices true q111_56 [⟨q111_18,arithmeticFacts0.1.1.2.2.1.1.1.1.2.1⟩] arithmeticFacts0.1.1.2.2.2.1.2.2.2.2

private theorem t111_61 : Pass true q111_61 :=
  linkSlices true q111_61 [⟨q111_58,arithmeticFacts0.1.1.2.2.2.2.1.1.2.1⟩] arithmeticFacts0.1.1.2.2.2.2.1.2.1.2

private theorem t111_62 : Pass true q111_62 :=
  linkSlices true q111_62 [⟨q111_59,arithmeticFacts0.1.1.2.2.2.2.1.1.2.2⟩,⟨q111_61,t111_61⟩,⟨q111_60,arithmeticFacts0.1.1.2.2.2.2.1.2.1.1⟩] arithmeticFacts0.1.1.2.2.2.2.1.2.2.1

private theorem t111_68 : Pass true q111_68 :=
  linkSlices true q111_68 [⟨q111_67,arithmeticFacts0.1.1.2.2.2.2.2.2.1.1⟩,⟨q111_66,arithmeticFacts0.1.1.2.2.2.2.2.1.2.2⟩] arithmeticFacts0.1.1.2.2.2.2.2.2.1.2

private theorem t111_71 : Pass true q111_71 :=
  linkSlices true q111_71 [⟨q111_69,arithmeticFacts0.1.1.2.2.2.2.2.2.2.1⟩,⟨q111_68,t111_68⟩] arithmeticFacts0.1.2.1.1.1.1.1.1.1

private theorem t111_75 : Pass true q111_75 :=
  linkSlices true q111_75 [⟨q111_74,arithmeticFacts0.1.2.1.1.1.1.1.2.1⟩] arithmeticFacts0.1.2.1.1.1.1.1.2.2.1

private theorem t111_76 : Pass true q111_76 :=
  linkSlices true q111_76 [⟨q111_75,t111_75⟩] arithmeticFacts0.1.2.1.1.1.1.1.2.2.2

private theorem t111_80 : Pass true q111_80 :=
  linkSlices true q111_80 [⟨q111_77,arithmeticFacts0.1.2.1.1.1.1.2.1.1⟩] arithmeticFacts0.1.2.1.1.1.1.2.2.1.1

private theorem t111_81 : Pass true q111_81 :=
  linkSlices true q111_81 [⟨q111_76,t111_76⟩] arithmeticFacts0.1.2.1.1.1.1.2.2.1.2

private theorem t111_82 : Pass true q111_82 :=
  linkSlices true q111_82 [⟨q111_71,t111_71⟩,⟨q111_70,arithmeticFacts0.1.1.2.2.2.2.2.2.2.2⟩,⟨q111_72,arithmeticFacts0.1.2.1.1.1.1.1.1.2.1⟩] arithmeticFacts0.1.2.1.1.1.1.2.2.2.1

private theorem t111_83 : Pass true q111_83 :=
  linkSlices true q111_83 [⟨q111_80,t111_80⟩,⟨q111_79,arithmeticFacts0.1.2.1.1.1.1.2.1.2.2⟩,⟨q111_78,arithmeticFacts0.1.2.1.1.1.1.2.1.2.1⟩,⟨q111_81,t111_81⟩] arithmeticFacts0.1.2.1.1.1.1.2.2.2.2

private theorem t111_85 : Pass true q111_85 :=
  linkSlices true q111_85 [⟨q111_57,arithmeticFacts0.1.1.2.2.2.2.1.1.1⟩,⟨q111_56,t111_56⟩,⟨q111_55,t111_55⟩,⟨q111_54,t111_54⟩,⟨q111_53,t111_53⟩,⟨q111_52,arithmeticFacts0.1.1.2.2.2.1.2.1.2.2⟩] arithmeticFacts0.1.2.1.1.1.2.1.1.2.1

private theorem t111_86 : Pass true q111_86 :=
  linkSlices true q111_86 [⟨q111_73,arithmeticFacts0.1.2.1.1.1.1.1.1.2.2⟩,⟨q111_84,arithmeticFacts0.1.2.1.1.1.2.1.1.1⟩,⟨q111_83,t111_83⟩,⟨q111_82,t111_82⟩] arithmeticFacts0.1.2.1.1.1.2.1.1.2.2

private theorem t111_87 : Pass true q111_87 :=
  linkSlices true q111_87 [⟨q111_65,arithmeticFacts0.1.1.2.2.2.2.2.1.2.1⟩,⟨q111_64,arithmeticFacts0.1.1.2.2.2.2.2.1.1⟩,⟨q111_63,arithmeticFacts0.1.1.2.2.2.2.1.2.2.2⟩,⟨q111_62,t111_62⟩] arithmeticFacts0.1.2.1.1.1.2.1.2.1.1

private theorem t111_89 : Pass true q111_89 :=
  linkSlices true q111_89 [⟨q111_88,arithmeticFacts0.1.2.1.1.1.2.1.2.1.2⟩,⟨q111_87,t111_87⟩,⟨q111_86,t111_86⟩,⟨q111_85,t111_85⟩] arithmeticFacts0.1.2.1.1.1.2.1.2.2.1

private theorem t111_92 : Pass true q111_92 :=
  linkSlices true q111_92 [⟨q111_91,arithmeticFacts0.1.2.1.1.1.2.2.1.1⟩] arithmeticFacts0.1.2.1.1.1.2.2.1.2.1

private theorem t111_93 : Pass true q111_93 :=
  linkSlices true q111_93 [⟨q111_92,t111_92⟩] arithmeticFacts0.1.2.1.1.1.2.2.1.2.2

private theorem t111_96 : Pass true q111_96 :=
  linkSlices true q111_96 [⟨q111_95,arithmeticFacts0.1.2.1.1.1.2.2.2.1.2⟩,⟨q111_94,arithmeticFacts0.1.2.1.1.1.2.2.2.1.1⟩] arithmeticFacts0.1.2.1.1.1.2.2.2.2.1

private theorem t111_98 : Pass true q111_98 :=
  linkSlices true q111_98 [⟨q111_97,arithmeticFacts0.1.2.1.1.1.2.2.2.2.2⟩,⟨q111_96,t111_96⟩] arithmeticFacts0.1.2.1.1.2.1.1.1.1

private theorem t111_101 : Pass true q111_101 :=
  linkSlices true q111_101 [⟨q111_99,arithmeticFacts0.1.2.1.1.2.1.1.1.2.1⟩,⟨q111_98,t111_98⟩] arithmeticFacts0.1.2.1.1.2.1.1.2.1

private theorem t111_102 : Pass true q111_102 :=
  linkSlices true q111_102 [⟨q111_100,arithmeticFacts0.1.2.1.1.2.1.1.1.2.2⟩] arithmeticFacts0.1.2.1.1.2.1.1.2.2.1

private theorem t111_103 : Pass true q111_103 :=
  linkSlices true q111_103 [⟨q111_102,t111_102⟩,⟨q111_101,t111_101⟩] arithmeticFacts0.1.2.1.1.2.1.1.2.2.2

private theorem t111_105 : Pass true q111_105 :=
  linkSlices true q111_105 [⟨q111_93,t111_93⟩,⟨q111_104,arithmeticFacts0.1.2.1.1.2.1.2.1.1⟩,⟨q111_103,t111_103⟩] arithmeticFacts0.1.2.1.1.2.1.2.1.2.1

private theorem t111_107 : Pass true q111_107 :=
  linkSlices true q111_107 [⟨q111_106,arithmeticFacts0.1.2.1.1.2.1.2.1.2.2⟩] arithmeticFacts0.1.2.1.1.2.1.2.2.1.1

private theorem t111_109 : Pass true q111_109 :=
  linkSlices true q111_109 [⟨q111_108,arithmeticFacts0.1.2.1.1.2.1.2.2.1.2⟩,⟨q111_107,t111_107⟩] arithmeticFacts0.1.2.1.1.2.1.2.2.2.1

private theorem t111_112 : Pass true q111_112 :=
  linkSlices true q111_112 [⟨q111_111,arithmeticFacts0.1.2.1.1.2.2.1.1.1⟩] arithmeticFacts0.1.2.1.1.2.2.1.1.2.1

private theorem t111_116 : Pass true q111_116 :=
  linkSlices true q111_116 [⟨q111_115,arithmeticFacts0.1.2.1.1.2.2.1.2.1.2⟩,⟨q111_114,arithmeticFacts0.1.2.1.1.2.2.1.2.1.1⟩,⟨q111_113,arithmeticFacts0.1.2.1.1.2.2.1.1.2.2⟩] arithmeticFacts0.1.2.1.1.2.2.1.2.2.1

private theorem t111_121 : Pass true q111_121 :=
  linkSlices true q111_121 [⟨q111_119,arithmeticFacts0.1.2.1.1.2.2.2.1.2.1⟩,⟨q111_118,arithmeticFacts0.1.2.1.1.2.2.2.1.1⟩] arithmeticFacts0.1.2.1.1.2.2.2.2.1.1

private theorem t111_123 : Pass true q111_123 :=
  linkSlices true q111_123 [⟨q111_122,arithmeticFacts0.1.2.1.1.2.2.2.2.1.2⟩,⟨q111_121,t111_121⟩,⟨q111_120,arithmeticFacts0.1.2.1.1.2.2.2.1.2.2⟩] arithmeticFacts0.1.2.1.1.2.2.2.2.2.1

private theorem t111_124 : Pass true q111_124 :=
  linkSlices true q111_124 [⟨q111_117,arithmeticFacts0.1.2.1.1.2.2.1.2.2.2⟩,⟨q111_116,t111_116⟩] arithmeticFacts0.1.2.1.1.2.2.2.2.2.2

private theorem t111_126 : Pass true q111_126 :=
  linkSlices true q111_126 [⟨q111_125,arithmeticFacts0.1.2.1.2.1.1.1.1.1⟩] arithmeticFacts0.1.2.1.2.1.1.1.1.2.1

private theorem t111_127 : Pass true q111_127 :=
  linkSlices true q111_127 [⟨q111_112,t111_112⟩] arithmeticFacts0.1.2.1.2.1.1.1.1.2.2

private theorem t111_128 : Pass true q111_128 :=
  linkSlices true q111_128 [⟨q111_124,t111_124⟩,⟨q111_123,t111_123⟩,⟨q111_126,t111_126⟩] arithmeticFacts0.1.2.1.2.1.1.1.2.1

private theorem t111_132 : Pass true q111_132 :=
  linkSlices true q111_132 [⟨q111_131,arithmeticFacts0.1.2.1.2.1.1.2.1.1⟩,⟨q111_130,arithmeticFacts0.1.2.1.2.1.1.1.2.2.2⟩] arithmeticFacts0.1.2.1.2.1.1.2.1.2.1

private theorem t111_134 : Pass true q111_134 :=
  linkSlices true q111_134 [⟨q111_129,arithmeticFacts0.1.2.1.2.1.1.1.2.2.1⟩] arithmeticFacts0.1.2.1.2.1.1.2.2.1.1

private theorem t111_135 : Pass true q111_135 :=
  linkSlices true q111_135 [⟨q111_132,t111_132⟩] arithmeticFacts0.1.2.1.2.1.1.2.2.1.2

private theorem t111_140 : Pass true q111_140 :=
  linkSlices true q111_140 [⟨q111_137,arithmeticFacts0.1.2.1.2.1.1.2.2.2.2⟩] arithmeticFacts0.1.2.1.2.1.2.1.1.2.2

private theorem t111_142 : Pass true q111_142 :=
  linkSlices true q111_142 [⟨q111_141,arithmeticFacts0.1.2.1.2.1.2.1.2.1.1⟩] arithmeticFacts0.1.2.1.2.1.2.1.2.1.2

private theorem t111_143 : Pass true q111_143 :=
  linkSlices true q111_143 [⟨q111_142,t111_142⟩] arithmeticFacts0.1.2.1.2.1.2.1.2.2.1

private theorem t111_144 : Pass true q111_144 :=
  linkSlices true q111_144 [⟨q111_139,arithmeticFacts0.1.2.1.2.1.2.1.1.2.1⟩,⟨q111_138,arithmeticFacts0.1.2.1.2.1.2.1.1.1⟩,⟨q111_140,t111_140⟩] arithmeticFacts0.1.2.1.2.1.2.1.2.2.2

private theorem t111_145 : Pass true q111_145 :=
  linkSlices true q111_145 [⟨q111_143,t111_143⟩] arithmeticFacts0.1.2.1.2.1.2.2.1.1

private theorem t111_146 : Pass true q111_146 :=
  linkSlices true q111_146 [⟨q111_136,arithmeticFacts0.1.2.1.2.1.1.2.2.2.1⟩] arithmeticFacts0.1.2.1.2.1.2.2.1.2.1

private theorem t111_148 : Pass true q111_148 :=
  linkSlices true q111_148 [⟨q111_145,t111_145⟩,⟨q111_144,t111_144⟩,⟨q111_147,arithmeticFacts0.1.2.1.2.1.2.2.1.2.2⟩,⟨q111_146,t111_146⟩] arithmeticFacts0.1.2.1.2.1.2.2.2.1.1

private theorem t111_150 : Pass true q111_150 :=
  linkSlices true q111_150 [⟨q111_110,arithmeticFacts0.1.2.1.1.2.1.2.2.2.2⟩,⟨q111_109,t111_109⟩,⟨q111_128,t111_128⟩,⟨q111_127,t111_127⟩] arithmeticFacts0.1.2.1.2.1.2.2.2.2.1

private theorem t111_151 : Pass true q111_151 :=
  linkSlices true q111_151 [⟨q111_135,t111_135⟩,⟨q111_134,t111_134⟩,⟨q111_133,arithmeticFacts0.1.2.1.2.1.1.2.1.2.2⟩] arithmeticFacts0.1.2.1.2.1.2.2.2.2.2

private theorem t111_152 : Pass true q111_152 :=
  linkSlices true q111_152 [⟨q111_17,t111_17⟩,⟨q111_90,arithmeticFacts0.1.2.1.1.1.2.1.2.2.2⟩,⟨q111_89,t111_89⟩] arithmeticFacts0.1.2.1.2.2.1.1.1.1

private theorem t111_153 : Pass true q111_153 :=
  linkSlices true q111_153 [⟨q111_148,t111_148⟩,⟨q111_149,arithmeticFacts0.1.2.1.2.1.2.2.2.1.2⟩] arithmeticFacts0.1.2.1.2.2.1.1.1.2.1

private theorem t111_158 : Pass true q111_158 :=
  linkSlices true q111_158 [⟨q111_157,arithmeticFacts0.1.2.1.2.2.1.1.2.2.2⟩] arithmeticFacts0.1.2.1.2.2.1.2.1.1

private theorem t111_159 : Pass true q111_159 :=
  linkSlices true q111_159 [⟨q111_158,t111_158⟩] arithmeticFacts0.1.2.1.2.2.1.2.1.2.1

private theorem t111_161 : Pass true q111_161 :=
  linkSlices true q111_161 [⟨q111_159,t111_159⟩,⟨q111_160,arithmeticFacts0.1.2.1.2.2.1.2.1.2.2⟩] arithmeticFacts0.1.2.1.2.2.1.2.2.1.1

private theorem t111_167 : Pass true q111_167 :=
  linkSlices true q111_167 [⟨q111_166,arithmeticFacts0.1.2.1.2.2.2.1.1.2.1⟩] arithmeticFacts0.1.2.1.2.2.2.1.1.2.2

private theorem t111_172 : Pass true q111_172 :=
  linkSlices true q111_172 [⟨q111_170,arithmeticFacts0.1.2.1.2.2.2.1.2.2.1⟩,⟨q111_169,arithmeticFacts0.1.2.1.2.2.2.1.2.1.2⟩] arithmeticFacts0.1.2.1.2.2.2.2.1.1

private theorem t111_174 : Pass true q111_174 :=
  linkSlices true q111_174 [⟨q111_171,arithmeticFacts0.1.2.1.2.2.2.1.2.2.2⟩,⟨q111_172,t111_172⟩] arithmeticFacts0.1.2.1.2.2.2.2.1.2.2

private theorem t111_175 : Pass true q111_175 :=
  linkSlices true q111_175 [⟨q111_173,arithmeticFacts0.1.2.1.2.2.2.2.1.2.1⟩,⟨q111_174,t111_174⟩] arithmeticFacts0.1.2.1.2.2.2.2.2.1.1

private theorem t111_177 : Pass true q111_177 :=
  linkSlices true q111_177 [⟨q111_176,arithmeticFacts0.1.2.1.2.2.2.2.2.1.2⟩,⟨q111_175,t111_175⟩] arithmeticFacts0.1.2.1.2.2.2.2.2.2.1

private theorem t111_180 : Pass true q111_180 :=
  linkSlices true q111_180 [⟨q111_179,arithmeticFacts0.1.2.2.1.1.1.1.1.1⟩] arithmeticFacts0.1.2.2.1.1.1.1.1.2.1

private theorem t111_181 : Pass true q111_181 :=
  linkSlices true q111_181 [⟨q111_180,t111_180⟩] arithmeticFacts0.1.2.2.1.1.1.1.1.2.2

private theorem t111_182 : Pass true q111_182 :=
  linkSlices true q111_182 [⟨q111_164,arithmeticFacts0.1.2.1.2.2.1.2.2.2.2⟩] arithmeticFacts0.1.2.2.1.1.1.1.2.1

private theorem t111_183 : Pass true q111_183 :=
  linkSlices true q111_183 [⟨q111_165,arithmeticFacts0.1.2.1.2.2.2.1.1.1⟩,⟨q111_168,arithmeticFacts0.1.2.1.2.2.2.1.2.1.1⟩,⟨q111_167,t111_167⟩] arithmeticFacts0.1.2.2.1.1.1.1.2.2.1

private theorem t111_184 : Pass true q111_184 :=
  linkSlices true q111_184 [⟨q111_181,t111_181⟩,⟨q111_178,arithmeticFacts0.1.2.1.2.2.2.2.2.2.2⟩,⟨q111_177,t111_177⟩,⟨q111_183,t111_183⟩,⟨q111_182,t111_182⟩] arithmeticFacts0.1.2.2.1.1.1.1.2.2.2

private theorem t111_186 : Pass true q111_186 :=
  linkSlices true q111_186 [⟨q111_161,t111_161⟩,⟨q111_163,arithmeticFacts0.1.2.1.2.2.1.2.2.2.1⟩,⟨q111_162,arithmeticFacts0.1.2.1.2.2.1.2.2.1.2⟩] arithmeticFacts0.1.2.2.1.1.1.2.1.2.1

private theorem t111_187 : Pass true q111_187 :=
  linkSlices true q111_187 [⟨q111_184,t111_184⟩,⟨q111_185,arithmeticFacts0.1.2.2.1.1.1.2.1.1⟩,⟨q111_186,t111_186⟩] arithmeticFacts0.1.2.2.1.1.1.2.1.2.2

private theorem t111_188 : Pass true q111_188 :=
  linkSlices true q111_188 [⟨q111_155,arithmeticFacts0.1.2.1.2.2.1.1.2.1⟩,⟨q111_156,arithmeticFacts0.1.2.1.2.2.1.1.2.2.1⟩] arithmeticFacts0.1.2.2.1.1.1.2.2.1.1

private theorem t111_189 : Pass true q111_189 :=
  linkSlices true q111_189 [⟨q111_105,t111_105⟩,⟨q111_154,arithmeticFacts0.1.2.1.2.2.1.1.1.2.2⟩,⟨q111_153,t111_153⟩,⟨q111_152,t111_152⟩,⟨q111_151,t111_151⟩,⟨q111_150,t111_150⟩] arithmeticFacts0.1.2.2.1.1.1.2.2.1.2

private theorem t111_191 : Pass true q111_191 :=
  linkSlices true q111_191 [⟨q111_190,arithmeticFacts0.1.2.2.1.1.1.2.2.2.1⟩] arithmeticFacts0.1.2.2.1.1.1.2.2.2.2

private theorem t111_195 : Pass true q111_195 :=
  linkSlices true q111_195 [⟨q111_194,arithmeticFacts0.1.2.2.1.1.2.1.1.2.2⟩] arithmeticFacts0.1.2.2.1.1.2.1.2.1.1

private theorem t111_198 : Pass true q111_198 :=
  linkSlices true q111_198 [⟨q111_192,arithmeticFacts0.1.2.2.1.1.2.1.1.1⟩,⟨q111_193,arithmeticFacts0.1.2.2.1.1.2.1.1.2.1⟩] arithmeticFacts0.1.2.2.1.1.2.1.2.2.2

private theorem t111_199 : Pass true q111_199 :=
  linkSlices true q111_199 [⟨q111_195,t111_195⟩] arithmeticFacts0.1.2.2.1.1.2.2.1.1

private theorem t111_200 : Pass true q111_200 :=
  linkSlices true q111_200 [⟨q111_196,arithmeticFacts0.1.2.2.1.1.2.1.2.1.2⟩,⟨q111_197,arithmeticFacts0.1.2.2.1.1.2.1.2.2.1⟩] arithmeticFacts0.1.2.2.1.1.2.2.1.2.1

private theorem t111_203 : Pass true q111_203 :=
  linkSlices true q111_203 [⟨q111_201,arithmeticFacts0.1.2.2.1.1.2.2.1.2.2⟩,⟨q111_202,arithmeticFacts0.1.2.2.1.1.2.2.2.1.1⟩] arithmeticFacts0.1.2.2.1.1.2.2.2.1.2

private theorem t111_205 : Pass true q111_205 :=
  linkSlices true q111_205 [⟨q111_200,t111_200⟩,⟨q111_199,t111_199⟩,⟨q111_198,t111_198⟩] arithmeticFacts0.1.2.2.1.1.2.2.2.2.2

private theorem t111_206 : Pass true q111_206 :=
  linkSlices true q111_206 [⟨q111_203,t111_203⟩,⟨q111_204,arithmeticFacts0.1.2.2.1.1.2.2.2.2.1⟩,⟨q111_205,t111_205⟩] arithmeticFacts0.1.2.2.1.2.1.1.1.1

private theorem t111_208 : Pass true q111_208 :=
  linkSlices true q111_208 [⟨q111_207,arithmeticFacts0.1.2.2.1.2.1.1.1.2.1⟩] arithmeticFacts0.1.2.2.1.2.1.1.1.2.2

private theorem t111_209 : Pass true q111_209 :=
  linkSlices true q111_209 [⟨q111_191,t111_191⟩] arithmeticFacts0.1.2.2.1.2.1.1.2.1

private theorem t111_210 : Pass true q111_210 :=
  linkSlices true q111_210 [⟨q111_208,t111_208⟩] arithmeticFacts0.1.2.2.1.2.1.1.2.2.1

private theorem t111_213 : Pass true q111_213 :=
  linkSlices true q111_213 [⟨q111_211,arithmeticFacts0.1.2.2.1.2.1.1.2.2.2⟩,⟨q111_212,arithmeticFacts0.1.2.2.1.2.1.2.1.1⟩] arithmeticFacts0.1.2.2.1.2.1.2.1.2.1

private theorem t111_215 : Pass true q111_215 :=
  linkSlices true q111_215 [⟨q111_214,arithmeticFacts0.1.2.2.1.2.1.2.1.2.2⟩] arithmeticFacts0.1.2.2.1.2.1.2.2.1.1

private theorem t111_217 : Pass true q111_217 :=
  linkSlices true q111_217 [⟨q111_216,arithmeticFacts0.1.2.2.1.2.1.2.2.1.2⟩] arithmeticFacts0.1.2.2.1.2.1.2.2.2.1

private theorem t111_220 : Pass true q111_220 :=
  linkSlices true q111_220 [⟨q111_218,arithmeticFacts0.1.2.2.1.2.1.2.2.2.2⟩] arithmeticFacts0.1.2.2.1.2.2.1.1.2.1

private theorem t111_221 : Pass true q111_221 :=
  linkSlices true q111_221 [⟨q111_217,t111_217⟩] arithmeticFacts0.1.2.2.1.2.2.1.1.2.2

private theorem t111_223 : Pass true q111_223 :=
  linkSlices true q111_223 [⟨q111_222,arithmeticFacts0.1.2.2.1.2.2.1.2.1.1⟩] arithmeticFacts0.1.2.2.1.2.2.1.2.1.2

private theorem t111_225 : Pass true q111_225 :=
  linkSlices true q111_225 [⟨q111_224,arithmeticFacts0.1.2.2.1.2.2.1.2.2.1⟩] arithmeticFacts0.1.2.2.1.2.2.1.2.2.2

private theorem t111_227 : Pass true q111_227 :=
  linkSlices true q111_227 [⟨q111_225,t111_225⟩] arithmeticFacts0.1.2.2.1.2.2.2.1.2.1

private theorem t111_229 : Pass true q111_229 :=
  linkSlices true q111_229 [⟨q111_226,arithmeticFacts0.1.2.2.1.2.2.2.1.1⟩,⟨q111_228,arithmeticFacts0.1.2.2.1.2.2.2.1.2.2⟩,⟨q111_227,t111_227⟩] arithmeticFacts0.1.2.2.1.2.2.2.2.1.1

private theorem t111_230 : Pass true q111_230 :=
  linkSlices true q111_230 [⟨q111_221,t111_221⟩,⟨q111_220,t111_220⟩,⟨q111_219,arithmeticFacts0.1.2.2.1.2.2.1.1.1⟩] arithmeticFacts0.1.2.2.1.2.2.2.2.1.2

private theorem t111_232 : Pass true q111_232 :=
  linkSlices true q111_232 [⟨q111_223,t111_223⟩,⟨q111_231,arithmeticFacts0.1.2.2.1.2.2.2.2.2.1⟩,⟨q111_230,t111_230⟩,⟨q111_229,t111_229⟩] arithmeticFacts0.1.2.2.1.2.2.2.2.2.2

private theorem t111_234 : Pass true q111_234 :=
  linkSlices true q111_234 [⟨q111_232,t111_232⟩] arithmeticFacts0.1.2.2.2.1.1.1.1.2.1

private theorem t111_235 : Pass true q111_235 :=
  linkSlices true q111_235 [⟨q111_233,arithmeticFacts0.1.2.2.2.1.1.1.1.1⟩] arithmeticFacts0.1.2.2.2.1.1.1.1.2.2

private theorem t111_243 : Pass true q111_243 :=
  linkSlices true q111_243 [⟨q111_241,arithmeticFacts0.1.2.2.2.1.1.2.1.2.2⟩] arithmeticFacts0.1.2.2.2.1.1.2.2.1.2

private theorem t111_245 : Pass true q111_245 :=
  linkSlices true q111_245 [⟨q111_244,arithmeticFacts0.1.2.2.2.1.1.2.2.2.1⟩,⟨q111_243,t111_243⟩,⟨q111_242,arithmeticFacts0.1.2.2.2.1.1.2.2.1.1⟩] arithmeticFacts0.1.2.2.2.1.1.2.2.2.2

private theorem t111_249 : Pass true q111_249 :=
  linkSlices true q111_249 [⟨q111_247,arithmeticFacts0.1.2.2.2.1.2.1.1.2.1⟩,⟨q111_246,arithmeticFacts0.1.2.2.2.1.2.1.1.1⟩,⟨q111_248,arithmeticFacts0.1.2.2.2.1.2.1.1.2.2⟩] arithmeticFacts0.1.2.2.2.1.2.1.2.1.1

private theorem t111_250 : Pass true q111_250 :=
  linkSlices true q111_250 [⟨q111_249,t111_249⟩] arithmeticFacts0.1.2.2.2.1.2.1.2.1.2

private theorem t111_251 : Pass true q111_251 :=
  linkSlices true q111_251 [⟨q111_250,t111_250⟩] arithmeticFacts0.1.2.2.2.1.2.1.2.2.1

private theorem t111_254 : Pass true q111_254 :=
  linkSlices true q111_254 [⟨q111_251,t111_251⟩] arithmeticFacts0.1.2.2.2.1.2.2.1.2.1

private theorem t111_256 : Pass true q111_256 :=
  linkSlices true q111_256 [⟨q111_252,arithmeticFacts0.1.2.2.2.1.2.1.2.2.2⟩,⟨q111_253,arithmeticFacts0.1.2.2.2.1.2.2.1.1⟩] arithmeticFacts0.1.2.2.2.1.2.2.2.1.1

private theorem t111_258 : Pass true q111_258 :=
  linkSlices true q111_258 [⟨q111_256,t111_256⟩,⟨q111_255,arithmeticFacts0.1.2.2.2.1.2.2.1.2.2⟩,⟨q111_254,t111_254⟩] arithmeticFacts0.1.2.2.2.1.2.2.2.2.1

private theorem t111_259 : Pass true q111_259 :=
  linkSlices true q111_259 [⟨q111_245,t111_245⟩] arithmeticFacts0.1.2.2.2.1.2.2.2.2.2

private theorem t111_260 : Pass true q111_260 :=
  linkSlices true q111_260 [⟨q111_239,arithmeticFacts0.1.2.2.2.1.1.2.1.1⟩,⟨q111_240,arithmeticFacts0.1.2.2.2.1.1.2.1.2.1⟩] arithmeticFacts0.1.2.2.2.2.1.1.1.1

private theorem t111_261 : Pass true q111_261 :=
  linkSlices true q111_261 [⟨q111_238,arithmeticFacts0.1.2.2.2.1.1.1.2.2.2⟩] arithmeticFacts0.1.2.2.2.2.1.1.1.2.1

private theorem t111_263 : Pass true q111_263 :=
  linkSlices true q111_263 [⟨q111_261,t111_261⟩,⟨q111_260,t111_260⟩,⟨q111_259,t111_259⟩,⟨q111_258,t111_258⟩,⟨q111_257,arithmeticFacts0.1.2.2.2.1.2.2.2.1.2⟩] arithmeticFacts0.1.2.2.2.2.1.1.2.1.1

private theorem t111_266 : Pass true q111_266 :=
  linkSlices true q111_266 [⟨q111_265,arithmeticFacts0.1.2.2.2.2.1.1.2.2.1⟩,⟨q111_264,arithmeticFacts0.1.2.2.2.2.1.1.2.1.2⟩,⟨q111_263,t111_263⟩,⟨q111_262,arithmeticFacts0.1.2.2.2.2.1.1.1.2.2⟩] arithmeticFacts0.1.2.2.2.2.1.1.2.2.2

private theorem t111_267 : Pass true q111_267 :=
  linkSlices true q111_267 [⟨q111_237,arithmeticFacts0.1.2.2.2.1.1.1.2.2.1⟩,⟨q111_236,arithmeticFacts0.1.2.2.2.1.1.1.2.1⟩,⟨q111_235,t111_235⟩,⟨q111_234,t111_234⟩] arithmeticFacts0.1.2.2.2.2.1.2.1.1

private theorem t111_268 : Pass true q111_268 :=
  linkSlices true q111_268 [⟨q111_215,t111_215⟩] arithmeticFacts0.1.2.2.2.2.1.2.1.2.1

private theorem t111_272 : Pass true q111_272 :=
  linkSlices true q111_272 [⟨q111_270,arithmeticFacts0.1.2.2.2.2.1.2.2.1.1⟩] arithmeticFacts0.1.2.2.2.2.1.2.2.2.1

private theorem t111_273 : Pass true q111_273 :=
  linkSlices true q111_273 [⟨q111_271,arithmeticFacts0.1.2.2.2.2.1.2.2.1.2⟩,⟨q111_272,t111_272⟩] arithmeticFacts0.1.2.2.2.2.1.2.2.2.2

private theorem t111_275 : Pass true q111_275 :=
  linkSlices true q111_275 [⟨q111_274,arithmeticFacts0.1.2.2.2.2.2.1.1.1⟩,⟨q111_273,t111_273⟩] arithmeticFacts0.1.2.2.2.2.2.1.1.2.1

private theorem t111_276 : Pass true q111_276 :=
  linkSlices true q111_276 [⟨q111_275,t111_275⟩] arithmeticFacts0.1.2.2.2.2.2.1.1.2.2

private theorem t111_277 : Pass true q111_277 :=
  linkSlices true q111_277 [⟨q111_276,t111_276⟩] arithmeticFacts0.1.2.2.2.2.2.1.2.1.1

private theorem t111_280 : Pass true q111_280 :=
  linkSlices true q111_280 [⟨q111_278,arithmeticFacts0.1.2.2.2.2.2.1.2.1.2⟩] arithmeticFacts0.1.2.2.2.2.2.1.2.2.2

private theorem t111_281 : Pass true q111_281 :=
  linkSlices true q111_281 [⟨q111_279,arithmeticFacts0.1.2.2.2.2.2.1.2.2.1⟩,⟨q111_280,t111_280⟩] arithmeticFacts0.1.2.2.2.2.2.2.1.1

private theorem t111_285 : Pass true q111_285 :=
  linkSlices true q111_285 [⟨q111_283,arithmeticFacts0.1.2.2.2.2.2.2.1.2.2⟩] arithmeticFacts0.1.2.2.2.2.2.2.2.1.2

private theorem t111_290 : Pass true q111_290 :=
  linkSlices true q111_290 [⟨q111_289,arithmeticFacts0.2.1.1.1.1.1.1.1.2.1⟩,⟨q111_288,arithmeticFacts0.2.1.1.1.1.1.1.1.1⟩,⟨q111_287,arithmeticFacts0.1.2.2.2.2.2.2.2.2.2⟩] arithmeticFacts0.2.1.1.1.1.1.1.1.2.2

private theorem t111_291 : Pass true q111_291 :=
  linkSlices true q111_291 [⟨q111_286,arithmeticFacts0.1.2.2.2.2.2.2.2.2.1⟩,⟨q111_285,t111_285⟩,⟨q111_284,arithmeticFacts0.1.2.2.2.2.2.2.2.1.1⟩] arithmeticFacts0.2.1.1.1.1.1.1.2.1

private theorem t111_293 : Pass true q111_293 :=
  linkSlices true q111_293 [⟨q111_292,arithmeticFacts0.2.1.1.1.1.1.1.2.2.1⟩] arithmeticFacts0.2.1.1.1.1.1.1.2.2.2

private theorem t111_294 : Pass true q111_294 :=
  linkSlices true q111_294 [⟨q111_282,arithmeticFacts0.1.2.2.2.2.2.2.1.2.1⟩,⟨q111_291,t111_291⟩,⟨q111_290,t111_290⟩] arithmeticFacts0.2.1.1.1.1.1.2.1.1

private theorem t111_295 : Pass true q111_295 :=
  linkSlices true q111_295 [⟨q111_293,t111_293⟩] arithmeticFacts0.2.1.1.1.1.1.2.1.2.1

private theorem t111_299 : Pass true q111_299 :=
  linkSlices true q111_299 [⟨q111_298,arithmeticFacts0.2.1.1.1.1.1.2.2.1.2⟩] arithmeticFacts0.2.1.1.1.1.1.2.2.2.1

private theorem t111_300 : Pass true q111_300 :=
  linkSlices true q111_300 [⟨q111_299,t111_299⟩] arithmeticFacts0.2.1.1.1.1.1.2.2.2.2

private theorem t111_301 : Pass true q111_301 :=
  linkSlices true q111_301 [⟨q111_300,t111_300⟩] arithmeticFacts0.2.1.1.1.1.2.1.1.1

private theorem t111_304 : Pass true q111_304 :=
  linkSlices true q111_304 [⟨q111_303,arithmeticFacts0.2.1.1.1.1.2.1.1.2.2⟩] arithmeticFacts0.2.1.1.1.1.2.1.2.1.1

private theorem t111_309 : Pass true q111_309 :=
  linkSlices true q111_309 [⟨q111_305,arithmeticFacts0.2.1.1.1.1.2.1.2.1.2⟩,⟨q111_307,arithmeticFacts0.2.1.1.1.1.2.1.2.2.2⟩,⟨q111_306,arithmeticFacts0.2.1.1.1.1.2.1.2.2.1⟩] arithmeticFacts0.2.1.1.1.1.2.2.1.2.1

private theorem t111_312 : Pass true q111_312 :=
  linkSlices true q111_312 [⟨q111_304,t111_304⟩] arithmeticFacts0.2.1.1.1.1.2.2.2.1.2

private theorem t111_313 : Pass true q111_313 :=
  linkSlices true q111_313 [⟨q111_310,arithmeticFacts0.2.1.1.1.1.2.2.1.2.2⟩,⟨q111_309,t111_309⟩,⟨q111_308,arithmeticFacts0.2.1.1.1.1.2.2.1.1⟩] arithmeticFacts0.2.1.1.1.1.2.2.2.2.1

private theorem t111_314 : Pass true q111_314 :=
  linkSlices true q111_314 [⟨q111_311,arithmeticFacts0.2.1.1.1.1.2.2.2.1.1⟩] arithmeticFacts0.2.1.1.1.1.2.2.2.2.2

private theorem t111_316 : Pass true q111_316 :=
  linkSlices true q111_316 [⟨q111_315,arithmeticFacts0.2.1.1.1.2.1.1.1.1⟩] arithmeticFacts0.2.1.1.1.2.1.1.1.2.1

private theorem t111_319 : Pass true q111_319 :=
  linkSlices true q111_319 [⟨q111_314,t111_314⟩,⟨q111_313,t111_313⟩,⟨q111_312,t111_312⟩] arithmeticFacts0.2.1.1.1.2.1.1.2.2.1

private theorem t111_329 : Pass true q111_329 :=
  linkSlices true q111_329 [⟨q111_328,arithmeticFacts0.2.1.1.1.2.2.1.1.1⟩,⟨q111_327,arithmeticFacts0.2.1.1.1.2.1.2.2.2.2⟩] arithmeticFacts0.2.1.1.1.2.2.1.1.2.1

private theorem t111_330 : Pass true q111_330 :=
  linkSlices true q111_330 [⟨q111_326,arithmeticFacts0.2.1.1.1.2.1.2.2.2.1⟩,⟨q111_325,arithmeticFacts0.2.1.1.1.2.1.2.2.1.2⟩,⟨q111_324,arithmeticFacts0.2.1.1.1.2.1.2.2.1.1⟩,⟨q111_323,arithmeticFacts0.2.1.1.1.2.1.2.1.2.2⟩,⟨q111_322,arithmeticFacts0.2.1.1.1.2.1.2.1.2.1⟩,⟨q111_321,arithmeticFacts0.2.1.1.1.2.1.2.1.1⟩,⟨q111_320,arithmeticFacts0.2.1.1.1.2.1.1.2.2.2⟩] arithmeticFacts0.2.1.1.1.2.2.1.1.2.2

private theorem t111_337 : Pass true q111_337 :=
  linkSlices true q111_337 [⟨q111_336,arithmeticFacts0.2.1.1.1.2.2.2.1.2.1⟩,⟨q111_335,arithmeticFacts0.2.1.1.1.2.2.2.1.1⟩,⟨q111_334,arithmeticFacts0.2.1.1.1.2.2.1.2.2.2⟩] arithmeticFacts0.2.1.1.1.2.2.2.1.2.2

private theorem t111_338 : Pass true q111_338 :=
  linkSlices true q111_338 [⟨q111_333,arithmeticFacts0.2.1.1.1.2.2.1.2.2.1⟩,⟨q111_332,arithmeticFacts0.2.1.1.1.2.2.1.2.1.2⟩,⟨q111_337,t111_337⟩] arithmeticFacts0.2.1.1.1.2.2.2.2.1.1

private theorem t111_344 : Pass true q111_344 :=
  linkSlices true q111_344 [⟨q111_343,arithmeticFacts0.2.1.1.2.1.1.1.1.2.1⟩,⟨q111_342,arithmeticFacts0.2.1.1.2.1.1.1.1.1⟩,⟨q111_341,arithmeticFacts0.2.1.1.1.2.2.2.2.2.2⟩,⟨q111_340,arithmeticFacts0.2.1.1.1.2.2.2.2.2.1⟩,⟨q111_339,arithmeticFacts0.2.1.1.1.2.2.2.2.1.2⟩,⟨q111_338,t111_338⟩] arithmeticFacts0.2.1.1.2.1.1.1.1.2.2

private theorem t111_345 : Pass true q111_345 :=
  linkSlices true q111_345 [⟨q111_329,t111_329⟩,⟨q111_331,arithmeticFacts0.2.1.1.1.2.2.1.2.1.1⟩,⟨q111_330,t111_330⟩] arithmeticFacts0.2.1.1.2.1.1.1.2.1

private theorem t111_350 : Pass true q111_350 :=
  linkSlices true q111_350 [⟨q111_347,arithmeticFacts0.2.1.1.2.1.1.1.2.2.2⟩,⟨q111_349,arithmeticFacts0.2.1.1.2.1.1.2.1.2.1⟩,⟨q111_348,arithmeticFacts0.2.1.1.2.1.1.2.1.1⟩] arithmeticFacts0.2.1.1.2.1.1.2.1.2.2

private theorem t111_351 : Pass true q111_351 :=
  linkSlices true q111_351 [⟨q111_350,t111_350⟩] arithmeticFacts0.2.1.1.2.1.1.2.2.1.1

private theorem t111_352 : Pass true q111_352 :=
  linkSlices true q111_352 [⟨q111_351,t111_351⟩] arithmeticFacts0.2.1.1.2.1.1.2.2.1.2

private theorem t111_353 : Pass true q111_353 :=
  linkSlices true q111_353 [⟨q111_352,t111_352⟩] arithmeticFacts0.2.1.1.2.1.1.2.2.2.1

private theorem t111_354 : Pass true q111_354 :=
  linkSlices true q111_354 [⟨q111_346,arithmeticFacts0.2.1.1.2.1.1.1.2.2.1⟩] arithmeticFacts0.2.1.1.2.1.1.2.2.2.2

private theorem t111_355 : Pass true q111_355 :=
  linkSlices true q111_355 [⟨q111_345,t111_345⟩,⟨q111_344,t111_344⟩] arithmeticFacts0.2.1.1.2.1.2.1.1.1

private theorem t111_359 : Pass true q111_359 :=
  linkSlices true q111_359 [⟨q111_358,arithmeticFacts0.2.1.1.2.1.2.1.2.1.1⟩] arithmeticFacts0.2.1.1.2.1.2.1.2.1.2

private theorem t111_360 : Pass true q111_360 :=
  linkSlices true q111_360 [⟨q111_357,arithmeticFacts0.2.1.1.2.1.2.1.1.2.2⟩] arithmeticFacts0.2.1.1.2.1.2.1.2.2.1

private theorem t111_361 : Pass true q111_361 :=
  linkSlices true q111_361 [⟨q111_356,arithmeticFacts0.2.1.1.2.1.2.1.1.2.1⟩] arithmeticFacts0.2.1.1.2.1.2.1.2.2.2

private theorem t111_364 : Pass true q111_364 :=
  linkSlices true q111_364 [⟨q111_363,arithmeticFacts0.2.1.1.2.1.2.2.1.2.1⟩,⟨q111_362,arithmeticFacts0.2.1.1.2.1.2.2.1.1⟩] arithmeticFacts0.2.1.1.2.1.2.2.1.2.2

private theorem t111_367 : Pass true q111_367 :=
  linkSlices true q111_367 [⟨q111_361,t111_361⟩,⟨q111_360,t111_360⟩,⟨q111_359,t111_359⟩] arithmeticFacts0.2.1.1.2.1.2.2.2.2.1

private theorem t111_368 : Pass true q111_368 :=
  linkSlices true q111_368 [⟨q111_364,t111_364⟩] arithmeticFacts0.2.1.1.2.1.2.2.2.2.2

private theorem t111_369 : Pass true q111_369 :=
  linkSlices true q111_369 [⟨q111_368,t111_368⟩,⟨q111_367,t111_367⟩,⟨q111_366,arithmeticFacts0.2.1.1.2.1.2.2.2.1.2⟩,⟨q111_365,arithmeticFacts0.2.1.1.2.1.2.2.2.1.1⟩] arithmeticFacts0.2.1.1.2.2.1.1.1.1

private theorem t111_370 : Pass true q111_370 :=
  linkSlices true q111_370 [⟨q111_302,arithmeticFacts0.2.1.1.1.1.2.1.1.2.1⟩,⟨q111_301,t111_301⟩] arithmeticFacts0.2.1.1.2.2.1.1.1.2.1

private theorem t111_371 : Pass true q111_371 :=
  linkSlices true q111_371 [⟨q111_319,t111_319⟩,⟨q111_318,arithmeticFacts0.2.1.1.1.2.1.1.2.1⟩,⟨q111_317,arithmeticFacts0.2.1.1.1.2.1.1.1.2.2⟩,⟨q111_316,t111_316⟩] arithmeticFacts0.2.1.1.2.2.1.1.1.2.2

private theorem t111_372 : Pass true q111_372 :=
  linkSlices true q111_372 [⟨q111_355,t111_355⟩,⟨q111_354,t111_354⟩,⟨q111_353,t111_353⟩] arithmeticFacts0.2.1.1.2.2.1.1.2.1

private theorem t111_375 : Pass true q111_375 :=
  linkSlices true q111_375 [⟨q111_297,arithmeticFacts0.2.1.1.1.1.1.2.2.1.1⟩] arithmeticFacts0.2.1.1.2.2.1.2.1.1

private theorem t111_383 : Pass true q111_383 :=
  linkSlices true q111_383 [⟨q111_380,arithmeticFacts0.2.1.1.2.2.1.2.2.2.1⟩,⟨q111_381,arithmeticFacts0.2.1.1.2.2.1.2.2.2.2⟩] arithmeticFacts0.2.1.1.2.2.2.1.1.2.1

private theorem t111_384 : Pass true q111_384 :=
  linkSlices true q111_384 [⟨q111_379,arithmeticFacts0.2.1.1.2.2.1.2.2.1.2⟩] arithmeticFacts0.2.1.1.2.2.2.1.1.2.2

private theorem t111_386 : Pass true q111_386 :=
  linkSlices true q111_386 [⟨q111_385,arithmeticFacts0.2.1.1.2.2.2.1.2.1.1⟩] arithmeticFacts0.2.1.1.2.2.2.1.2.1.2

private theorem t111_387 : Pass true q111_387 :=
  linkSlices true q111_387 [⟨q111_386,t111_386⟩] arithmeticFacts0.2.1.1.2.2.2.1.2.2.1

private theorem t111_390 : Pass true q111_390 :=
  linkSlices true q111_390 [⟨q111_388,arithmeticFacts0.2.1.1.2.2.2.1.2.2.2⟩] arithmeticFacts0.2.1.1.2.2.2.2.1.2.1

private theorem t111_391 : Pass true q111_391 :=
  linkSlices true q111_391 [⟨q111_389,arithmeticFacts0.2.1.1.2.2.2.2.1.1⟩] arithmeticFacts0.2.1.1.2.2.2.2.1.2.2

private theorem t111_394 : Pass true q111_394 :=
  linkSlices true q111_394 [⟨q111_393,arithmeticFacts0.2.1.1.2.2.2.2.2.1.2⟩] arithmeticFacts0.2.1.1.2.2.2.2.2.2.1

private theorem t111_395 : Pass true q111_395 :=
  linkSlices true q111_395 [⟨q111_394,t111_394⟩] arithmeticFacts0.2.1.1.2.2.2.2.2.2.2

private theorem t111_396 : Pass true q111_396 :=
  linkSlices true q111_396 [⟨q111_395,t111_395⟩] arithmeticFacts0.2.1.2.1.1.1.1.1.1

private theorem t111_397 : Pass true q111_397 :=
  linkSlices true q111_397 [⟨q111_392,arithmeticFacts0.2.1.1.2.2.2.2.2.1.1⟩,⟨q111_391,t111_391⟩,⟨q111_390,t111_390⟩] arithmeticFacts0.2.1.2.1.1.1.1.1.2.1

private theorem t111_398 : Pass true q111_398 :=
  linkSlices true q111_398 [⟨q111_397,t111_397⟩,⟨q111_396,t111_396⟩] arithmeticFacts0.2.1.2.1.1.1.1.1.2.2

private theorem t111_402 : Pass true q111_402 :=
  linkSlices true q111_402 [⟨q111_401,arithmeticFacts0.2.1.2.1.1.1.1.2.2.2⟩,⟨q111_400,arithmeticFacts0.2.1.2.1.1.1.1.2.2.1⟩,⟨q111_399,arithmeticFacts0.2.1.2.1.1.1.1.2.1⟩,⟨q111_398,t111_398⟩] arithmeticFacts0.2.1.2.1.1.1.2.1.1

private theorem t111_408 : Pass true q111_408 :=
  linkSlices true q111_408 [⟨q111_384,t111_384⟩,⟨q111_383,t111_383⟩,⟨q111_382,arithmeticFacts0.2.1.1.2.2.2.1.1.1⟩] arithmeticFacts0.2.1.2.1.1.1.2.2.2.2

private theorem t111_409 : Pass true q111_409 :=
  linkSlices true q111_409 [⟨q111_387,t111_387⟩] arithmeticFacts0.2.1.2.1.1.2.1.1.1

private theorem t111_410 : Pass true q111_410 :=
  linkSlices true q111_410 [⟨q111_407,arithmeticFacts0.2.1.2.1.1.1.2.2.2.1⟩,⟨q111_406,arithmeticFacts0.2.1.2.1.1.1.2.2.1.2⟩,⟨q111_405,arithmeticFacts0.2.1.2.1.1.1.2.2.1.1⟩] arithmeticFacts0.2.1.2.1.1.2.1.1.2.1

private theorem t111_411 : Pass true q111_411 :=
  linkSlices true q111_411 [⟨q111_378,arithmeticFacts0.2.1.1.2.2.1.2.2.1.1⟩] arithmeticFacts0.2.1.2.1.1.2.1.1.2.2

private theorem t111_413 : Pass true q111_413 :=
  linkSlices true q111_413 [⟨q111_404,arithmeticFacts0.2.1.2.1.1.1.2.1.2.2⟩,⟨q111_403,arithmeticFacts0.2.1.2.1.1.1.2.1.2.1⟩,⟨q111_402,t111_402⟩,⟨q111_411,t111_411⟩,⟨q111_410,t111_410⟩,⟨q111_409,t111_409⟩,⟨q111_408,t111_408⟩] arithmeticFacts0.2.1.2.1.1.2.1.2.1.2

private theorem t111_414 : Pass true q111_414 :=
  linkSlices true q111_414 [⟨q111_412,arithmeticFacts0.2.1.2.1.1.2.1.2.1.1⟩] arithmeticFacts0.2.1.2.1.1.2.1.2.2.1

private theorem t111_417 : Pass true q111_417 :=
  linkSlices true q111_417 [⟨q111_415,arithmeticFacts0.2.1.2.1.1.2.1.2.2.2⟩] arithmeticFacts0.2.1.2.1.1.2.2.1.2.1

private theorem t111_418 : Pass true q111_418 :=
  linkSlices true q111_418 [⟨q111_416,arithmeticFacts0.2.1.2.1.1.2.2.1.1⟩] arithmeticFacts0.2.1.2.1.1.2.2.1.2.2

private theorem t111_420 : Pass true q111_420 :=
  linkSlices true q111_420 [⟨q111_418,t111_418⟩,⟨q111_417,t111_417⟩] arithmeticFacts0.2.1.2.1.1.2.2.2.1.2

private theorem t111_424 : Pass true q111_424 :=
  linkSlices true q111_424 [⟨q111_423,arithmeticFacts0.2.1.2.1.2.1.1.1.1⟩] arithmeticFacts0.2.1.2.1.2.1.1.1.2.1

private theorem t111_425 : Pass true q111_425 :=
  linkSlices true q111_425 [⟨q111_424,t111_424⟩] arithmeticFacts0.2.1.2.1.2.1.1.1.2.2

private theorem t111_426 : Pass true q111_426 :=
  linkSlices true q111_426 [⟨q111_422,arithmeticFacts0.2.1.2.1.1.2.2.2.2.2⟩,⟨q111_425,t111_425⟩] arithmeticFacts0.2.1.2.1.2.1.1.2.1

private theorem t111_430 : Pass true q111_430 :=
  linkSlices true q111_430 [⟨q111_429,arithmeticFacts0.2.1.2.1.2.1.2.1.1⟩,⟨q111_428,arithmeticFacts0.2.1.2.1.2.1.1.2.2.2⟩] arithmeticFacts0.2.1.2.1.2.1.2.1.2.1

private theorem t111_431 : Pass true q111_431 :=
  linkSlices true q111_431 [⟨q111_427,arithmeticFacts0.2.1.2.1.2.1.1.2.2.1⟩,⟨q111_426,t111_426⟩] arithmeticFacts0.2.1.2.1.2.1.2.1.2.2

private theorem t111_432 : Pass true q111_432 :=
  linkSlices true q111_432 [⟨q111_431,t111_431⟩,⟨q111_430,t111_430⟩] arithmeticFacts0.2.1.2.1.2.1.2.2.1.1

private theorem t111_433 : Pass true q111_433 :=
  linkSlices true q111_433 [⟨q111_421,arithmeticFacts0.2.1.2.1.1.2.2.2.2.1⟩,⟨q111_420,t111_420⟩,⟨q111_419,arithmeticFacts0.2.1.2.1.1.2.2.2.1.1⟩] arithmeticFacts0.2.1.2.1.2.1.2.2.1.2

private theorem t111_438 : Pass true q111_438 :=
  linkSlices true q111_438 [⟨q111_437,arithmeticFacts0.2.1.2.1.2.2.1.1.2.1⟩] arithmeticFacts0.2.1.2.1.2.2.1.1.2.2

private theorem t111_439 : Pass true q111_439 :=
  linkSlices true q111_439 [⟨q111_296,arithmeticFacts0.2.1.1.1.1.1.2.1.2.2⟩,⟨q111_295,t111_295⟩,⟨q111_294,t111_294⟩] arithmeticFacts0.2.1.2.1.2.2.1.2.1.1

private theorem t111_440 : Pass true q111_440 :=
  linkSlices true q111_440 [⟨q111_414,t111_414⟩,⟨q111_413,t111_413⟩] arithmeticFacts0.2.1.2.1.2.2.1.2.1.2

private theorem t111_441 : Pass true q111_441 :=
  linkSlices true q111_441 [⟨q111_377,arithmeticFacts0.2.1.1.2.2.1.2.1.2.2⟩,⟨q111_376,arithmeticFacts0.2.1.1.2.2.1.2.1.2.1⟩,⟨q111_375,t111_375⟩,⟨q111_374,arithmeticFacts0.2.1.1.2.2.1.1.2.2.2⟩,⟨q111_373,arithmeticFacts0.2.1.1.2.2.1.1.2.2.1⟩,⟨q111_372,t111_372⟩,⟨q111_371,t111_371⟩,⟨q111_370,t111_370⟩,⟨q111_369,t111_369⟩] arithmeticFacts0.2.1.2.1.2.2.1.2.2.1

private theorem t111_442 : Pass true q111_442 :=
  linkSlices true q111_442 [⟨q111_435,arithmeticFacts0.2.1.2.1.2.1.2.2.2.2⟩,⟨q111_434,arithmeticFacts0.2.1.2.1.2.1.2.2.2.1⟩,⟨q111_433,t111_433⟩,⟨q111_432,t111_432⟩] arithmeticFacts0.2.1.2.1.2.2.1.2.2.2

private theorem t111_445 : Pass true q111_445 :=
  linkSlices true q111_445 [⟨q111_444,arithmeticFacts0.2.1.2.1.2.2.2.1.2.1⟩,⟨q111_443,arithmeticFacts0.2.1.2.1.2.2.2.1.1⟩] arithmeticFacts0.2.1.2.1.2.2.2.1.2.2

private theorem t111_447 : Pass true q111_447 :=
  linkSlices true q111_447 [⟨q111_446,arithmeticFacts0.2.1.2.1.2.2.2.2.1.1⟩] arithmeticFacts0.2.1.2.1.2.2.2.2.1.2

private theorem t111_449 : Pass true q111_449 :=
  linkSlices true q111_449 [⟨q111_445,t111_445⟩,⟨q111_447,t111_447⟩] arithmeticFacts0.2.1.2.1.2.2.2.2.2.2

private theorem t111_450 : Pass true q111_450 :=
  linkSlices true q111_450 [⟨q111_448,arithmeticFacts0.2.1.2.1.2.2.2.2.2.1⟩] arithmeticFacts0.2.1.2.2.1.1.1.1.1

private theorem t111_451 : Pass true q111_451 :=
  linkSlices true q111_451 [⟨q111_450,t111_450⟩,⟨q111_449,t111_449⟩] arithmeticFacts0.2.1.2.2.1.1.1.1.2.1

private theorem t111_454 : Pass true q111_454 :=
  linkSlices true q111_454 [⟨q111_452,arithmeticFacts0.2.1.2.2.1.1.1.1.2.2⟩] arithmeticFacts0.2.1.2.2.1.1.1.2.2.1

private theorem t111_455 : Pass true q111_455 :=
  linkSlices true q111_455 [⟨q111_454,t111_454⟩,⟨q111_453,arithmeticFacts0.2.1.2.2.1.1.1.2.1⟩] arithmeticFacts0.2.1.2.2.1.1.1.2.2.2

private theorem t111_458 : Pass true q111_458 :=
  linkSlices true q111_458 [⟨q111_456,arithmeticFacts0.2.1.2.2.1.1.2.1.1⟩,⟨q111_455,t111_455⟩] arithmeticFacts0.2.1.2.2.1.1.2.1.2.2

private theorem t111_461 : Pass true q111_461 :=
  linkSlices true q111_461 [⟨q111_459,arithmeticFacts0.2.1.2.2.1.1.2.2.1.1⟩] arithmeticFacts0.2.1.2.2.1.1.2.2.2.1

private theorem t111_462 : Pass true q111_462 :=
  linkSlices true q111_462 [⟨q111_461,t111_461⟩,⟨q111_460,arithmeticFacts0.2.1.2.2.1.1.2.2.1.2⟩] arithmeticFacts0.2.1.2.2.1.1.2.2.2.2

private theorem t111_465 : Pass true q111_465 :=
  linkSlices true q111_465 [⟨q111_464,arithmeticFacts0.2.1.2.2.1.2.1.1.2.1⟩] arithmeticFacts0.2.1.2.2.1.2.1.1.2.2

private theorem t111_472 : Pass true q111_472 :=
  linkSlices true q111_472 [⟨q111_471,arithmeticFacts0.2.1.2.2.1.2.2.1.2.1⟩] arithmeticFacts0.2.1.2.2.1.2.2.1.2.2

private theorem t111_473 : Pass true q111_473 :=
  linkSlices true q111_473 [⟨q111_469,arithmeticFacts0.2.1.2.2.1.2.1.2.2.2⟩] arithmeticFacts0.2.1.2.2.1.2.2.2.1.1

private theorem t111_475 : Pass true q111_475 :=
  linkSlices true q111_475 [⟨q111_470,arithmeticFacts0.2.1.2.2.1.2.2.1.1⟩] arithmeticFacts0.2.1.2.2.1.2.2.2.2.1

private theorem t111_476 : Pass true q111_476 :=
  linkSlices true q111_476 [⟨q111_465,t111_465⟩,⟨q111_467,arithmeticFacts0.2.1.2.2.1.2.1.2.1.2⟩,⟨q111_466,arithmeticFacts0.2.1.2.2.1.2.1.2.1.1⟩] arithmeticFacts0.2.1.2.2.1.2.2.2.2.2

private theorem t111_477 : Pass true q111_477 :=
  linkSlices true q111_477 [⟨q111_468,arithmeticFacts0.2.1.2.2.1.2.1.2.2.1⟩] arithmeticFacts0.2.1.2.2.2.1.1.1.1

private theorem t111_478 : Pass true q111_478 :=
  linkSlices true q111_478 [⟨q111_463,arithmeticFacts0.2.1.2.2.1.2.1.1.1⟩,⟨q111_462,t111_462⟩] arithmeticFacts0.2.1.2.2.2.1.1.1.2.1

private theorem t111_479 : Pass true q111_479 :=
  linkSlices true q111_479 [⟨q111_477,t111_477⟩,⟨q111_476,t111_476⟩,⟨q111_475,t111_475⟩,⟨q111_474,arithmeticFacts0.2.1.2.2.1.2.2.2.1.2⟩,⟨q111_473,t111_473⟩,⟨q111_472,t111_472⟩] arithmeticFacts0.2.1.2.2.2.1.1.1.2.2

private theorem t111_480 : Pass true q111_480 :=
  linkSlices true q111_480 [⟨q111_479,t111_479⟩,⟨q111_478,t111_478⟩] arithmeticFacts0.2.1.2.2.2.1.1.2.1

private theorem t111_483 : Pass true q111_483 :=
  linkSlices true q111_483 [⟨q111_482,arithmeticFacts0.2.1.2.2.2.1.1.2.2.2⟩] arithmeticFacts0.2.1.2.2.2.1.2.1.1

private theorem t111_487 : Pass true q111_487 :=
  linkSlices true q111_487 [⟨q111_486,arithmeticFacts0.2.1.2.2.2.1.2.2.1.1⟩] arithmeticFacts0.2.1.2.2.2.1.2.2.1.2

private theorem t111_488 : Pass true q111_488 :=
  linkSlices true q111_488 [⟨q111_485,arithmeticFacts0.2.1.2.2.2.1.2.1.2.2⟩] arithmeticFacts0.2.1.2.2.2.1.2.2.2.1

private theorem t111_492 : Pass true q111_492 :=
  linkSlices true q111_492 [⟨q111_481,arithmeticFacts0.2.1.2.2.2.1.1.2.2.1⟩] arithmeticFacts0.2.1.2.2.2.2.1.1.2.2

private theorem t111_494 : Pass true q111_494 :=
  linkSlices true q111_494 [⟨q111_484,arithmeticFacts0.2.1.2.2.2.1.2.1.2.1⟩,⟨q111_483,t111_483⟩,⟨q111_493,arithmeticFacts0.2.1.2.2.2.2.1.2.1.1⟩,⟨q111_492,t111_492⟩,⟨q111_491,arithmeticFacts0.2.1.2.2.2.2.1.1.2.1⟩,⟨q111_490,arithmeticFacts0.2.1.2.2.2.2.1.1.1⟩,⟨q111_489,arithmeticFacts0.2.1.2.2.2.1.2.2.2.2⟩,⟨q111_488,t111_488⟩,⟨q111_487,t111_487⟩] arithmeticFacts0.2.1.2.2.2.2.1.2.1.2

private theorem t111_497 : Pass true q111_497 :=
  linkSlices true q111_497 [⟨q111_496,arithmeticFacts0.2.1.2.2.2.2.1.2.2.2⟩] arithmeticFacts0.2.1.2.2.2.2.2.1.1

private theorem t111_499 : Pass true q111_499 :=
  linkSlices true q111_499 [⟨q111_497,t111_497⟩] arithmeticFacts0.2.1.2.2.2.2.2.1.2.2

private theorem t111_500 : Pass true q111_500 :=
  linkSlices true q111_500 [⟨q111_498,arithmeticFacts0.2.1.2.2.2.2.2.1.2.1⟩] arithmeticFacts0.2.1.2.2.2.2.2.2.1.1

private theorem t111_501 : Pass true q111_501 :=
  linkSlices true q111_501 [⟨q111_500,t111_500⟩,⟨q111_499,t111_499⟩] arithmeticFacts0.2.1.2.2.2.2.2.2.1.2

private theorem t111_502 : Pass true q111_502 :=
  linkSlices true q111_502 [⟨q111_495,arithmeticFacts0.2.1.2.2.2.2.1.2.2.1⟩,⟨q111_501,t111_501⟩] arithmeticFacts0.2.1.2.2.2.2.2.2.2.1

private theorem t111_504 : Pass true q111_504 :=
  linkSlices true q111_504 [⟨q111_502,t111_502⟩] arithmeticFacts0.2.2.1.1.1.1.1.1.1

private theorem t111_505 : Pass true q111_505 :=
  linkSlices true q111_505 [⟨q111_503,arithmeticFacts0.2.1.2.2.2.2.2.2.2.2⟩] arithmeticFacts0.2.2.1.1.1.1.1.1.2.1

private theorem t111_506 : Pass true q111_506 :=
  linkSlices true q111_506 [⟨q111_436,arithmeticFacts0.2.1.2.1.2.2.1.1.1⟩,⟨q111_442,t111_442⟩,⟨q111_441,t111_441⟩,⟨q111_440,t111_440⟩,⟨q111_439,t111_439⟩,⟨q111_438,t111_438⟩] arithmeticFacts0.2.2.1.1.1.1.1.1.2.2

private theorem t111_507 : Pass true q111_507 :=
  linkSlices true q111_507 [⟨q111_451,t111_451⟩] arithmeticFacts0.2.2.1.1.1.1.1.2.1

private theorem t111_508 : Pass true q111_508 :=
  linkSlices true q111_508 [⟨q111_505,t111_505⟩,⟨q111_504,t111_504⟩] arithmeticFacts0.2.2.1.1.1.1.1.2.2.1

private theorem t111_509 : Pass true q111_509 :=
  linkSlices true q111_509 [⟨q111_458,t111_458⟩,⟨q111_457,arithmeticFacts0.2.1.2.2.1.1.2.1.2.1⟩,⟨q111_480,t111_480⟩] arithmeticFacts0.2.2.1.1.1.1.1.2.2.2

private theorem t111_512 : Pass true q111_512 :=
  linkSlices true q111_512 [⟨q111_511,arithmeticFacts0.2.2.1.1.1.1.2.1.2.1⟩] arithmeticFacts0.2.2.1.1.1.1.2.1.2.2

private theorem t111_513 : Pass true q111_513 :=
  linkSlices true q111_513 [⟨q111_510,arithmeticFacts0.2.2.1.1.1.1.2.1.1⟩] arithmeticFacts0.2.2.1.1.1.1.2.2.1.1

private theorem t111_516 : Pass true q111_516 :=
  linkSlices true q111_516 [⟨q111_515,arithmeticFacts0.2.2.1.1.1.1.2.2.2.1⟩] arithmeticFacts0.2.2.1.1.1.1.2.2.2.2

private theorem t111_518 : Pass true q111_518 :=
  linkSlices true q111_518 [⟨q111_517,arithmeticFacts0.2.2.1.1.1.2.1.1.1⟩] arithmeticFacts0.2.2.1.1.1.2.1.1.2.1

private theorem t111_521 : Pass true q111_521 :=
  linkSlices true q111_521 [⟨q111_519,arithmeticFacts0.2.2.1.1.1.2.1.1.2.2⟩,⟨q111_520,arithmeticFacts0.2.2.1.1.1.2.1.2.1.1⟩] arithmeticFacts0.2.2.1.1.1.2.1.2.1.2

private theorem t111_522 : Pass true q111_522 :=
  linkSlices true q111_522 [⟨q111_516,t111_516⟩] arithmeticFacts0.2.2.1.1.1.2.1.2.2.1

private theorem t111_524 : Pass true q111_524 :=
  linkSlices true q111_524 [⟨q111_523,arithmeticFacts0.2.2.1.1.1.2.1.2.2.2⟩] arithmeticFacts0.2.2.1.1.1.2.2.1.1

private theorem t111_525 : Pass true q111_525 :=
  linkSlices true q111_525 [⟨q111_524,t111_524⟩] arithmeticFacts0.2.2.1.1.1.2.2.1.2.1

private theorem t111_529 : Pass true q111_529 :=
  linkSlices true q111_529 [⟨q111_526,arithmeticFacts0.2.2.1.1.1.2.2.1.2.2⟩] arithmeticFacts0.2.2.1.1.1.2.2.2.2.1

private theorem t111_530 : Pass true q111_530 :=
  linkSlices true q111_530 [⟨q111_528,arithmeticFacts0.2.2.1.1.1.2.2.2.1.2⟩,⟨q111_527,arithmeticFacts0.2.2.1.1.1.2.2.2.1.1⟩] arithmeticFacts0.2.2.1.1.1.2.2.2.2.2

private theorem t111_531 : Pass true q111_531 :=
  linkSlices true q111_531 [⟨q111_530,t111_530⟩,⟨q111_529,t111_529⟩] arithmeticFacts0.2.2.1.1.2.1.1.1.1

private theorem t111_532 : Pass true q111_532 :=
  linkSlices true q111_532 [⟨q111_531,t111_531⟩] arithmeticFacts0.2.2.1.1.2.1.1.1.2.1

private theorem t111_533 : Pass true q111_533 :=
  linkSlices true q111_533 [⟨q111_514,arithmeticFacts0.2.2.1.1.1.1.2.2.1.2⟩,⟨q111_513,t111_513⟩,⟨q111_512,t111_512⟩] arithmeticFacts0.2.2.1.1.2.1.1.1.2.2

private theorem t111_534 : Pass true q111_534 :=
  linkSlices true q111_534 [⟨q111_518,t111_518⟩,⟨q111_522,t111_522⟩,⟨q111_521,t111_521⟩] arithmeticFacts0.2.2.1.1.2.1.1.2.1

private theorem t111_536 : Pass true q111_536 :=
  linkSlices true q111_536 [⟨q111_525,t111_525⟩,⟨q111_532,t111_532⟩,⟨q111_534,t111_534⟩,⟨q111_533,t111_533⟩] arithmeticFacts0.2.2.1.1.2.1.1.2.2.2

private theorem t111_540 : Pass true q111_540 :=
  linkSlices true q111_540 [⟨q111_535,arithmeticFacts0.2.2.1.1.2.1.1.2.2.1⟩,⟨q111_536,t111_536⟩] arithmeticFacts0.2.2.1.1.2.1.2.2.1.1

private theorem t111_541 : Pass true q111_541 :=
  linkSlices true q111_541 [⟨q111_281,t111_281⟩,⟨q111_494,t111_494⟩,⟨q111_509,t111_509⟩,⟨q111_508,t111_508⟩,⟨q111_507,t111_507⟩,⟨q111_506,t111_506⟩] arithmeticFacts0.2.2.1.1.2.1.2.2.1.2

private theorem t111_542 : Pass true q111_542 :=
  linkSlices true q111_542 [⟨q111_277,t111_277⟩,⟨q111_537,arithmeticFacts0.2.2.1.1.2.1.2.1.1⟩,⟨q111_539,arithmeticFacts0.2.2.1.1.2.1.2.1.2.2⟩,⟨q111_538,arithmeticFacts0.2.2.1.1.2.1.2.1.2.1⟩,⟨q111_541,t111_541⟩,⟨q111_540,t111_540⟩] arithmeticFacts0.2.2.1.1.2.1.2.2.2.1

private theorem t111_543 : Pass true q111_543 :=
  linkSlices true q111_543 [⟨q111_542,t111_542⟩] arithmeticFacts0.2.2.1.1.2.1.2.2.2.2

private theorem t111_544 : Pass true q111_544 :=
  linkSlices true q111_544 [⟨q111_269,arithmeticFacts0.1.2.2.2.2.1.2.1.2.2⟩,⟨q111_268,t111_268⟩,⟨q111_267,t111_267⟩,⟨q111_266,t111_266⟩] arithmeticFacts0.2.2.1.1.2.2.1.1.1

private theorem t111_546 : Pass true q111_546 :=
  linkSlices true q111_546 [⟨q111_545,arithmeticFacts0.2.2.1.1.2.2.1.1.2.1⟩] arithmeticFacts0.2.2.1.1.2.2.1.1.2.2

private theorem t111_548 : Pass true q111_548 :=
  linkSlices true q111_548 [⟨q111_547,arithmeticFacts0.2.2.1.1.2.2.1.2.1.1⟩] arithmeticFacts0.2.2.1.1.2.2.1.2.1.2

private theorem t111_549 : Pass true q111_549 :=
  linkSlices true q111_549 [⟨q111_548,t111_548⟩] arithmeticFacts0.2.2.1.1.2.2.1.2.2.1

private theorem t111_550 : Pass true q111_550 :=
  linkSlices true q111_550 [⟨q111_546,t111_546⟩] arithmeticFacts0.2.2.1.1.2.2.1.2.2.2

private theorem t111_552 : Pass true q111_552 :=
  linkSlices true q111_552 [⟨q111_551,arithmeticFacts0.2.2.1.1.2.2.2.1.1⟩] arithmeticFacts0.2.2.1.1.2.2.2.1.2.1

private theorem t111_554 : Pass true q111_554 :=
  linkSlices true q111_554 [⟨q111_552,t111_552⟩] arithmeticFacts0.2.2.1.1.2.2.2.2.1.1

private theorem t111_555 : Pass true q111_555 :=
  linkSlices true q111_555 [⟨q111_554,t111_554⟩,⟨q111_553,arithmeticFacts0.2.2.1.1.2.2.2.1.2.2⟩] arithmeticFacts0.2.2.1.1.2.2.2.2.1.2

private theorem t111_559 : Pass true q111_559 :=
  linkSlices true q111_559 [⟨q111_556,arithmeticFacts0.2.2.1.1.2.2.2.2.2.1⟩,⟨q111_558,arithmeticFacts0.2.2.1.2.1.1.1.1.1⟩,⟨q111_557,arithmeticFacts0.2.2.1.1.2.2.2.2.2.2⟩] arithmeticFacts0.2.2.1.2.1.1.1.1.2.1

private theorem t111_561 : Pass true q111_561 :=
  linkSlices true q111_561 [⟨q111_559,t111_559⟩,⟨q111_560,arithmeticFacts0.2.2.1.2.1.1.1.1.2.2⟩] arithmeticFacts0.2.2.1.2.1.1.1.2.1

private theorem t111_565 : Pass true q111_565 :=
  linkSlices true q111_565 [⟨q111_564,arithmeticFacts0.2.2.1.2.1.1.2.1.1⟩,⟨q111_563,arithmeticFacts0.2.2.1.2.1.1.1.2.2.2⟩,⟨q111_562,arithmeticFacts0.2.2.1.2.1.1.1.2.2.1⟩] arithmeticFacts0.2.2.1.2.1.1.2.1.2.1

private theorem t111_567 : Pass true q111_567 :=
  linkSlices true q111_567 [⟨q111_566,arithmeticFacts0.2.2.1.2.1.1.2.1.2.2⟩] arithmeticFacts0.2.2.1.2.1.1.2.2.1.1

private theorem t111_571 : Pass true q111_571 :=
  linkSlices true q111_571 [⟨q111_570,arithmeticFacts0.2.2.1.2.1.1.2.2.2.2⟩] arithmeticFacts0.2.2.1.2.1.2.1.1.1

private theorem t111_572 : Pass true q111_572 :=
  linkSlices true q111_572 [⟨q111_568,arithmeticFacts0.2.2.1.2.1.1.2.2.1.2⟩] arithmeticFacts0.2.2.1.2.1.2.1.1.2.1

private theorem t111_573 : Pass true q111_573 :=
  linkSlices true q111_573 [⟨q111_569,arithmeticFacts0.2.2.1.2.1.1.2.2.2.1⟩,⟨q111_571,t111_571⟩,⟨q111_572,t111_572⟩] arithmeticFacts0.2.2.1.2.1.2.1.1.2.2

private theorem t111_574 : Pass true q111_574 :=
  linkSlices true q111_574 [⟨q111_565,t111_565⟩] arithmeticFacts0.2.2.1.2.1.2.1.2.1.1

private theorem t111_575 : Pass true q111_575 :=
  linkSlices true q111_575 [⟨q111_573,t111_573⟩] arithmeticFacts0.2.2.1.2.1.2.1.2.1.2

private theorem t111_579 : Pass true q111_579 :=
  linkSlices true q111_579 [⟨q111_577,arithmeticFacts0.2.2.1.2.1.2.1.2.2.2⟩,⟨q111_578,arithmeticFacts0.2.2.1.2.1.2.2.1.1⟩] arithmeticFacts0.2.2.1.2.1.2.2.1.2.1

private theorem t111_580 : Pass true q111_580 :=
  linkSlices true q111_580 [⟨q111_567,t111_567⟩,⟨q111_576,arithmeticFacts0.2.2.1.2.1.2.1.2.2.1⟩,⟨q111_575,t111_575⟩,⟨q111_574,t111_574⟩] arithmeticFacts0.2.2.1.2.1.2.2.1.2.2

private theorem t111_581 : Pass true q111_581 :=
  linkSlices true q111_581 [⟨q111_580,t111_580⟩,⟨q111_579,t111_579⟩] arithmeticFacts0.2.2.1.2.1.2.2.2.1.1

private theorem t111_582 : Pass true q111_582 :=
  linkSlices true q111_582 [⟨q111_581,t111_581⟩] arithmeticFacts0.2.2.1.2.1.2.2.2.1.2

private theorem t111_583 : Pass true q111_583 :=
  linkSlices true q111_583 [⟨q111_561,t111_561⟩,⟨q111_582,t111_582⟩] arithmeticFacts0.2.2.1.2.1.2.2.2.2.1

private theorem t111_584 : Pass true q111_584 :=
  linkSlices true q111_584 [⟨q111_550,t111_550⟩,⟨q111_549,t111_549⟩] arithmeticFacts0.2.2.1.2.1.2.2.2.2.2

private theorem t111_585 : Pass true q111_585 :=
  linkSlices true q111_585 [⟨q111_555,t111_555⟩,⟨q111_584,t111_584⟩,⟨q111_583,t111_583⟩] arithmeticFacts0.2.2.1.2.2.1.1.1.1

private theorem t111_588 : Pass true q111_588 :=
  linkSlices true q111_588 [⟨q111_587,arithmeticFacts0.2.2.1.2.2.1.1.1.2.2⟩] arithmeticFacts0.2.2.1.2.2.1.1.2.1

private theorem t111_590 : Pass true q111_590 :=
  linkSlices true q111_590 [⟨q111_589,arithmeticFacts0.2.2.1.2.2.1.1.2.2.1⟩] arithmeticFacts0.2.2.1.2.2.1.1.2.2.2

private theorem t111_592 : Pass true q111_592 :=
  linkSlices true q111_592 [⟨q111_590,t111_590⟩,⟨q111_591,arithmeticFacts0.2.2.1.2.2.1.2.1.1⟩] arithmeticFacts0.2.2.1.2.2.1.2.1.2.1

private theorem t111_593 : Pass true q111_593 :=
  linkSlices true q111_593 [⟨q111_588,t111_588⟩] arithmeticFacts0.2.2.1.2.2.1.2.1.2.2

private theorem t111_594 : Pass true q111_594 :=
  linkSlices true q111_594 [⟨q111_592,t111_592⟩,⟨q111_586,arithmeticFacts0.2.2.1.2.2.1.1.1.2.1⟩,⟨q111_593,t111_593⟩] arithmeticFacts0.2.2.1.2.2.1.2.2.1.1

private theorem t111_595 : Pass true q111_595 :=
  linkSlices true q111_595 [⟨q111_585,t111_585⟩] arithmeticFacts0.2.2.1.2.2.1.2.2.1.2

private theorem t111_598 : Pass true q111_598 :=
  linkSlices true q111_598 [⟨q111_597,arithmeticFacts0.2.2.1.2.2.1.2.2.2.2⟩,⟨q111_596,arithmeticFacts0.2.2.1.2.2.1.2.2.2.1⟩] arithmeticFacts0.2.2.1.2.2.2.1.1.1

private theorem t111_600 : Pass true q111_600 :=
  linkSlices true q111_600 [⟨q111_599,arithmeticFacts0.2.2.1.2.2.2.1.1.2.1⟩] arithmeticFacts0.2.2.1.2.2.2.1.1.2.2

private theorem t111_601 : Pass true q111_601 :=
  linkSlices true q111_601 [⟨q111_600,t111_600⟩] arithmeticFacts0.2.2.1.2.2.2.1.2.1.1

private theorem t111_602 : Pass true q111_602 :=
  linkSlices true q111_602 [⟨q111_601,t111_601⟩] arithmeticFacts0.2.2.1.2.2.2.1.2.1.2

private theorem t111_603 : Pass true q111_603 :=
  linkSlices true q111_603 [⟨q111_598,t111_598⟩] arithmeticFacts0.2.2.1.2.2.2.1.2.2.1

private theorem t111_605 : Pass true q111_605 :=
  linkSlices true q111_605 [⟨q111_604,arithmeticFacts0.2.2.1.2.2.2.1.2.2.2⟩] arithmeticFacts0.2.2.1.2.2.2.2.1.1

private theorem t111_607 : Pass true q111_607 :=
  linkSlices true q111_607 [⟨q111_606,arithmeticFacts0.2.2.1.2.2.2.2.1.2.1⟩] arithmeticFacts0.2.2.1.2.2.2.2.1.2.2

private theorem t111_609 : Pass true q111_609 :=
  linkSlices true q111_609 [⟨q111_608,arithmeticFacts0.2.2.1.2.2.2.2.2.1.1⟩] arithmeticFacts0.2.2.1.2.2.2.2.2.1.2

private theorem t111_611 : Pass true q111_611 :=
  linkSlices true q111_611 [⟨q111_610,arithmeticFacts0.2.2.1.2.2.2.2.2.2.1⟩] arithmeticFacts0.2.2.1.2.2.2.2.2.2.2

private theorem t111_613 : Pass true q111_613 :=
  linkSlices true q111_613 [⟨q111_612,arithmeticFacts0.2.2.2.1.1.1.1.1.1⟩] arithmeticFacts0.2.2.2.1.1.1.1.1.2.1

private theorem t111_614 : Pass true q111_614 :=
  linkSlices true q111_614 [⟨q111_609,t111_609⟩] arithmeticFacts0.2.2.2.1.1.1.1.1.2.2

private theorem t111_615 : Pass true q111_615 :=
  linkSlices true q111_615 [⟨q111_611,t111_611⟩,⟨q111_613,t111_613⟩,⟨q111_614,t111_614⟩] arithmeticFacts0.2.2.2.1.1.1.1.2.1

private theorem t111_617 : Pass true q111_617 :=
  linkSlices true q111_617 [⟨q111_616,arithmeticFacts0.2.2.2.1.1.1.1.2.2.1⟩] arithmeticFacts0.2.2.2.1.1.1.1.2.2.2

private theorem t111_618 : Pass true q111_618 :=
  linkSlices true q111_618 [⟨q111_605,t111_605⟩,⟨q111_607,t111_607⟩,⟨q111_615,t111_615⟩] arithmeticFacts0.2.2.2.1.1.1.2.1.1

private theorem t111_620 : Pass true q111_620 :=
  linkSlices true q111_620 [⟨q111_619,arithmeticFacts0.2.2.2.1.1.1.2.1.2.1⟩] arithmeticFacts0.2.2.2.1.1.1.2.1.2.2

private theorem t111_621 : Pass true q111_621 :=
  linkSlices true q111_621 [⟨q111_620,t111_620⟩] arithmeticFacts0.2.2.2.1.1.1.2.2.1.1

private theorem t111_623 : Pass true q111_623 :=
  linkSlices true q111_623 [⟨q111_622,arithmeticFacts0.2.2.2.1.1.1.2.2.1.2⟩,⟨q111_621,t111_621⟩] arithmeticFacts0.2.2.2.1.1.1.2.2.2.1

private theorem t111_624 : Pass true q111_624 :=
  linkSlices true q111_624 [⟨q111_623,t111_623⟩] arithmeticFacts0.2.2.2.1.1.1.2.2.2.2

private theorem t111_625 : Pass true q111_625 :=
  linkSlices true q111_625 [⟨q111_617,t111_617⟩,⟨q111_618,t111_618⟩,⟨q111_624,t111_624⟩] arithmeticFacts0.2.2.2.1.1.2.1.1.1

private theorem t111_629 : Pass true q111_629 :=
  linkSlices true q111_629 [⟨q111_628,arithmeticFacts0.2.2.2.1.1.2.1.2.1.1⟩] arithmeticFacts0.2.2.2.1.1.2.1.2.1.2

private theorem t111_630 : Pass true q111_630 :=
  linkSlices true q111_630 [⟨q111_629,t111_629⟩] arithmeticFacts0.2.2.2.1.1.2.1.2.2.1

private theorem t111_633 : Pass true q111_633 :=
  linkSlices true q111_633 [⟨q111_632,arithmeticFacts0.2.2.2.1.1.2.2.1.1⟩] arithmeticFacts0.2.2.2.1.1.2.2.1.2.1

private theorem t111_634 : Pass true q111_634 :=
  linkSlices true q111_634 [⟨q111_633,t111_633⟩] arithmeticFacts0.2.2.2.1.1.2.2.1.2.2

private theorem t111_635 : Pass true q111_635 :=
  linkSlices true q111_635 [⟨q111_631,arithmeticFacts0.2.2.2.1.1.2.1.2.2.2⟩] arithmeticFacts0.2.2.2.1.1.2.2.2.1.1

private theorem t111_639 : Pass true q111_639 :=
  linkSlices true q111_639 [⟨q111_638,arithmeticFacts0.2.2.2.1.1.2.2.2.2.2⟩] arithmeticFacts0.2.2.2.1.2.1.1.1.1

private theorem t111_640 : Pass true q111_640 :=
  linkSlices true q111_640 [⟨q111_637,arithmeticFacts0.2.2.2.1.1.2.2.2.2.1⟩,⟨q111_636,arithmeticFacts0.2.2.2.1.1.2.2.2.1.2⟩,⟨q111_639,t111_639⟩] arithmeticFacts0.2.2.2.1.2.1.1.1.2.1

private theorem t111_642 : Pass true q111_642 :=
  linkSlices true q111_642 [⟨q111_640,t111_640⟩,⟨q111_641,arithmeticFacts0.2.2.2.1.2.1.1.1.2.2⟩] arithmeticFacts0.2.2.2.1.2.1.1.2.1

private theorem t111_643 : Pass true q111_643 :=
  linkSlices true q111_643 [⟨q111_642,t111_642⟩] arithmeticFacts0.2.2.2.1.2.1.1.2.2.1

private theorem t111_644 : Pass true q111_644 :=
  linkSlices true q111_644 [⟨q111_643,t111_643⟩] arithmeticFacts0.2.2.2.1.2.1.1.2.2.2

private theorem t111_645 : Pass true q111_645 :=
  linkSlices true q111_645 [⟨q111_630,t111_630⟩] arithmeticFacts0.2.2.2.1.2.1.2.1.1

private theorem t111_647 : Pass true q111_647 :=
  linkSlices true q111_647 [⟨q111_635,t111_635⟩,⟨q111_634,t111_634⟩,⟨q111_645,t111_645⟩,⟨q111_644,t111_644⟩] arithmeticFacts0.2.2.2.1.2.1.2.1.2.2

private theorem t111_648 : Pass true q111_648 :=
  linkSlices true q111_648 [⟨q111_626,arithmeticFacts0.2.2.2.1.1.2.1.1.2.1⟩,⟨q111_627,arithmeticFacts0.2.2.2.1.1.2.1.1.2.2⟩,⟨q111_646,arithmeticFacts0.2.2.2.1.2.1.2.1.2.1⟩,⟨q111_647,t111_647⟩] arithmeticFacts0.2.2.2.1.2.1.2.2.1.1

private theorem t111_650 : Pass true q111_650 :=
  linkSlices true q111_650 [⟨q111_649,arithmeticFacts0.2.2.2.1.2.1.2.2.1.2⟩] arithmeticFacts0.2.2.2.1.2.1.2.2.2.1

private theorem t111_654 : Pass true q111_654 :=
  linkSlices true q111_654 [⟨q111_650,t111_650⟩,⟨q111_652,arithmeticFacts0.2.2.2.1.2.2.1.1.1⟩,⟨q111_651,arithmeticFacts0.2.2.2.1.2.1.2.2.2.2⟩] arithmeticFacts0.2.2.2.1.2.2.1.1.2.2

private theorem t111_660 : Pass true q111_660 :=
  linkSlices true q111_660 [⟨q111_659,arithmeticFacts0.2.2.2.1.2.2.2.1.1⟩] arithmeticFacts0.2.2.2.1.2.2.2.1.2.1

private theorem t111_661 : Pass true q111_661 :=
  linkSlices true q111_661 [⟨q111_654,t111_654⟩,⟨q111_653,arithmeticFacts0.2.2.2.1.2.2.1.1.2.1⟩,⟨q111_656,arithmeticFacts0.2.2.2.1.2.2.1.2.1.2⟩,⟨q111_655,arithmeticFacts0.2.2.2.1.2.2.1.2.1.1⟩] arithmeticFacts0.2.2.2.1.2.2.2.1.2.2

private theorem t111_662 : Pass true q111_662 :=
  linkSlices true q111_662 [⟨q111_657,arithmeticFacts0.2.2.2.1.2.2.1.2.2.1⟩,⟨q111_658,arithmeticFacts0.2.2.2.1.2.2.1.2.2.2⟩,⟨q111_660,t111_660⟩] arithmeticFacts0.2.2.2.1.2.2.2.2.1.1

private theorem t111_663 : Pass true q111_663 :=
  linkSlices true q111_663 [⟨q111_662,t111_662⟩,⟨q111_661,t111_661⟩] arithmeticFacts0.2.2.2.1.2.2.2.2.1.2

private theorem t111_664 : Pass true q111_664 :=
  linkSlices true q111_664 [⟨q111_663,t111_663⟩] arithmeticFacts0.2.2.2.1.2.2.2.2.2.1

private theorem t111_665 : Pass true q111_665 :=
  linkSlices true q111_665 [⟨q111_602,t111_602⟩,⟨q111_603,t111_603⟩,⟨q111_625,t111_625⟩] arithmeticFacts0.2.2.2.1.2.2.2.2.2.2

private theorem t111_666 : Pass true q111_666 :=
  linkSlices true q111_666 [⟨q111_206,t111_206⟩,⟨q111_210,t111_210⟩,⟨q111_209,t111_209⟩,⟨q111_213,t111_213⟩] arithmeticFacts0.2.2.2.2.1.1.1.1.1

private theorem t111_667 : Pass true q111_667 :=
  linkSlices true q111_667 [⟨q111_594,t111_594⟩,⟨q111_544,t111_544⟩,⟨q111_543,t111_543⟩,⟨q111_595,t111_595⟩] arithmeticFacts0.2.2.2.2.1.1.1.1.2.1

private theorem t111_669 : Pass true q111_669 :=
  linkSlices true q111_669 [⟨q111_668,arithmeticFacts0.2.2.2.2.1.1.1.1.2.2⟩] arithmeticFacts0.2.2.2.2.1.1.1.2.1

private theorem t111_671 : Pass true q111_671 :=
  linkSlices true q111_671 [⟨q111_669,t111_669⟩,⟨q111_670,arithmeticFacts0.2.2.2.2.1.1.1.2.2.1⟩] arithmeticFacts0.2.2.2.2.1.1.1.2.2.2

private theorem t111_674 : Pass true q111_674 :=
  linkSlices true q111_674 [⟨q111_673,arithmeticFacts0.2.2.2.2.1.1.2.1.2.1⟩] arithmeticFacts0.2.2.2.2.1.1.2.1.2.2

private theorem t111_675 : Pass true q111_675 :=
  linkSlices true q111_675 [⟨q111_674,t111_674⟩] arithmeticFacts0.2.2.2.2.1.1.2.2.1.1

private theorem t111_676 : Pass true q111_676 :=
  linkSlices true q111_676 [⟨q111_675,t111_675⟩] arithmeticFacts0.2.2.2.2.1.1.2.2.1.2

private theorem t111_677 : Pass true q111_677 :=
  linkSlices true q111_677 [⟨q111_672,arithmeticFacts0.2.2.2.2.1.1.2.1.1⟩] arithmeticFacts0.2.2.2.2.1.1.2.2.2.1

private theorem t111_679 : Pass true q111_679 :=
  linkSlices true q111_679 [⟨q111_676,t111_676⟩,⟨q111_677,t111_677⟩] arithmeticFacts0.2.2.2.2.1.2.1.1.1

private theorem t111_684 : Pass true q111_684 :=
  linkSlices true q111_684 [⟨q111_681,arithmeticFacts0.2.2.2.2.1.2.1.1.2.2⟩] arithmeticFacts0.2.2.2.2.1.2.1.2.2.1

private theorem t111_685 : Pass true q111_685 :=
  linkSlices true q111_685 [⟨q111_682,arithmeticFacts0.2.2.2.2.1.2.1.2.1.1⟩,⟨q111_683,arithmeticFacts0.2.2.2.2.1.2.1.2.1.2⟩] arithmeticFacts0.2.2.2.2.1.2.1.2.2.2

private theorem t111_686 : Pass true q111_686 :=
  linkSlices true q111_686 [⟨q111_685,t111_685⟩,⟨q111_684,t111_684⟩] arithmeticFacts0.2.2.2.2.1.2.2.1.1

private theorem t111_690 : Pass true q111_690 :=
  linkSlices true q111_690 [⟨q111_689,arithmeticFacts0.2.2.2.2.1.2.2.2.1.1⟩] arithmeticFacts0.2.2.2.2.1.2.2.2.1.2

private theorem t111_691 : Pass true q111_691 :=
  linkSlices true q111_691 [⟨q111_690,t111_690⟩] arithmeticFacts0.2.2.2.2.1.2.2.2.2.1

private theorem t111_692 : Pass true q111_692 :=
  linkSlices true q111_692 [⟨q111_691,t111_691⟩] arithmeticFacts0.2.2.2.2.1.2.2.2.2.2

private theorem t111_695 : Pass true q111_695 :=
  linkSlices true q111_695 [⟨q111_694,arithmeticFacts0.2.2.2.2.2.1.1.1.2.1⟩] arithmeticFacts0.2.2.2.2.2.1.1.1.2.2

private theorem t111_696 : Pass true q111_696 :=
  linkSlices true q111_696 [⟨q111_692,t111_692⟩,⟨q111_693,arithmeticFacts0.2.2.2.2.2.1.1.1.1⟩] arithmeticFacts0.2.2.2.2.2.1.1.2.1.1

private theorem t111_697 : Pass true q111_697 :=
  linkSlices true q111_697 [⟨q111_695,t111_695⟩,⟨q111_688,arithmeticFacts0.2.2.2.2.1.2.2.1.2.2⟩,⟨q111_696,t111_696⟩] arithmeticFacts0.2.2.2.2.2.1.1.2.1.2

private theorem t111_700 : Pass true q111_700 :=
  linkSlices true q111_700 [⟨q111_699,arithmeticFacts0.2.2.2.2.2.1.1.2.2.2⟩] arithmeticFacts0.2.2.2.2.2.1.2.1.1

private theorem t111_701 : Pass true q111_701 :=
  linkSlices true q111_701 [⟨q111_698,arithmeticFacts0.2.2.2.2.2.1.1.2.2.1⟩] arithmeticFacts0.2.2.2.2.2.1.2.1.2.1

private theorem t111_702 : Pass true q111_702 :=
  linkSlices true q111_702 [⟨q111_697,t111_697⟩,⟨q111_700,t111_700⟩,⟨q111_701,t111_701⟩] arithmeticFacts0.2.2.2.2.2.1.2.1.2.2

private theorem t111_703 : Pass true q111_703 :=
  linkSlices true q111_703 [⟨q111_687,arithmeticFacts0.2.2.2.2.1.2.2.1.2.1⟩,⟨q111_702,t111_702⟩] arithmeticFacts0.2.2.2.2.2.1.2.2.1.1

private theorem t111_704 : Pass true q111_704 :=
  linkSlices true q111_704 [⟨q111_686,t111_686⟩,⟨q111_680,arithmeticFacts0.2.2.2.2.1.2.1.1.2.1⟩,⟨q111_679,t111_679⟩,⟨q111_678,arithmeticFacts0.2.2.2.2.1.1.2.2.2.2⟩,⟨q111_703,t111_703⟩] arithmeticFacts0.2.2.2.2.2.1.2.2.1.2

private theorem t111_705 : Pass true q111_705 :=
  linkSlices true q111_705 [⟨q111_671,t111_671⟩] arithmeticFacts0.2.2.2.2.2.1.2.2.2.1

private theorem t111_709 : Pass true q111_709 :=
  linkSlices true q111_709 [⟨q111_708,arithmeticFacts0.2.2.2.2.2.2.1.1.2.1⟩] arithmeticFacts0.2.2.2.2.2.2.1.1.2.2

private theorem t111_710 : Pass true q111_710 :=
  linkSlices true q111_710 [⟨q111_709,t111_709⟩] arithmeticFacts0.2.2.2.2.2.2.1.2.1.1

private theorem t111_712 : Pass true q111_712 :=
  linkSlices true q111_712 [⟨q111_710,t111_710⟩,⟨q111_707,arithmeticFacts0.2.2.2.2.2.2.1.1.1⟩,⟨q111_711,arithmeticFacts0.2.2.2.2.2.2.1.2.1.2⟩] arithmeticFacts0.2.2.2.2.2.2.1.2.2.1

private theorem t111_713 : Pass true q111_713 :=
  linkSlices true q111_713 [⟨q111_712,t111_712⟩] arithmeticFacts0.2.2.2.2.2.2.1.2.2.2

private theorem t111_715 : Pass true q111_715 :=
  linkSlices true q111_715 [⟨q111_705,t111_705⟩,⟨q111_704,t111_704⟩] arithmeticFacts0.2.2.2.2.2.2.2.1.2.1

private theorem t111_716 : Pass true q111_716 :=
  linkSlices true q111_716 [⟨q111_188,t111_188⟩,⟨q111_187,t111_187⟩,⟨q111_11,arithmeticFacts0.1.1.2.1.2.2.2.1.2.1⟩,⟨q111_10,t111_10⟩,⟨q111_189,t111_189⟩] arithmeticFacts0.2.2.2.2.2.2.2.1.2.2

private theorem t111_717 : Pass true q111_717 :=
  linkSlices true q111_717 [⟨q111_706,arithmeticFacts0.2.2.2.2.2.1.2.2.2.2⟩,⟨q111_713,t111_713⟩,⟨q111_715,t111_715⟩,⟨q111_714,arithmeticFacts0.2.2.2.2.2.2.2.1.1⟩] arithmeticFacts0.2.2.2.2.2.2.2.2.1.1

private theorem t111_718 : Pass true q111_718 :=
  linkSlices true q111_718 [⟨q111_648,t111_648⟩,⟨q111_664,t111_664⟩,⟨q111_665,t111_665⟩,⟨q111_667,t111_667⟩,⟨q111_666,t111_666⟩] arithmeticFacts0.2.2.2.2.2.2.2.2.1.2

private theorem t111_720 : Pass true q111_720 :=
  linkSlices true q111_720 [⟨q111_718,t111_718⟩,⟨q111_717,t111_717⟩,⟨q111_716,t111_716⟩,⟨q111_719,arithmeticFacts0.2.2.2.2.2.2.2.2.2.1⟩] arithmeticFacts0.2.2.2.2.2.2.2.2.2.2

theorem partition3 : run true 80 (ElevenPair2347.root [3])=true :=
  exactNarrow (p:=q3_8) (fuel:=80) rfl t3_8

theorem partition21 : run true 80 (ElevenPair2347.root [2,1])=true :=
  exactNarrow (p:=q21_135) (fuel:=80) rfl t21_135

theorem partition111 : ElevenWideSuffix.run true 4 80 (ElevenPair2347.root [1,1,1])=true :=
  exactWide (p:=q111_720) (fuel:=80) rfl t111_720

end OMA.ElevenPairSlices

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1.H3 :=
  OMA.ElevenPair2347.from_wide OMA.ElevenPairSlices.partition3
    OMA.ElevenPairSlices.partition21 OMA.ElevenPairSlices.partition111
