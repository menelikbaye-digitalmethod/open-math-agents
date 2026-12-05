import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1

/-! The exponent-eleven branch of Erdős #1052 with 37, 23 and 31 in its prime support.

The registered reduction separates the remaining four factors of 3 by the largest
valuation. A valuation of at least three leaves the patterns [4] and [3,1].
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

private def rowTree64 : Cache := (row 127 43 [25] (row 53 33 [2,6,8] (row 27 49 [1,2,4,5,8,10,14,28,37,38] (row 3 44 [1,2,3,4,6,7,11,18,34,38,43] (leaf 1 57 [1,2,3,5,7,13,17,19,31]) (leaf 23 44 [4,6,12])) (row 37 41 [1] (leaf 31 43 [1,5,7,11,13,23,33,35,37]) (leaf 47 40 [4,14]))) (row 81 25 [3,5,11,17,21] (row 69 29 [1,4,5,7,9,11,13,17,19,23,29] (leaf 61 28 [3,5,9,13,17,19,25]) (leaf 73 41 [7,11,19])) (row 107 41 [10,12,18,24,28,40] (leaf 93 17 [3,4,7,10,15]) (leaf 111 26 [2,3,6,7,21,22,23,26])))) (row 381 30 [1,2,7,9,11,17,21,27] (row 219 31 [7] (row 159 17 [1,4,5,11] (leaf 137 21 [2,18]) (leaf 191 35 [])) (row 321 22 [1,2,5,6,14,15,21,22] (leaf 317 27 [6,22]) (leaf 367 39 [1,5,25]))) (row 487 24 [5] (row 431 38 [2,6] (leaf 383 43 [2,8,12,16,38]) (leaf 443 31 [6,10])) (row 641 19 [6,14] (leaf 621 27 [3,11,22,23]) (leaf 713 26 [2,6,10,18])))))
private def rowTree65 : Cache := (row 1487 19 [12,16] (row 1081 20 [1,3,5,9,15,17] (row 863 34 [4,24] (row 837 17 [2,5] (leaf 751 22 [3,13,21]) (leaf 851 28 [14])) (row 991 41 [3,11] (leaf 887 24 [2,6,10,12,22,24]) (leaf 999 31 [1,8,9,13]))) (row 1219 25 [1,19] (row 1103 32 [] (leaf 1101 25 [3,15]) (leaf 1147 22 [1,9,17])) (row 1461 11 [2,5,6] (leaf 1403 14 [4,8]) (leaf 1471 43 [13])))) (row 1863 15 [2,7,11] (row 1647 21 [6,10] (row 1531 26 [1,5,7,11,21,25] (leaf 1523 35 [2,14,24]) (leaf 1643 24 [2,12,14])) (row 1723 25 [7] (leaf 1679 31 [4,8,20,28]) (leaf 1739 35 [4,8,16]))) (row 1997 24 [6,22] (row 1961 27 [10,14] (leaf 1951 20 [3,7,11,17]) (leaf 1971 32 [2,3,6,15,17,26])) (row 2199 26 [1,8,17] (leaf 2161 24 [5,21]) .nil))))
private def rowTree32 : Cache := row 733 37 [19] rowTree64 rowTree65
private def rowTree66 : Cache := (row 3547 24 [9] (row 2851 20 [1,3] (row 2437 15 [5] (row 2263 22 [] (leaf 2257 21 [1,5]) (leaf 2293 31 [])) (row 2589 21 [5,7,9,12,17] (leaf 2461 22 [3,9,11]) (leaf 2591 28 []))) (row 3317 22 [2] (row 2973 30 [6,8,23] (leaf 2921 29 [10]) (leaf 3061 38 [1,33])) (row 3391 28 [1,3,9,15,19,25,27] (leaf 3347 27 [4,8,10,14,20,26]) (leaf 3429 34 [1,3,8,11,24,31])))) (row 4699 31 [1,3,15] (row 4393 26 [11] (row 3959 19 [8] (leaf 3937 37 [1,13]) (leaf 3967 37 [1,5,9,17])) (row 4413 29 [4,22,23] (leaf 4397 19 [4]) (leaf 4513 19 []))) (row 5169 18 [1,3,11,12,13] (row 5037 12 [2,9] (leaf 4967 14 [2,6,8]) (leaf 5157 12 [1,2,6,8,9])) (row 5843 30 [2,4,6,10,12] (leaf 5701 12 [5]) (leaf 5913 18 [3,8,12])))))
private def rowTree67 : Cache := (row 9343 37 [15] (row 7103 20 [2,4] (row 6781 22 [5,13] (row 6121 33 [1,7,11,19,33] (leaf 6091 33 [5,11,19,23,29]) (leaf 6143 30 [2,8,12,14])) (row 6911 28 [10] (leaf 6857 29 [2,6]) (leaf 7067 19 [14]))) (row 7933 33 [3,7] (row 7883 21 [2,4] (leaf 7873 24 [3,11]) (leaf 7927 29 [21,25])) (row 8763 21 [2,4,10,11,14] (leaf 8191 41 [1,5,7,37,41]) (leaf 9271 34 [1,3,15,31])))) (row 11377 27 [] (row 10189 15 [9,15] (row 9909 11 [5] (leaf 9397 24 [1,9]) (leaf 9913 12 [])) (row 10287 16 [6,12] (leaf 10271 20 []) (leaf 11201 18 [10,14]))) (row 11873 24 [2,4,20] (row 11743 32 [23] (leaf 11729 20 []) (leaf 11811 10 [6,9])) (row 12241 29 [1,3,5,7,13,17,19] (leaf 11901 31 [1,11,23]) .nil))))
private def rowTree33 : Cache := row 5921 22 [] rowTree66 rowTree67
private def rowTree16 : Cache := row 2207 28 [4,10,24,28] rowTree32 rowTree33
private def rowTree68 : Cache := (row 18019 16 [1] (row 14171 20 [6] (row 13579 28 [3,23] (row 13361 12 [10] (leaf 13267 13 []) (leaf 13567 32 [25])) (row 13807 28 [21] (leaf 13589 33 []) (leaf 13943 11 [4,6]))) (row 15767 31 [2,26] (row 15583 26 [7] (leaf 14207 16 [2,6,8]) (leaf 15607 16 [5])) (row 16381 41 [11] (leaf 15947 28 [14]) (leaf 17273 16 [])))) (row 20437 22 [9] (row 19687 29 [1,21] (row 18793 23 [3] (leaf 18541 28 [7,9,13,15,17,23,27]) (leaf 19451 23 [6,14])) (row 19849 21 [3,9,11] (leaf 19791 20 [1]) (leaf 19867 18 [1]))) (row 22387 18 [1,5] (row 20571 17 [1,9] (leaf 20543 14 [2,4,10,14]) (leaf 20733 24 [8,10,22])) (row 22723 14 [] (leaf 22447 21 [1,5]) (leaf 22793 24 [4,8,16])))))
private def rowTree69 : Cache := (row 26863 31 [11] (row 24571 30 [1,5,23] (row 23799 18 [3,5,13] (row 23717 14 [8] (leaf 23649 12 [1,12]) (leaf 23781 20 [6])) (row 24257 17 [4,12] (leaf 23801 20 [2,14]) (leaf 24481 20 [9,13,15]))) (row 26381 17 [] (row 26291 17 [] (leaf 24573 27 [3,16,24]) (leaf 26297 12 [6])) (row 26757 24 [17] (leaf 26753 16 [4]) (leaf 26791 25 [19])))) (row 27813 21 [15] (row 27431 24 [6,10] (row 27127 14 [] (leaf 27121 30 [3,5,7,17,23,25,27]) (leaf 27427 30 [13,17,25])) (row 27647 33 [2,12,14,26] (leaf 27583 33 [3,7]) (leaf 27787 16 []))) (row 28031 19 [6,10,14] (row 27959 14 [8] (leaf 27823 21 []) (leaf 28029 30 [5,7,25])) (row 28411 15 [1,5] (leaf 28351 15 [1,7]) .nil))))
private def rowTree34 : Cache := row 22807 13 [1,13] rowTree68 rowTree69
private def rowTree70 : Cache := (row 39269 26 [] (row 35213 17 [8] (row 31931 26 [26] (row 31463 18 [4,14] (leaf 31231 24 []) (leaf 31531 21 [5,15,17,21])) (row 35029 18 [] (leaf 34193 18 [4,12,18]) (leaf 35051 12 []))) (row 36037 33 [1,5] (row 35323 26 [7] (leaf 35311 16 [1,3,5]) (leaf 35327 17 [2])) (row 37591 33 [1,7,13,23,29] (leaf 36667 29 [5,17]) (leaf 37789 17 [1,9,13,15])))) (row 40981 21 [17,19] (row 39717 34 [1,2,4,5,8,10,14,17,20,34] (row 39581 17 [] (leaf 39373 16 [3,7]) (leaf 39629 17 [16])) (row 40561 24 [13,15,17] (leaf 39733 19 [11,19]) (leaf 40737 14 [2,6,14]))) (row 44773 16 [] (row 41121 16 [1,5,6,13] (leaf 41023 21 [11]) (leaf 44713 13 [3])) (row 45103 20 [3] (leaf 44893 16 [3]) .nil))))
private def rowTree71 : Cache := (row 53509 31 [5,7,17] (row 47491 22 [3,5,13] (row 46609 17 [3,13] (row 45613 17 [] (leaf 45601 20 [7]) (leaf 45631 14 [7])) (row 47301 18 [3,6,7,9] (leaf 46749 17 [1,8,9,13]) (leaf 47401 15 [3,11]))) (row 49143 22 [3] (row 48991 28 [9,21] (leaf 48767 24 [6]) (leaf 49141 34 [5,7,19,23,25])) (row 52523 14 [6,10] (leaf 51911 9 [2]) (leaf 52643 13 [])))) (row 56767 19 [5,9] (row 56261 22 [] (row 54427 21 [13] (leaf 53551 21 [1,11]) (leaf 55623 20 [7])) (row 56647 16 [9,13] (leaf 56379 21 [1,19]) (leaf 56701 25 [5]))) (row 60791 14 [14] (row 56827 19 [17] (leaf 56821 21 [7,9,19]) (leaf 58347 16 [4,9,10])) (row 62999 14 [8] (leaf 62983 24 []) .nil))))
private def rowTree35 : Cache := row 45333 17 [4,7,10,14] rowTree70 rowTree71
private def rowTree17 : Cache := row 29781 13 [1,3,6,7,9,11] rowTree34 rowTree35
private def rowTree8 : Cache := row 13149 12 [1,11] rowTree16 rowTree17
private def rowTree72 : Cache := (row 77963 12 [] (row 70607 27 [2,8,16,18,20] (row 68379 19 [5,7,13,16,19] (row 63487 30 [] (leaf 63463 33 []) (leaf 63751 20 [3,7])) (row 70403 19 [6,8] (leaf 70351 25 [7,19]) (leaf 70457 11 [4,10]))) (row 72223 21 [] (row 72073 24 [7,19] (leaf 70621 19 [1,5,7,9,13,19]) (leaf 72187 14 [9])) (row 74167 28 [13,21] (leaf 72343 24 [11,15]) (leaf 75181 27 [5,7,19])))) (row 80519 14 [8] (row 79433 21 [2,6] (row 78431 19 [] (leaf 77993 23 [6,16]) (leaf 78867 16 [1,2,5,9,10])) (row 80271 14 [1,10,13] (leaf 79957 16 [9]) (leaf 80321 10 [6]))) (row 82241 14 [] (row 81363 17 [7] (leaf 80589 18 [4,5,7,8,16]) (leaf 81407 12 [2])) (row 82293 16 [14] (leaf 82281 16 [2,3,9]) (leaf 82647 18 [1,2,12,13,17])))))
private def rowTree73 : Cache := (row 109601 18 [] (row 97927 16 [9] (row 93091 26 [3,11] (row 89731 16 [1,5] (leaf 82941 23 [5,23]) (leaf 91241 25 [])) (row 94207 30 [] (leaf 93497 18 [2,6]) (leaf 95203 30 [3,11]))) (row 107109 31 [31] (row 106037 30 [2] (leaf 98047 32 []) (leaf 107101 15 [11])) (row 108631 16 [] (leaf 107383 24 []) (leaf 109567 28 [1,9,17,21])))) (row 126127 25 [1,13] (row 113647 14 [] (row 111179 17 [] (leaf 110587 25 [1,17]) (leaf 113257 26 [5,9])) (row 125467 17 [9] (leaf 119151 13 [2,9]) (leaf 125857 29 [17]))) (row 131071 33 [5,9,19,23] (row 126943 25 [7,11,15] (leaf 126143 26 [4,6]) (leaf 127807 12 [1,5])) (row 140093 15 [12] (leaf 140081 16 []) .nil))))
private def rowTree36 : Cache := row 82847 12 [6] rowTree72 rowTree73
private def rowTree74 : Cache := (row 160541 23 [2] (row 150343 22 [3] (row 141307 15 [9] (row 140783 29 [2,10,18,24] (leaf 140561 30 [26]) (leaf 141241 14 [1,9])) (row 146779 29 [3,15,17,19,25] (leaf 141311 21 [10,18]) (leaf 149503 36 [23]))) (row 158177 20 [4,6,8,12,18,20] (row 157397 16 [6,16] (leaf 155963 9 [2]) (leaf 157733 15 [4,6])) (row 158867 26 [12,18] (leaf 158791 21 [3,17,19]) (leaf 158953 15 [15])))) (row 182459 13 [] (row 165861 22 [3,10,14,15] (row 162581 16 [] (leaf 162541 11 [1,5]) (leaf 164457 27 [2,6,10,16])) (row 179461 19 [] (leaf 165887 23 [2]) (leaf 182321 16 []))) (row 188821 11 [] (row 186817 28 [5,17] (leaf 186449 28 []) (leaf 188393 31 [22])) (row 189143 13 [2,10] (leaf 188949 23 [4,11,16,17]) .nil))))
private def rowTree75 : Cache := (row 216967 16 [13] (row 195967 22 [] (row 190391 26 [18] (row 190271 24 [6] (leaf 189967 20 [13]) (leaf 190389 22 [1,11,21])) (row 194911 28 [7,25] (leaf 190461 15 [6,10]) (leaf 195071 26 [6,22]))) (row 214029 16 [3,11] (row 212571 14 [] (leaf 196583 26 [4,12,24]) (leaf 213233 19 [16])) (row 214241 17 [] (leaf 214191 24 [10,19,22]) (leaf 214889 19 [4,12])))) (row 222501 22 [1,2,3,5,9,13,21] (row 220543 23 [] (row 217029 18 [4] (leaf 216991 27 [1,5,11,23]) (leaf 219133 28 [11])) (row 221157 30 [10,18,28] (leaf 220663 30 []) (leaf 221173 28 [11]))) (row 235293 12 [4,6] (row 226477 13 [1,9,13] (leaf 223453 22 [7]) (leaf 227291 12 [])) (row 249727 20 [9,13] (leaf 238299 9 [3]) .nil))))
private def rowTree37 : Cache := row 189751 14 [1,3,9,13] rowTree74 rowTree75
private def rowTree18 : Cache := row 140207 14 [2,8] rowTree36 rowTree37
private def rowTree76 : Cache := (row 289591 25 [7,25] (row 262111 29 [1,21] (row 253921 25 [23] (row 252253 25 [] (leaf 250897 17 [5,9,13]) (leaf 252261 26 [1])) (row 255707 13 [] (leaf 253951 28 [1,5,7,17,25,27]) (leaf 255743 16 [12,14,16]))) (row 282481 20 [3,19] (row 281543 18 [] (leaf 280961 14 [6,10]) (leaf 282427 22 [5])) (row 282621 27 [1,3,5,6,13,15,22] (leaf 282487 17 [1]) (leaf 287401 8 [1])))) (row 317061 13 [6] (row 303067 26 [9] (row 293299 15 [13,15] (leaf 289633 19 []) (leaf 293521 28 [11])) (row 315467 15 [8,10] (leaf 312041 15 [10]) (leaf 316721 20 [2,6,10]))) (row 325627 20 [] (row 322149 17 [1,13] (leaf 317731 20 [1,7]) (leaf 325529 15 [8])) (row 329057 15 [4,14] (leaf 328803 9 [2,3,6,7]) (leaf 330507 14 [12])))))
private def rowTree77 : Cache := (row 379207 11 [5] (row 372871 24 [1] (row 362641 18 [3,11] (row 359143 20 [] (leaf 356971 9 [1]) (leaf 360823 12 [])) (row 364033 17 [] (leaf 363697 12 [5]) (leaf 364687 27 [1]))) (row 378381 15 [3,10,14] (row 376763 18 [12] (leaf 373987 18 [5,9]) (leaf 377571 20 [7,9,11,15])) (row 378407 15 [] (leaf 378401 22 [6]) (leaf 378429 17 [7,15])))) (row 393143 25 [] (row 380777 17 [2,6] (row 379501 13 [1,5,7] (leaf 379471 16 [1,11,13]) (leaf 379927 26 [9,25])) (row 388111 12 [1,3,9,11] (leaf 380829 14 [7]) (leaf 391711 29 [1,11,17,27]))) (row 424147 17 [5,13,17] (row 420577 10 [9] (leaf 393213 24 [10,18,19]) (leaf 420741 13 [])) (row 426443 15 [] (leaf 425069 20 []) .nil))))
private def rowTree38 : Cache := row 331761 18 [2,7,9,14,18] rowTree76 rowTree77
private def rowTree78 : Cache := (row 452917 18 [1] (row 442287 35 [1,6,8,10] (row 434123 20 [] (row 432239 13 [4] (leaf 429823 29 [3]) (leaf 433981 28 [3,9,13,15])) (row 438271 26 [5,7,25] (leaf 434491 27 [11,25]) (leaf 438847 18 [5]))) (row 446833 20 [15] (row 444643 24 [] (leaf 442367 32 [22]) (leaf 445001 19 [2,6])) (row 448509 19 [8,9] (leaf 448439 18 [12,16]) (leaf 450469 14 [1,5,9,11])))) (row 499711 18 [7] (row 470051 15 [] (row 453631 20 [15] (leaf 452953 16 []) (leaf 466307 14 [6])) (row 476603 13 [] (leaf 476601 13 [3,7]) (leaf 499423 23 [7]))) (row 502793 10 [2] (row 500607 16 [9,16] (leaf 500561 15 []) (leaf 501979 27 [1,7,13])) (row 503809 22 [5] (leaf 503407 20 []) .nil))))
private def rowTree79 : Cache := (row 565179 7 [7] (row 524287 37 [1,5,29] (row 510007 20 [1,5] (row 507811 19 [5,19] (leaf 504521 21 [14]) (leaf 507901 31 [19])) (row 511487 21 [6] (leaf 510859 20 []) (leaf 524221 38 [19,27]))) (row 563063 15 [2] (row 560827 14 [] (leaf 560451 19 [1,3,5,13]) (leaf 562943 18 [2,4,12,18])) (row 563393 9 [4] (leaf 563131 15 [9]) (leaf 564973 20 [])))) (row 582583 10 [] (row 576571 16 [13] (row 565247 16 [12] (leaf 565241 24 [14]) (leaf 574729 14 [1,13])) (row 578671 9 [1,7] (leaf 577459 11 []) (leaf 579109 23 [1,3,9]))) (row 615411 11 [2,3] (row 597943 25 [] (leaf 587263 15 []) (leaf 606097 27 [13,25])) (row 622379 15 [4] (leaf 615877 10 [1]) .nil))))
private def rowTree39 : Cache := row 504503 20 [8,14,16] rowTree78 rowTree79
private def rowTree19 : Cache := row 428047 21 [5,21] rowTree38 rowTree39
private def rowTree9 : Cache := row 250317 23 [2,5,18] rowTree18 rowTree19
private def rowTree4 : Cache := row 63067 23 [17] rowTree8 rowTree9
private def rowTree80 : Cache := (row 663519 26 [4,8,19,20] (row 644713 14 [11] (row 635471 25 [2,6] (row 634001 18 [14] (leaf 632579 12 [8]) (leaf 635461 21 [7])) (row 642163 13 [] (leaf 635881 16 [5]) (leaf 644297 11 [2]))) (row 658367 8 [2,4] (row 657301 9 [1,5] (leaf 648773 15 [4]) (leaf 657827 21 [])) (row 663417 26 [16,20] (leaf 659861 13 [6]) (leaf 663471 8 [2])))) (row 726403 27 [] (row 718313 19 [16] (row 713941 10 [3,5] (leaf 663547 20 [5,9,17]) (leaf 716323 12 [7])) (row 725301 13 [7,9] (leaf 725213 14 [2,8,10]) (leaf 725327 16 [10]))) (row 744727 18 [9,17] (row 730111 24 [5,9] (leaf 729373 19 []) (leaf 732267 14 [2,14])) (row 750951 10 [1,10] (leaf 745741 18 [5,11]) (leaf 756571 20 [3,5])))))
private def rowTree81 : Cache := (row 786431 26 [] (row 761701 18 [] (row 759001 17 [1,13] (row 758911 10 [9] (leaf 757697 15 [4,10,12]) (leaf 758941 19 [1,7])) (row 761567 15 [6] (leaf 761087 22 [2,6,10,20,22]) (leaf 761623 19 [7]))) (row 783421 25 [3,19,25] (row 780161 22 [2,6] (leaf 769907 26 [2,8,12,14,16,20]) (leaf 780287 20 [8,18])) (row 786271 26 [11,17,25] (leaf 783487 19 []) (leaf 786333 20 [7,15])))) (row 857239 21 [1,9,17] (row 848189 13 [4] (row 830539 16 [3,5,13] (leaf 830521 14 [7,9,11]) (leaf 841531 21 [3,5,15])) (row 855233 23 [4,14] (leaf 855073 19 [3]) (leaf 856831 13 [3,13]))) (row 868773 12 [6,11] (row 867871 16 [3,11] (leaf 864593 14 [10]) (leaf 868193 12 [2])) (row 877697 19 [] (leaf 876437 20 [4,12,18]) .nil))))
private def rowTree40 : Cache := row 756759 12 [1,3,7,9] rowTree80 rowTree81
private def rowTree82 : Cache := (row 1006729 22 [1,7,9,17,21] (row 908287 19 [9,13] (row 896927 22 [2,20] (row 890003 18 [4,6,10] (leaf 884573 20 [14,20]) (leaf 893593 13 [])) (row 905833 11 [3] (leaf 905797 14 [5]) (leaf 906943 15 []))) (row 999241 10 [5,9] (row 953193 14 [3,10] (leaf 909127 11 []) (leaf 972767 12 [6])) (row 1001267 15 [4] (leaf 1001141 14 []) (leaf 1003957 17 [1])))) (row 1048447 30 [1,13,17] (row 1013503 30 [] (row 1007911 19 [15] (leaf 1007491 22 [7,21]) (leaf 1008991 13 [])) (row 1020571 14 [3,5] (leaf 1015423 24 [3]) (leaf 1040257 23 [17]))) (row 1120901 14 [6] (row 1087923 14 [6,12] (leaf 1048573 32 [11,23]) (leaf 1094061 11 [2,7])) (row 1123387 19 [5,13] (leaf 1121641 10 [1,7,9]) .nil))))
private def rowTree83 : Cache := (row 1269473 9 [6] (row 1165321 18 [1,11] (row 1149457 14 [] (row 1129951 12 [3,11] (leaf 1127311 17 [3,15,17]) (leaf 1130289 11 [5])) (row 1157341 19 [] (leaf 1155547 14 [5,13]) (leaf 1158217 20 []))) (row 1195813 24 [7,23] (row 1174231 15 [] (leaf 1173343 18 [3,7,15]) (leaf 1186561 25 [13,17,23,25])) (row 1217339 13 [] (leaf 1202743 22 [3]) (leaf 1231551 12 [1])))) (row 1316709 10 [1,9] (row 1289469 17 [3,4,9,11,12,13] (row 1270943 27 [] (leaf 1270327 11 []) (leaf 1271807 16 [2,12])) (row 1314813 17 [2,10,11,14] (leaf 1298753 11 [4]) (leaf 1315871 15 []))) (row 1327101 20 [13,14,19] (row 1326861 8 [] (leaf 1326807 24 [1,16,17]) (leaf 1327043 8 [])) (row 1444743 12 [4,7] (leaf 1398193 9 [3,7]) .nil))))
private def rowTree41 : Cache := row 1126793 16 [16] rowTree82 rowTree83
private def rowTree20 : Cache := row 877823 19 [4,12] rowTree40 rowTree41
private def rowTree84 : Cache := (row 1523371 28 [7,9,19] (row 1501821 10 [1,6,7] (row 1460201 8 [] (row 1457761 20 [5,11,15] (leaf 1455889 15 []) (leaf 1459649 17 [])) (row 1498269 14 [1] (leaf 1491361 19 [9,17]) (leaf 1501683 10 []))) (row 1518001 9 [1,3] (row 1513509 13 [] (leaf 1511427 15 [1,14]) (leaf 1513517 16 [4,12])) (row 1521983 13 [2,4] (leaf 1519711 23 [15]) (leaf 1523107 15 [])))) (row 1661041 11 [] (row 1572511 27 [5,7] (row 1566847 17 [] (leaf 1564481 17 []) (leaf 1568767 26 [5,17])) (row 1572663 22 [20,22] (leaf 1572607 17 [13]) (leaf 1572861 19 [1,9,11,19]))) (row 1713501 25 [3,5,23] (row 1705841 13 [] (leaf 1663889 14 [4]) (leaf 1712287 10 [1])) (row 1736191 19 [7] (leaf 1714477 19 []) (leaf 1737327 11 [])))))
private def rowTree85 : Cache := (row 1906391 15 [14] (row 1793983 21 [3] (row 1784513 20 [18] (row 1780003 18 [7] (leaf 1755583 16 [3]) (leaf 1780007 15 [12])) (row 1793683 9 [3] (leaf 1787113 11 [3,11]) (leaf 1793829 15 [1,3]))) (row 1816063 20 [] (row 1812667 11 [] (leaf 1801873 18 []) (leaf 1814431 22 [11,17])) (row 1906383 12 [3,6,7,10] (leaf 1818217 14 []) (leaf 1906389 20 [4,7,15])))) (row 2002509 11 [5,8] (row 1994623 23 [7,11] (row 1907701 23 [3,11] (leaf 1906413 19 [8,14,15]) (leaf 1953261 17 [3])) (row 2002409 16 [4] (leaf 2002171 24 [5,9]) (leaf 2002463 16 []))) (row 2011171 13 [1,5] (row 2008063 16 [7,11] (leaf 2007913 28 []) (leaf 2010851 12 [])) (row 2013559 19 [3,9,15] (leaf 2013457 17 [9,13]) .nil))))
private def rowTree42 : Cache := row 1752767 26 [] rowTree84 rowTree85
private def rowTree86 : Cache := (row 2373247 23 [1] (row 2243713 13 [3,11] (row 2080387 27 [5,13] (row 2029567 25 [5] (leaf 2018287 13 []) (leaf 2031103 20 [3])) (row 2141551 14 [3,5] (leaf 2096893 27 []) (leaf 2188119 12 [1,7,9,12]))) (row 2330371 8 [1] (row 2259871 24 [15] (leaf 2251771 13 [3,5]) (leaf 2260967 18 [10,12])) (row 2348131 16 [1,3] (leaf 2330611 21 [5,15]) (leaf 2349019 12 [])))) (row 2544567 9 [] (row 2530831 11 [9] (row 2463507 11 [8] (leaf 2405791 26 [1,9,13,25]) (leaf 2520823 14 [3])) (row 2543501 13 [] (leaf 2541883 20 []) (leaf 2543589 20 [13]))) (row 2633417 9 [4] (row 2578871 11 [2] (leaf 2557117 11 [1]) (leaf 2633091 17 [1,9,13,14])) (row 2653613 19 [6] (leaf 2633469 14 [7]) .nil))))
private def rowTree87 : Cache := (row 3022473 10 [] (row 2909209 17 [13] (row 2899341 17 [9,15,17] (row 2885741 11 [] (leaf 2654111 17 []) (leaf 2894711 16 [])) (row 2901289 14 [3,9] (leaf 2901127 13 []) (leaf 2901947 10 [6]))) (row 2991103 18 [3,11] (row 2919689 14 [8] (leaf 2911411 18 [1]) (leaf 2920417 10 [])) (row 3006097 24 [5] (leaf 3003801 9 [1,2,3]) (leaf 3014633 17 [2,10])))) (row 3039457 17 [5,17] (row 3027263 8 [2] (row 3022853 11 [2,8] (leaf 3022727 11 [4]) (leaf 3027047 17 [4])) (row 3035737 11 [] (leaf 3033451 22 []) (leaf 3036041 8 []))) (row 3120643 16 [] (row 3046269 19 [] (leaf 3044347 19 [5,9]) (leaf 3120517 9 [1])) (row 3121087 19 [] (leaf 3120771 15 [3,11,13,14]) .nil))))
private def rowTree43 : Cache := row 2653719 11 [3,4,5] rowTree86 rowTree87
private def rowTree21 : Cache := row 2018231 17 [14] rowTree42 rowTree43
private def rowTree10 : Cache := row 1450291 12 [1] rowTree20 rowTree21
private def rowTree88 : Cache := (row 3438583 18 [] (row 3396577 15 [1] (row 3145341 18 [1,7,18] (row 3137153 14 [6,10,14] (leaf 3135487 14 [5]) (leaf 3145327 16 [9])) (row 3145721 20 [6] (leaf 3145719 24 [1,11,13]) (leaf 3375917 14 [2,12]))) (row 3427461 17 [1,3] (row 3411601 13 [] (leaf 3398139 10 [3]) (leaf 3423521 22 [18])) (row 3438223 10 [] (leaf 3428881 11 []) (leaf 3438569 15 [8])))) (row 3530623 29 [23] (row 3474651 13 [2] (row 3471487 22 [5,9] (leaf 3444367 20 [1]) (leaf 3471847 15 [5])) (row 3511169 19 [] (leaf 3485659 23 [1,15]) (leaf 3530321 15 [6]))) (row 3559991 15 [10] (row 3559683 14 [] (leaf 3538917 22 [2,6,9,12]) (leaf 3559937 11 [2,4])) (row 3587439 12 [] (leaf 3587293 18 []) (leaf 3587657 18 [6,12])))))
private def rowTree89 : Cache := (row 4091719 12 [1] (row 3811361 10 [] (row 3628613 18 [] (row 3589463 15 [6,10] (leaf 3587711 19 []) (leaf 3623299 10 [])) (row 3760217 21 [12,16] (leaf 3692443 15 [15]) (leaf 3782511 9 [2,6]))) (row 4004437 14 [] (row 3815397 15 [1,4,6,8,9] (leaf 3812829 14 [3,5]) (leaf 3815401 16 [])) (row 4036581 11 [11] (leaf 4022237 15 [4,6,10,12]) (leaf 4063201 26 [1])))) (row 4486633 16 [] (row 4376237 14 [4,8] (row 4357391 14 [2] (leaf 4194271 28 [3,15]) (leaf 4376233 19 [])) (row 4483607 20 [16,18] (leaf 4482953 14 [4,6,10]) (leaf 4486529 10 [8]))) (row 4507241 18 [6] (row 4502731 20 [3,15] (leaf 4492447 12 []) (leaf 4502819 20 [12])) (row 4632799 21 [] (leaf 4597759 15 [1,7,9]) .nil))))
private def rowTree44 : Cache := row 3587707 18 [5,17] rowTree88 rowTree89
private def rowTree90 : Cache := (row 5117523 11 [3] (row 4811647 23 [] (row 4696891 16 [5,13,15] (row 4634593 21 [] (leaf 4634551 24 [5,9,17,19]) (leaf 4656709 20 [5])) (row 4811263 21 [] (leaf 4746493 24 [7]) (leaf 4811581 22 [1,5]))) (row 5067169 16 [] (row 4988161 6 [1,3] (leaf 4849627 19 [17]) (leaf 5044059 23 [3,12,16,21])) (row 5086979 16 [] (leaf 5083711 16 [15]) (leaf 5087227 23 [1,13])))) (row 5266749 12 [7,11,12] (row 5154311 20 [14] (row 5140503 8 [2] (leaf 5137317 10 [6,9]) (leaf 5140557 9 [1])) (row 5262597 12 [6] (leaf 5258087 22 [10,18]) (leaf 5264911 9 []))) (row 5810491 19 [7,13,19] (row 5307647 9 [] (leaf 5266917 15 [1,8,9,12]) (leaf 5798609 10 [4,8])) (row 5835007 16 [] (leaf 5822821 13 [9]) .nil))))
private def rowTree91 : Cache := (row 6241161 15 [1,3,9] (row 6028553 14 [] (row 5983869 9 [] (row 5840873 11 [8] (leaf 5840183 13 [2,4,6,8]) (leaf 5978143 21 [7])) (row 6007227 11 [4,10] (leaf 6004003 15 []) (leaf 6011827 19 []))) (row 6088701 15 [1,7,10,13] (row 6042241 14 [1,9] (leaf 6041741 11 []) (leaf 6054071 16 [])) (row 6152191 12 [3,5,11] (leaf 6093309 13 [7,11,13]) (leaf 6240907 26 [17])))) (row 6793123 14 [] (row 6290681 22 [] (row 6290047 33 [1] (leaf 6267367 18 [5]) (leaf 6290679 17 [1,9,11])) (row 6660593 14 [4,12] (leaf 6291437 27 [6,10,18]) (leaf 6793109 7 []))) (row 6848419 10 [5] (row 6840553 8 [] (leaf 6793153 22 [3,7]) (leaf 6841001 15 [2])) (row 6877111 16 [3,9] (leaf 6856677 18 [10]) .nil))))
private def rowTree45 : Cache := row 5835457 19 [] rowTree90 rowTree91
private def rowTree22 : Cache := row 4632871 19 [1,3,15,19] rowTree44 rowTree45
private def rowTree92 : Cache := (row 7250779 14 [3,5,11] (row 7022591 21 [6] (row 6943711 12 [1,11] (row 6898613 23 [14,16,20] (leaf 6888733 18 [7]) (leaf 6942967 26 [13])) (row 6970541 15 [2,14] (leaf 6946763 11 [10]) (leaf 6971317 16 [9]))) (row 7119743 13 [2] (row 7076997 19 [2,6] (leaf 7076863 31 [15,31]) (leaf 7119741 8 [6])) (row 7179881 14 [] (leaf 7120031 12 []) (leaf 7201027 12 [])))) (row 8010143 18 [8] (row 7630767 8 [2] (row 7625529 15 [4,7] (leaf 7527557 11 [4,6]) (leaf 7625649 13 [8])) (row 7995331 11 [5] (leaf 7818957 20 [4,6,14]) (leaf 7995391 25 [1,5,11,19,21]))) (row 8062849 13 [3,9] (row 8044367 10 [] (leaf 8028667 20 []) (leaf 8059801 23 [])) (row 8072851 14 [5] (leaf 8063009 19 [12]) (leaf 8073151 12 [3])))))
private def rowTree93 : Cache := (row 9036353 15 [6] (row 8183401 14 [13] (row 8126401 16 [1] (row 8123383 22 [] (leaf 8117281 21 [17]) (leaf 8125441 16 [])) (row 8160091 18 [1] (leaf 8126431 29 [1,3,5,15,17,19,25,27,29]) (leaf 8164531 15 []))) (row 8984527 12 [1,5] (row 8967089 15 [4,8] (leaf 8684133 11 [2,4,10,11]) (leaf 8972653 13 [3])) (row 9004927 20 [] (leaf 8996863 17 [11]) (leaf 9009353 13 [])))) (row 9265741 13 [3,13] (row 9043899 10 [5,9] (row 9039607 13 [] (leaf 9037663 16 []) (leaf 9043871 21 [6])) (row 9239899 15 [3,15] (leaf 9187561 15 [3]) (leaf 9258913 19 [7,15,19]))) (row 9396187 11 [1] (row 9386743 15 [3] (leaf 9266839 13 [7]) (leaf 9392521 17 [5,13,17])) (row 9568183 22 [] (leaf 9492991 21 [15]) .nil))))
private def rowTree46 : Cache := row 8107921 15 [3,11] rowTree92 rowTree93
private def rowTree94 : Cache := (row 10174453 20 [3,7] (row 10120531 16 [] (row 9960737 11 [] (row 9623167 22 [13] (leaf 9623161 20 [3,7,13]) (leaf 9698107 23 [1,5])) (row 10086647 18 [2,8] (leaf 9984829 9 [5]) (leaf 10087991 14 []))) (row 10166081 16 [] (row 10134209 19 [] (leaf 10122961 25 [7]) (leaf 10162687 15 [9])) (row 10172601 8 [3] (leaf 10167551 16 []) (leaf 10174441 15 [])))) (row 10525247 13 [2,10] (row 10315707 9 [2] (row 10234803 11 [11] (leaf 10226789 9 []) (leaf 10305329 10 [8])) (row 10417091 13 [6,10] (leaf 10380367 9 [9]) (leaf 10491029 17 []))) (row 10616303 11 [10] (row 10551311 10 [] (leaf 10533507 10 [6]) (leaf 10614861 18 [3,15])) (row 10616831 14 [] (leaf 10616751 6 []) .nil))))
private def rowTree95 : Cache := (row 12081959 22 [8] (row 12007273 17 [] (row 11637313 19 [7] (row 11581183 14 [] (leaf 11545517 9 [2]) (leaf 11605221 24 [3,6,7,18])) (row 11681723 19 [8,18] (leaf 11669443 16 [3]) (leaf 11964289 15 [1,7]))) (row 12050431 27 [1] (row 12029753 15 [2] (leaf 12015027 9 [2]) (leaf 12048961 19 [1,17,19])) (row 12058531 21 [15] (leaf 12057083 15 [2,10]) (leaf 12058601 17 [])))) (row 12534271 16 [13] (row 12177401 10 [] (row 12142987 19 [1] (leaf 12130831 15 []) (leaf 12177343 14 [])) (row 12474893 18 [] (leaf 12474367 15 []) (leaf 12484543 14 []))) (row 12582813 17 [7,8] (row 12580093 24 [] (leaf 12535807 16 [9]) (leaf 12581357 16 [])) (row 13466699 20 [4,20] (leaf 13288291 12 []) .nil))))
private def rowTree47 : Cache := row 11422339 12 [5] rowTree94 rowTree95
private def rowTree23 : Cache := row 9621943 20 [] rowTree46 rowTree47
private def rowTree11 : Cache := row 6888001 10 [] rowTree22 rowTree23
private def rowTree5 : Cache := row 3128771 10 [] rowTree10 rowTree11
private def rowTree2 : Cache := row 632341 12 [] rowTree4 rowTree5
private def rowTree96 : Cache := (row 13942783 17 [] (row 13775269 14 [3] (row 13708007 25 [2,10] (row 13586401 17 [3,5] (leaf 13572703 9 []) (leaf 13637641 15 [])) (row 13743553 20 [7,19] (leaf 13713327 19 [12]) (leaf 13752689 14 []))) (row 13889783 18 [4,12] (row 13837519 13 [3,5] (leaf 13795897 20 [1]) (leaf 13887421 18 [])) (row 13898397 12 [1,9] (leaf 13891883 9 []) (leaf 13915009 11 [])))) (row 14136803 17 [16] (row 14043103 14 [] (row 14024597 24 [4,16] (leaf 14022991 14 [3]) (leaf 14024671 23 [1,3,7])) (row 14044663 21 [] (leaf 14044549 14 [13]) (leaf 14045167 25 [1,5,21]))) (row 14228503 12 [] (row 14155667 19 [] (leaf 14153967 19 [1,6,10]) (leaf 14155749 19 [13,16])) (row 14239479 13 [] (leaf 14229389 14 [8]) (leaf 14240047 14 [9])))))
private def rowTree97 : Cache := (row 16062551 14 [2,10] (row 15261507 10 [1] (row 14546291 20 [14,18] (row 14397353 12 [6] (leaf 14351863 14 []) (leaf 14493307 11 [])) (row 15040027 13 [1] (leaf 14921779 9 [3]) (leaf 15130021 15 [9]))) (row 16018129 15 [5] (row 15635943 12 [4] (leaf 15625097 13 [2]) (leaf 15990781 14 [])) (row 16020271 9 [] (leaf 16020161 15 [6,14]) (leaf 16057297 22 [21])))) (row 16145629 15 [5,15] (row 16121761 18 [9] (row 16108399 20 [1] (leaf 16086701 11 []) (leaf 16108471 19 [17])) (row 16123903 27 [] (leaf 16121887 19 [1,9,13]) (leaf 16144461 8 [3]))) (row 16248823 28 [] (row 16233571 22 [] (leaf 16216027 15 [13]) (leaf 16248703 22 [7])) (row 16252801 21 [17] (leaf 16250851 17 [17]) .nil))))
private def rowTree48 : Cache := row 14240183 14 [] rowTree96 rowTree97
private def rowTree98 : Cache := (row 18034747 13 [1] (row 17506371 10 [] (row 16646017 24 [1,9] (row 16320181 18 [3,5,7] (leaf 16252897 19 [1]) (leaf 16367579 13 [])) (row 17431473 9 [4,6] (leaf 16777183 31 []) (leaf 17505021 12 []))) (row 17993537 13 [4] (row 17934431 18 [6] (leaf 17934429 16 []) (leaf 17979697 11 [1])) (row 18014167 26 [13] (leaf 18012009 9 [1]) (leaf 18020201 7 [2,6])))) (row 18792337 9 [5] (row 18374131 16 [3,15] (row 18075391 14 [11] (leaf 18068243 7 [2]) (leaf 18087743 20 [])) (row 18489307 9 [9] (leaf 18478651 17 [3,9]) (leaf 18538423 8 [7]))) (row 19396213 23 [] (row 19134103 20 [7] (leaf 18986881 21 [3]) (leaf 19396177 18 [5])) (row 20176109 15 [] (leaf 19398619 21 [13]) .nil))))
private def rowTree99 : Cache := (row 24100861 29 [17] (row 21233503 19 [] (row 21067649 14 [] (row 20617171 16 [1] (leaf 20549349 14 [4,12]) (leaf 20828891 13 [])) (row 21230589 16 [13] (leaf 21067749 15 [1,7,9,11]) (leaf 21230591 14 []))) (row 23299729 16 [11,15] (row 23091011 12 [6] (leaf 21233637 14 []) (leaf 23194363 13 [3,11])) (row 24096451 19 [13,19] (leaf 23928577 14 [1,13]) (leaf 24097921 20 [])))) (row 24286051 18 [7] (row 24164417 16 [] (row 24117179 24 [] (leaf 24114281 17 []) (leaf 24162997 21 [])) (row 24179657 15 [6,8] (leaf 24179403 11 [2,4]) (leaf 24190753 9 [3,7]))) (row 24370149 15 [11] (row 24351843 10 [3] (leaf 24315521 11 [6]) (leaf 24369727 17 [])) (row 24948263 11 [2] (leaf 24373247 18 [2]) .nil))))
private def rowTree49 : Cache := row 20310097 12 [] rowTree98 rowTree99
private def rowTree24 : Cache := row 16252861 33 [] rowTree48 rowTree49
private def rowTree100 : Cache := (row 27202257 17 [] (row 25100287 32 [1] (row 25034561 10 [] (row 24966041 13 [] (leaf 24952831 18 []) (leaf 24966167 11 [4,10])) (row 25079311 12 [] (leaf 25072651 15 [1,3]) (leaf 25083391 17 [5]))) (row 26928991 12 [] (row 26622151 20 [7] (leaf 25161727 18 []) (leaf 26876911 20 [7,9])) (row 27172757 15 [2,4,10] (leaf 27014107 18 []) (leaf 27201719 12 [4])))) (row 27775681 10 [1] (row 27416421 10 [9] (row 27398177 11 [] (leaf 27273811 11 [3]) (leaf 27415937 13 [])) (row 27591427 18 [] (leaf 27503699 7 []) (leaf 27591793 12 []))) (row 28045877 12 [4] (row 27796721 11 [] (leaf 27787211 12 [6]) (leaf 27796793 13 [4,6,10])) (row 28049407 19 [1] (leaf 28049341 19 []) (leaf 28086939 13 [7,8])))))
private def rowTree101 : Cache := (row 28986577 14 [5] (row 28311471 25 [3,9,18,21] (row 28224463 10 [] (row 28090333 14 [11] (leaf 28089343 15 [7]) (leaf 28114109 15 [])) (row 28307987 16 [2,16] (leaf 28306367 21 [2,6,12,14]) (leaf 28308069 18 [13]))) (row 28699439 12 [] (row 28480063 11 [] (leaf 28478973 9 []) (leaf 28594903 19 [11])) (row 28704549 11 [5] (leaf 28703743 10 []) (leaf 28794323 13 [])))) (row 32243773 16 [7,15] (row 32036131 13 [] (row 30498243 13 [2,7,10] (leaf 29092027 19 [9]) (leaf 30523013 16 [16])) (row 32129023 17 [] (leaf 32037147 18 []) (leaf 32216797 18 [9]))) (row 32493697 24 [9] (row 32286951 8 [3] (leaf 32251777 15 [13]) (leaf 32292791 19 [])) (row 32505727 25 [] (leaf 32501857 13 [1]) .nil))))
private def rowTree50 : Cache := row 28088971 17 [7,11] rowTree100 rowTree101
private def rowTree102 : Cache := (row 36778057 8 [1] (row 35892867 14 [1,4,8,9,10] (row 33292033 22 [] (row 32735167 12 [5,9] (leaf 32505793 13 []) (leaf 33288097 18 [])) (row 33554167 28 [5] (leaf 33548287 30 []) (leaf 35868229 13 [7]))) (row 36021847 13 [] (row 35983249 17 [1] (leaf 35939209 8 [5]) (leaf 36020353 14 [])) (row 36146883 12 [4,8] (leaf 36143941 17 [5]) (leaf 36151293 18 [2,11,14])))) (row 38792539 18 [1,9,15] (row 37076773 22 [] (row 37063681 22 [] (leaf 37062967 14 []) (leaf 37067647 18 [1,13])) (row 38272951 20 [5,7,15] (leaf 38268133 18 []) (leaf 38273023 21 [19]))) (row 40345117 13 [] (row 39932393 9 [2] (leaf 38797201 20 [3,7]) (leaf 40211089 13 [])) (row 40351837 13 [] (leaf 40346587 12 []) .nil))))
private def rowTree103 : Cache := (row 46181999 23 [8] (row 41124021 16 [7] (row 40670143 14 [] (row 40668737 21 [8] (leaf 40650751 10 [1,7]) (leaf 40669567 18 [])) (row 40912923 10 [7] (leaf 40670207 13 []) (leaf 41123889 9 [3,7]))) (row 42106381 8 [7] (row 41325807 12 [2,6] (leaf 41230659 10 [5]) (leaf 41964161 8 [2])) (row 42133989 18 [] (leaf 42123713 15 [10]) (leaf 42135501 12 [1,6])))) (row 48103057 22 [] (row 46680041 10 [6] (row 46388653 9 [] (leaf 46315249 19 []) (leaf 46535971 21 [1,11])) (row 47848901 11 [] (leaf 46715369 12 []) (leaf 48021371 12 []))) (row 48329087 10 [10] (row 48228539 15 [] (leaf 48228331 18 [11]) (leaf 48328097 11 [2])) (row 48363839 12 [] (leaf 48358679 10 []) .nil))))
private def rowTree51 : Cache := row 40352471 13 [] rowTree102 rowTree103
private def rowTree25 : Cache := row 32505763 16 [] rowTree50 rowTree51
private def rowTree12 : Cache := row 24948607 17 [5] rowTree24 rowTree25
private def rowTree104 : Cache := (row 50200193 22 [2,8] (row 49891381 20 [11] (row 48700713 8 [2] (row 48695561 16 [14] (leaf 48631777 15 [1]) (leaf 48698731 21 [9])) (row 48740287 13 [1] (leaf 48709567 14 [9]) (leaf 48746469 12 []))) (row 50063201 15 [] (row 49938051 11 [6] (leaf 49929161 10 []) (leaf 49938431 19 [])) (row 50138623 14 [] (leaf 50137111 20 [3,11,13,15]) (leaf 50142241 18 [15])))) (row 54345407 11 [] (row 50331549 17 [1,16] (row 50200573 23 [] (leaf 50200543 19 []) (leaf 50320351 22 [5,9,11])) (row 53854821 16 [3,11] (leaf 53244229 13 [1]) (leaf 54345223 15 [7]))) (row 54832031 14 [] (row 54798309 15 [] (leaf 54587521 12 [7]) (leaf 54832027 15 [])) (row 55015423 20 [] (leaf 54867601 19 [5,11,19]) (leaf 55016887 16 [])))))
private def rowTree105 : Cache := (row 57189733 12 [7,11] (row 56165687 9 [2] (row 56098303 26 [] (row 55660417 13 [] (leaf 55567691 11 []) (leaf 56091647 14 [])) (row 56098709 22 [] (leaf 56098687 22 [1]) (leaf 56098813 21 [7]))) (row 56608001 11 [6] (row 56180609 19 [] (leaf 56170449 15 [7,12,13]) (leaf 56491601 8 [])) (row 56960643 12 [] (leaf 56616111 15 [3,15]) (leaf 56960951 13 [6])))) (row 64074167 13 [] (row 58182907 19 [1] (row 57409463 19 [2,8,12] (leaf 57397783 18 [3]) (leaf 58006231 18 [])) (row 63963007 14 [1,5] (leaf 60531389 14 []) (leaf 64071881 13 [10]))) (row 64502791 20 [15] (row 64081079 9 [8] (leaf 64077669 13 [5,11]) (leaf 64239067 7 [])) (row 64569473 8 [] (leaf 64503427 20 [1,13]) .nil))))
private def rowTree52 : Cache := row 55175881 12 [] rowTree104 rowTree105
private def rowTree106 : Cache := (row 71727247 14 [9] (row 65011447 19 [5,9] (row 64979203 11 [] (row 64930057 11 [1,5] (leaf 64585727 16 [2]) (leaf 64946143 19 [15])) (row 65003683 13 [3] (leaf 64983427 20 [13]) (leaf 65003713 17 [7]))) (row 67108351 29 [3,15] (row 66576067 16 [5] (leaf 66572383 28 []) (leaf 66584449 22 [])) (row 69717841 10 [] (leaf 68529631 13 [3]) (leaf 69717889 12 [11])))) (row 73546843 13 [] (row 72286411 15 [1] (row 71878903 13 [] (leaf 71785607 11 [4]) (leaf 71966497 19 [17])) (row 72302583 14 [14] (leaf 72293763 17 []) (leaf 73499497 13 [5]))) (row 74579551 12 [5] (row 74125879 14 [3,7] (leaf 73801051 18 [13]) (leaf 74135293 16 [11])) (row 75093979 17 [] (leaf 75093943 15 []) .nil))))
private def rowTree107 : Cache := (row 81395623 14 [] (row 80421811 19 [1] (row 76974319 17 [3] (row 76536631 16 [9] (leaf 76528513 21 [3,19]) (leaf 76545829 20 [3,15,19])) (row 77585041 18 [9] (leaf 76985287 16 []) (leaf 79635697 15 []))) (row 80983321 19 [3] (row 80704817 18 [14] (leaf 80703547 7 []) (leaf 80939281 14 [11])) (row 81373183 15 [3,7,11] (leaf 81339007 11 []) (leaf 81395091 7 [])))) (row 93200017 19 [5,13,17] (row 92647993 12 [11] (row 84461777 11 [] (leaf 83927939 7 []) (leaf 92253181 16 [3,7])) (row 93157219 20 [5,11] (leaf 92778839 16 []) (leaf 93189007 11 []))) (row 93389377 14 [] (row 93355543 12 [] (leaf 93354073 17 [11]) (leaf 93359137 20 [])) (row 96084517 13 [] (leaf 96075043 12 [11]) .nil))))
private def rowTree53 : Cache := row 75938761 13 [9] rowTree106 rowTree107
private def rowTree26 : Cache := row 64585207 9 [] rowTree52 rowTree53
private def rowTree108 : Cache := (row 100388513 17 [2,14] (row 97492987 11 [] (row 96731319 11 [] (row 96195103 18 [] (leaf 96194737 16 []) (leaf 96468233 14 [14])) (row 97263233 14 [2,6,8,14] (leaf 96878373 9 []) (leaf 97481091 15 [14]))) (row 100138817 14 [12] (row 99876099 18 [11,13] (leaf 99864291 7 [3,6]) (leaf 99876737 18 [])) (row 100278271 18 [9] (leaf 100266031 10 []) (leaf 100335583 17 [11])))) (row 109099657 8 [] (row 100650623 13 [4,6] (row 100644861 10 [6] (leaf 100628483 8 []) (leaf 100646911 24 [7])) (row 100663097 13 [8,12] (leaf 100662501 16 [1,3,15]) (leaf 107722207 13 [13]))) (row 109714849 16 [1,5,15] (row 109591717 13 [9] (leaf 109449313 16 []) (leaf 109675649 15 [4])) (row 110591251 16 [7] (leaf 110202151 15 [3,15]) (leaf 111087583 19 [15])))))
private def rowTree109 : Cache := (row 125085573 14 [2] (row 113242111 19 [7,13,19] (row 112197373 21 [] (row 112197311 8 [] (leaf 111191043 18 [4,7,15,18]) (leaf 112197367 18 [])) (row 113225467 17 [1,13] (leaf 113114273 8 []) (leaf 113225471 16 [6]))) (row 114818853 9 [3,6] (row 114806623 17 [11] (leaf 113245317 15 [1,9]) (leaf 114818303 10 [4,8])) (row 116365813 14 [] (leaf 114819069 18 [13,17]) (leaf 122006211 9 [3])))) (row 129860113 10 [] (row 128958847 12 [5] (row 128155311 7 [6] (leaf 125087517 11 []) (leaf 128958721 13 [1,5,13])) (row 129152767 11 [1] (leaf 129006853 13 []) (leaf 129852187 11 []))) (row 133152769 15 [5,11] (row 129950473 13 [3] (leaf 129891361 20 [13,17]) (leaf 130022401 14 [5,7])) (row 143477261 11 [] (leaf 133168771 15 [11]) .nil))))
private def rowTree54 : Cache := row 111116287 14 [1,9] rowTree108 rowTree109
private def rowTree110 : Cache := (row 153064063 13 [3,7,11] (row 148270519 14 [] (row 146993047 15 [1,9,13] (row 144605171 14 [] (leaf 144572821 17 [1]) (leaf 144702463 13 [])) (row 148158391 12 [11] (leaf 148157473 12 []) (leaf 148158463 10 []))) (row 151869331 13 [] (row 149159011 14 [] (leaf 148972111 10 [1]) (leaf 151868251 12 [])) (row 151895047 13 [] (leaf 151887871 13 [1]) (leaf 153047683 23 [])))) (row 160624489 10 [] (row 153976831 16 [] (row 153933463 10 [] (leaf 153073189 20 [5]) (leaf 153970591 21 [3])) (row 155188027 17 [] (leaf 155170303 15 [7]) (leaf 157545189 10 []))) (row 162119809 10 [] (row 160845457 14 [] (leaf 160843621 11 [7]) (leaf 161409861 16 [2])) (row 167857793 13 [12] (leaf 162673477 11 []) .nil))))
private def rowTree111 : Cache := (row 193434589 8 [] (row 186399667 19 [] (row 169860863 12 [2] (row 169831269 26 [8] (leaf 168541827 9 [9]) (leaf 169848387 13 [4])) (row 183288241 15 [11] (leaf 169868799 12 [1]) (leaf 185532817 12 [1]))) (row 192389107 20 [13] (row 190650367 17 [] (leaf 186733153 13 [3]) (leaf 192127363 11 [11])) (row 192805441 19 [3,5] (leaf 192413329 17 [1]) (leaf 193315361 14 [])))) (row 200555743 15 [3] (row 199621133 14 [6,8,12] (row 194526083 13 [] (leaf 193458689 11 []) (leaf 194838429 11 [9])) (row 199753347 9 [2] (leaf 199708897 14 [13]) (leaf 199753471 12 []))) (row 201281407 16 [5] (row 200800771 17 [5,9,13] (leaf 200776643 20 [14]) (leaf 200801921 16 [14])) (row 201325053 11 [2] (leaf 201325001 15 [2]) .nil))))
private def rowTree55 : Cache := row 168504489 14 [7] rowTree110 rowTree111
private def rowTree27 : Cache := row 143757937 14 [13] rowTree54 rowTree55
private def rowTree13 : Cache := row 96186913 15 [] rowTree26 rowTree27
private def rowTree6 : Cache := row 48365661 17 [5,13] rowTree12 rowTree13
private def rowTree112 : Cache := (row 226450933 16 [] (row 222232447 16 [5] (row 219331341 9 [1,6] (row 217614627 13 [2,9,10] (leaf 217163669 12 []) (leaf 219182443 18 [])) (row 219918913 26 [] (leaf 219413637 23 [16]) (leaf 220068209 10 []))) (row 223056461 7 [2] (row 222437599 13 [] (leaf 222232573 13 [7,11]) (leaf 222601409 19 [12])) (row 225939251 18 [] (leaf 224681983 12 []) (leaf 225967697 12 [6,8])))) (row 229609893 8 [] (row 226490687 12 [2] (row 226464767 11 [] (leaf 226456577 14 []) (leaf 226490633 12 [8,12])) (row 227835841 12 [] (leaf 226491767 12 []) (leaf 229585539 14 [1,5]))) (row 232024927 11 [5] (row 229637851 12 [1] (leaf 229637487 8 []) (leaf 230129041 16 [1,9])) (row 255311743 18 [7] (leaf 244184517 13 [10,12]) (leaf 256310757 14 [10])))))
private def rowTree113 : Cache := (row 286910441 10 [] (row 258342911 11 [2] (row 257950081 11 [] (row 257755009 11 [] (leaf 257735479 10 []) (leaf 257917441 12 [9])) (row 258340941 7 [1] (leaf 258305921 14 []) (leaf 258342907 13 [5]))) (row 260046847 20 [] (row 259979263 16 [7] (leaf 259752001 11 []) (leaf 260045791 20 [5,9,11,17])) (row 280062219 12 [4,5] (leaf 266305411 18 [1,17]) (leaf 280077411 14 [5,13])))) (row 306181783 15 [] (row 300565171 15 [3,5] (row 289145641 14 [1] (leaf 287515507 10 [1]) (leaf 297944221 21 [11,17])) (row 303792127 15 [] (leaf 303775741 13 [3,7,11]) (leaf 306151423 27 []))) (row 321252643 11 [3] (row 307945471 14 [7] (leaf 307907881 10 [5,7]) (leaf 310377607 14 [])) (row 323907169 11 [] (leaf 322819141 13 [5]) .nil))))
private def rowTree56 : Cache := row 256310783 10 [] rowTree112 rowTree113
private def rowTree114 : Cache := (row 385565281 15 [3,7,13] (row 373722929 12 [4,8,12] (row 339726333 10 [] (row 337008851 12 [] (leaf 325361637 22 [4,18]) (leaf 339662511 17 [14])) (row 371367571 8 [] (leaf 371075931 10 [6,7]) (leaf 373561921 11 [7]))) (row 384303103 22 [] (row 384253993 10 [3] (leaf 373816831 10 []) (leaf 384302371 10 [])) (row 384826291 17 [] (leaf 384780049 15 [3,7]) (leaf 384826657 28 [9])))) (row 401554051 13 [] (row 399450497 10 [4] (row 389916671 25 [] (leaf 385875209 12 []) (leaf 399195053 9 [])) (row 399506313 10 [3,4,10] (leaf 399458307 9 []) (leaf 401208331 14 [5,11]))) (row 434326561 10 [3] (row 402650111 16 [10] (leaf 402603647 10 []) (leaf 430838567 12 [2])) (row 438385697 15 [] (leaf 434764831 13 [5]) .nil))))
private def rowTree115 : Cache := (row 452983941 25 [3,5,17] (row 449445343 18 [] (row 445865947 14 [9] (row 444269101 11 [7] (leaf 440878849 10 []) (leaf 444397567 13 [])) (row 448786997 12 [10] (leaf 448784383 23 [11,23]) (leaf 449442459 9 []))) (row 452901887 14 [8,12] (row 452402723 14 [4,8,14] (leaf 449445823 11 []) (leaf 452885507 11 [])) (row 452962303 13 [] (leaf 452928887 16 [16]) (leaf 452968447 17 [])))) (row 519503011 17 [7,15] (row 459275701 16 [3,5] (row 459219713 12 [] (leaf 459124363 17 []) (leaf 459274901 18 [14])) (row 514846333 17 [7] (leaf 465463441 14 [1,3]) (leaf 516610999 12 []))) (row 519962623 17 [3,11] (row 519825433 12 [7] (leaf 519568417 18 []) (leaf 519958657 15 [1])) (row 520092673 14 [3] (leaf 520022017 10 [5]) .nil))))
private def rowTree57 : Cache := row 438827247 11 [] rowTree114 rowTree115
private def rowTree28 : Cache := row 325345483 8 [7] rowTree56 rowTree57
private def rowTree116 : Cache := (row 607576063 13 [3] (row 578416323 12 [6,7] (row 560125331 14 [] (row 536866807 21 [17] (leaf 532672417 20 []) (leaf 557733937 13 [])) (row 575737489 17 [1] (leaf 573817961 13 []) (leaf 578291281 11 [7,11]))) (row 588450169 11 [] (row 588365473 13 [] (leaf 578807743 16 []) (leaf 588374617 12 [])) (row 607551103 14 [7] (leaf 593006959 10 []) (leaf 607551487 10 [])))) (row 650723247 24 [2,6] (row 620755771 17 [5,7,17] (row 612366631 16 [] (leaf 612228103 15 []) (leaf 615807571 13 [1])) (row 650719231 19 [5,11] (leaf 650604177 9 [5]) (leaf 650721857 14 [4,10]))) (row 765202303 20 [3,11] (row 657982629 11 [4] (leaf 650723327 10 []) (leaf 747122371 7 [])) (row 768604009 17 [5] (leaf 765716759 10 [4]) (leaf 769559731 14 [9])))))
private def rowTree117 : Cache := (row 805300211 9 [] (row 798916233 9 [2,3,8] (row 771745841 9 [2] (row 771610601 9 [] (leaf 771226177 14 []) (leaf 771649537 17 [17])) (row 798355423 10 [3] (leaf 774917763 10 []) (leaf 798835969 15 [5]))) (row 802224127 15 [] (row 799012499 20 [] (leaf 798916487 10 [2,6]) (leaf 799014911 14 [10])) (row 803110019 11 [] (leaf 803102977 12 []) (leaf 804978721 17 [])))) (row 882925297 14 [] (row 879681463 17 [7] (row 877329819 18 [15] (leaf 805304831 17 [6]) (leaf 877654629 12 [9])) (row 880279529 11 [] (leaf 880272763 13 []) (leaf 881756809 17 []))) (row 898884891 9 [7] (row 891731857 13 [1] (leaf 889190699 8 [4,8]) (leaf 898761601 15 [])) (row 905803749 20 [3,12,15] (leaf 904918499 10 []) .nil))))
private def rowTree58 : Cache := row 771129091 12 [7] rowTree116 rowTree117
private def rowTree118 : Cache := (row 1040179177 12 [] (row 1033106257 12 [] (row 928710619 13 [] (row 918454269 13 [5] (leaf 905962747 14 []) (leaf 921417953 13 [2,4])) (row 1031669641 8 [1,3,7] (leaf 1000684511 17 []) (leaf 1032056737 14 [1]))) (row 1038999817 8 [] (row 1033232383 12 [] (leaf 1033214341 9 [1,3,7]) (leaf 1033371621 9 [7,9])) (row 1039135843 16 [] (leaf 1039010977 9 []) (leaf 1039786243 8 [])))) (row 1156840001 13 [10] (row 1147802177 10 [2] (row 1073733343 26 [15] (leaf 1073602561 14 [1]) (leaf 1147783201 7 [])) (row 1151474977 15 [1] (leaf 1147803583 9 []) (leaf 1152650563 14 [7]))) (row 1224512503 13 [] (row 1186458853 14 [3] (leaf 1186164079 8 [1]) (leaf 1215159241 12 [9])) (row 1224596353 17 [] (leaf 1224579073 9 [3]) .nil))))
private def rowTree119 : Cache := (row 1542443527 11 [] (row 1295738641 15 [1] (row 1231764991 18 [13] (row 1231764607 16 [] (leaf 1224734431 17 []) (leaf 1231764727 15 [])) (row 1241504179 14 [] (leaf 1241286619 13 [1]) (leaf 1291278977 9 []))) (row 1530404737 16 [1,5,13] (row 1487672611 12 [11] (leaf 1358905341 14 [2,7]) (leaf 1524923671 9 [1])) (row 1539297457 17 [13] (leaf 1539166753 11 []) (leaf 1542265537 12 [])))) (row 1604445943 8 [] (row 1558358401 14 [] (row 1543492073 15 [6] (leaf 1542450883 13 []) (leaf 1556216833 11 [3,7])) (row 1597671811 15 [11] (leaf 1559887869 8 []) (leaf 1597832463 8 [2]))) (row 1610251231 15 [5] (row 1604842507 13 [] (leaf 1604452351 10 []) (leaf 1606405793 13 [8])) (row 1610416127 12 [2] (leaf 1610283007 15 []) .nil))))
private def rowTree59 : Cache := row 1224734359 14 [] rowTree118 rowTree119
private def rowTree29 : Cache := row 905962509 20 [3,5,12,15] rowTree58 rowTree59
private def rowTree14 : Cache := row 532610821 14 [5,13] rowTree28 rowTree29
private def rowTree120 : Cache := (row 1795157887 19 [17] (row 1755763231 10 [1,7] (row 1746691987 7 [] (row 1740916889 18 [8] (leaf 1705107841 17 [3,5,11]) (leaf 1745431231 13 [1,9])) (row 1754869889 12 [4] (leaf 1753545861 7 []) (leaf 1755309069 8 [5]))) (row 1765850227 11 [1] (row 1759362853 14 [] (leaf 1759174783 25 []) (leaf 1760559103 10 [])) (row 1777401343 12 [] (leaf 1765874449 15 [11]) (leaf 1778990071 9 [7])))) (row 1811628043 7 [] (row 1797780123 10 [7] (row 1795162111 14 [] (leaf 1795158581 12 []) (leaf 1797454341 9 [2,3])) (row 1807730801 15 [] (leaf 1807450633 14 []) (leaf 1811607487 17 [5]))) (row 1951733097 10 [2,5] (row 1811925503 8 [8] (leaf 1811925477 19 [1]) (leaf 1861852987 10 [])) (row 2063600521 8 [] (leaf 2061663517 15 []) (leaf 2064113347 8 [])))))
private def rowTree121 : Cache := (row 2372664193 8 [] (row 2080358881 8 [7] (row 2079326563 15 [15] (row 2075656081 13 [13] (leaf 2066737383 9 [2]) (leaf 2078020963 13 [])) (row 2079846529 12 [] (leaf 2079833983 14 [11]) (leaf 2080112641 12 [3]))) (row 2147074051 17 [1] (row 2130434143 8 [] (leaf 2080366303 12 [7]) (leaf 2130702241 19 [])) (row 2147477503 22 [15] (leaf 2147205121 17 [7]) (leaf 2147483647 24 [])))) (row 2483008987 15 [] (row 2448903073 10 [] (row 2403007291 12 [1,5,7] (leaf 2372918071 13 []) (leaf 2430205951 13 [1])) (row 2449024951 13 [1] (leaf 2449008643 14 []) (leaf 2449454191 15 [1,13]))) (row 2982400177 10 [] (row 2618051893 14 [3,7] (leaf 2602892987 16 [6,16]) (leaf 2981031007 16 [1,13])) (row 3060809347 14 [] (leaf 3060249277 9 []) .nil))))
private def rowTree60 : Cache := row 2064113473 11 [] rowTree120 rowTree121
private def rowTree122 : Cache := (row 3594908609 9 [4] (row 3221219327 13 [2,6] (row 3119116453 8 [7] (row 3077969473 14 [] (leaf 3074400643 15 []) (leaf 3084529603 10 [])) (row 3193438207 12 [1] (leaf 3193432117 11 []) (leaf 3195665947 7 [1]))) (row 3531700087 8 [] (row 3490862461 9 [1] (leaf 3440243617 12 []) (leaf 3520680193 16 [])) (row 3555172351 16 [11] (leaf 3531702289 10 [1,3,9]) (leaf 3589877761 6 [])))) (row 4132287441 12 [1,9] (row 3623871527 17 [] (row 3623719937 14 [10,14] (leaf 3623428097 15 []) (leaf 3623850953 9 [])) (row 4127202943 10 [] (leaf 3674205607 16 []) (leaf 4128227329 10 [9]))) (row 4159189249 11 [] (row 4156522561 15 [3] (leaf 4133309441 15 []) (leaf 4159168771 8 [3,7])) (row 4159689091 16 [5] (leaf 4159668223 19 []) .nil))))
private def rowTree123 : Cache := (row 5964799987 10 [] (row 4745319043 13 [7] (row 4261379209 14 [1,11] (row 4260632449 16 [] (leaf 4159971331 10 [7,9]) (leaf 4260888607 10 [])) (row 4294148101 13 [5,13] (leaf 4261412863 24 []) (leaf 4294434817 12 []))) (row 4898413441 15 [] (row 4860673921 13 [9,11] (leaf 4860664777 11 []) (leaf 4897796803 10 [3])) (row 5147054257 14 [] (leaf 4898909623 10 []) (leaf 5964281443 11 [])))) (row 6386876413 16 [7] (row 6169772641 9 [3,9] (row 6155927203 10 [] (leaf 6121618423 16 []) (leaf 6157226161 15 [])) (row 6386090677 10 [] (leaf 6184738837 12 []) (leaf 6386858143 8 []))) (row 6442431487 15 [1] (row 6425661089 19 [] (leaf 6390684577 11 []) (leaf 6440960011 17 [])) (row 6442450941 12 [5,9] (leaf 6442432509 12 [9]) .nil))))
private def rowTree61 : Cache := row 4159700983 22 [] rowTree122 rowTree123
private def rowTree30 : Cache := row 3060809473 19 [7] rowTree60 rowTree61
private def rowTree124 : Cache := (row 8522760577 12 [] (row 8248160161 12 [11] (row 7246413827 18 [6] (row 7180648063 24 [19] (leaf 7124549251 11 []) (leaf 7230965873 14 [2])) (row 7247757311 17 [] (leaf 7246429991 9 [2,6]) (leaf 7447412059 10 [1,9]))) (row 8318158873 16 [] (row 8266088421 21 [1,11,18] (leaf 8256453769 8 []) (leaf 8317330051 9 [])) (row 8319926281 12 [7] (leaf 8318329609 7 []) (leaf 8321465311 14 [1,3])))) (row 9795640321 9 [] (row 9180374197 7 [] (row 8588861443 16 [] (leaf 8588345347 16 []) (leaf 8588877823 21 [])) (row 9720307711 14 [] (leaf 9211805329 12 []) (leaf 9721320283 6 []))) (row 11929601809 12 [] (row 10294132369 10 [1,7,9] (leaf 9796817539 7 [5]) (leaf 10387471091 13 [])) (row 12297675139 9 [1] (leaf 11953980001 11 []) (leaf 12313392739 10 [])))))
private def rowTree125 : Cache := (row 18423599281 7 [1,3] (row 14495403789 14 [11,13] (row 14219214811 10 [] (row 12347805697 8 [] (leaf 12314476543 15 []) (leaf 12396357801 8 [6])) (row 14381748097 6 [5] (leaf 14379634309 10 [9]) (leaf 14494990207 10 []))) (row 16626188353 11 [3,7] (row 16496202847 12 [] (leaf 14495486111 13 []) (leaf 16496328703 13 [])) (row 17042530303 15 [] (leaf 16642930621 14 []) (leaf 17176674313 5 [])))) (row 20588264371 10 [] (row 19708239871 16 [5] (row 18505316803 12 [] (leaf 18423610291 9 []) (leaf 19437055741 7 [1,5])) (row 20588077201 11 [] (leaf 19864071859 9 [7]) (leaf 20588218129 13 [13]))) (row 24628764817 11 [5,9] (row 23718261313 17 [] (leaf 21738356747 12 []) (leaf 24590894371 8 [])) (row 24933750271 14 [3] (leaf 24679236193 15 [11]) .nil))))
private def rowTree62 : Cache := row 12314379289 13 [1,3] rowTree124 rowTree125
private def rowTree126 : Cache := (row 49797890047 17 [] (row 34355150881 10 [] (row 33025815457 9 [] (row 28722593791 12 [1,3] (leaf 25764036607 16 [1]) (leaf 28990800261 7 [5,7])) (row 33252179497 10 [] (leaf 33246352417 9 [5]) (leaf 33285860863 16 [3]))) (row 47804059777 12 [9] (row 38881230721 13 [5] (leaf 34355273761 9 []) (leaf 39187073953 12 [3,7])) (row 49358179657 8 [] (leaf 49349530177 14 [13]) (leaf 49391505409 9 [])))) (row 66571722487 11 [9] (row 57982058469 14 [12] (row 55593923683 6 [] (leaf 51528073213 12 []) (leaf 56876785663 10 [3])) (row 65985188959 10 [] (leaf 58767909121 12 []) (leaf 66537591961 7 [5]))) (row 68718821377 13 [9] (row 68706353251 14 [] (leaf 68182084489 8 []) (leaf 68710170691 11 [])) (row 78382534039 11 [7] (leaf 68718952447 13 []) .nil))))
private def rowTree127 : Cache := (row 272678404477 10 [9] (row 133119066211 14 [3,11] (row 112587176833 11 [] (row 98716384321 9 [] (leaf 79456894939 9 [3]) (leaf 103037259907 19 [])) (row 115058147301 17 [5,6,9,17] (leaf 113732742427 10 []) (leaf 117535808899 9 []))) (row 137437872127 20 [13] (row 137421389857 8 [1] (leaf 136364134561 8 []) (leaf 137422045183 12 [3])) (row 156766306231 8 [1] (leaf 156749220769 10 []) (leaf 266286399487 15 [5])))) (row 1099376361463 12 [3] (row 394796204041 15 [5] (row 274827034723 17 [] (leaf 272730423169 12 []) (leaf 274842255427 7 [])) (row 1090719859069 8 [1] (leaf 450348743233 11 []) (leaf 1099301897731 15 [9]))) (row 3158948052991 14 [] (row 2128156294177 10 [5] (leaf 1099503239167 11 []) (leaf 2199006445567 13 [])) (row 5015066460163 13 [11] (leaf 4397476016137 7 []) .nil))))
private def rowTree63 : Cache := row 79456738687 13 [] rowTree126 rowTree127
private def rowTree31 : Cache := row 25763987467 12 [] rowTree62 rowTree63
private def rowTree15 : Cache := row 6880480297 14 [1,5] rowTree30 rowTree31
private def rowTree7 : Cache := row 1610600421 9 [7] rowTree14 rowTree15
private def rowTree3 : Cache := row 201326143 11 [] rowTree6 rowTree7
private def rowTree1 : Cache := row 13571023 13 [] rowTree2 rowTree3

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

namespace OMA.ElevenPair2331

/-- The residual balance leaves 37, 23 and 31 available as children. -/
def root (parts : List ℕ) : ElevenCensusReplay.Node :=
  ⟨[37,23,31],parts,257*3^4*37*23*31,30,32⟩

end OMA.ElevenPair2331

namespace OMA.Eleven2331Large
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenPair2331

private theorem partition_large (R : Finset ℕ) (total : ∑ r ∈ R, cost r = 4)
    (large : ∃ r ∈ R, 3 ≤ cost r) :
    encode (partition R) = [4] ∨ encode (partition R) = [3,1] := by
  obtain ⟨r,hr,hl⟩ := large
  have le := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hr).trans total.le
  have pos := count_pos hr
  have high : 0 < (partition R).threes ∨ 0 < (partition R).fours := by
    change 0 < count R 3 ∨ 0 < count R 4
    rcases (show cost r = 3 ∨ cost r = 4 by omega) with h|h <;> rw [h] at pos
    · exact Or.inl pos
    · exact Or.inr pos
  have hv := (partition_value R (bounded_cost (by omega))).trans total
  generalize partition R = v at high hv ⊢
  obtain ⟨s,t,u,f,g⟩ := v
  change s+2*t+3*u+4*f+5*g=4 at hv
  change 0<u ∨ 0<f at high
  have h : (s=0 ∧ t=0 ∧ u=0 ∧ f=1 ∧ g=0) ∨ (s=1 ∧ t=0 ∧ u=1 ∧ f=0 ∧ g=0) := by
    rcases high with hu|hf
    · right; omega
    · left; omega
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide

private theorem encoded_counts {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 4)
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
    (pr : ∀ r ∈ R, 31<r ∧ r.Prime ∧ r≠2 ∧
      r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ))
    (bal : (2^a+1)*2^30*(∏ r ∈ R,(r+1))=2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r))
    (no257 : ∀r∈R, ¬257∣r+1) (total : ∑r∈R,cost r=4) (large : ∃r∈R,3≤cost r) :
    Realizes true a (root (encode (partition R))) R := by
  let parts := encode (partition R)
  have kinds := partition_large R total large
  have complete : parts.sum=4 := by rcases kinds with h|h <;> simp [parts,h]
  have positive : 0∉parts := by rcases kinds with h|h <;> simp [parts,h]
  let O := ([37,23,31] : List ℕ).toFinset
  have den : denominator 4 O=3^4*257*37*23*31 := by decide
  have state : State a 30 4 O R := by
    refine ⟨?_,fun r hr => ⟨(pr r hr).2.1,by have := (pr r hr).1; omega⟩,?_,no257,total,?_⟩
    · intro r hr
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> decide
    · apply disjoint_left.mpr
      intro r hr hR
      have lo := (pr r hR).1
      have blocked := (pr r hR).2.2.2
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact blocked (by decide)
      · omega
      · omega
    · simpa only [den] using bal
  have fixed : Disjoint (excluded true).toFinset R := by
    apply disjoint_left.mpr
    intro r hr hR
    exact (pr r hR).2.2.2 ((show (excluded true).toFinset ⊆
      ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) hr)
  change Realizes true a (root parts) R
  refine ⟨?_,?_,(by decide : ([37,23,31] : List ℕ).Nodup),positive,encoded_counts total,?_,?_,fixed,(by decide : 2≤32)⟩
  · change State a 30 parts.sum O R
    rwa [complete]
  · change 257*3^4*37*23*31=denominator parts.sum O
    rw [complete,den]; decide
  · change parts.sum≤5; omega
  · intro r hr; exact (pr r hr).1

/-- Excluding these two realized roots gives the bound 261 in the registered large-valuation case. -/
theorem from_exclusions
    (h4 : ∀ {a : ℕ} {R : Finset ℕ}, 262 ≤ a → Realizes true a (root [4]) R → False)
    (h31 : ∀ {a : ℕ} {R : Finset ℕ}, 262 ≤ a → Realizes true a (root [3,1]) R → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1.H1 := by
  refine ⟨261,?_⟩
  intro a R _ ha _ pr bal blocked total large
  have r := realized pr bal (fun p hp => (blocked p hp).2.2) total large
  exfalso
  rcases partition_large R total large with h|h <;> rw [h] at r
  · exact h4 ha r
  · exact h31 ha r

end OMA.Eleven2331Large
namespace OMA.Eleven2331Large
open ElevenPair2331

/-- Each successful guided plan excludes the corresponding exact root. -/
theorem from_guided (h4 : ∃ t, ElevenRapid.Guided.run 80 (root [4]) t = true)
    (h31 : ∃ t, ElevenRapid.Guided.run 80 (root [3,1]) t = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1.H1 := by
  obtain ⟨p4,k4⟩ := h4
  obtain ⟨p31,k31⟩ := h31
  exact from_exclusions (fun ha r => ElevenRapid.Guided.run_sound ha 80 _ p4 _ r k4)
    (fun ha r => ElevenRapid.Guided.run_sound ha 80 _ p31 _ r k31)

end OMA.Eleven2331Large

namespace OMA.ElevenGuidedChunks
private def sym (b table width fan mask escape payload : Nat) : Nat × Nat :=
  let v:=(table >>> ((b%fan)*width)) % (2^width)
  let symbol:=v%mask
  let rest:=b >>> (v/mask)
  if symbol==escape then (rest%escape, rest >>> payload) else (symbol,rest)
private def headTable : Nat := 0x635060b61939118e61735858c60480014c20639058c42729814f4163d01cc62a2f010000639014c41628828e83841860c4448001cc80635018f60531024c23629059141631850000845098e20929118d6072d01cc81480014c2073981ca61738854f4172885d041600050000938894c41800098f61729098c214800290449398dcd8053101c84162901cd42936850000635060e43741018e61a31198c60480014c20639058c42920894f4163d028641820850000639014c4162881ce8173909c84048001d160635018f6053101cc4362905914163185000082d818e208007d8d6093d0e8aa1480014c2083e061180745014f41a32860a6260005000093f014c418290d8f61921858c2148002494173d09d161531024e4562901cf8072d050000635064b2083a018e61735858c60480014c20639058c42729814f4163d01cc62836050000639014c41628824a2394206884448001cc80635018f60531020c6362905914163185000093a098e20836818d6072d01cc81480014c2073981ca61738854f4172885d041600050000839894c4193e858f61729098c21480020a8183089cd8053101c84162901cd42a418d0000635064dc0741018e61a2e058c60480014c20639058c4283d894f4163d020b8092e810000639014c4162881ce8173909c84048001d160635018f6053101cc43629059141631850000a410d8e20a37058d6083e820d62480014c209210a4c45745014f41841821042600050000820814c41828898f61840818c2148002116273d09d161531020c8262901cf8072d050000635060b61942018e61735858c60480014c20639058c42729814f4163d01cc62934810000639014c41628828ba1841860c4448001cc80635018f60531028ea0629059141631850000845098e2092d098d6072d01cc81480014c2073981ca61738854f4172885d041600050000a31914c41800098f61729098c21480028c65a4881cd8053101c84162901cd42a42090000635060e43741018e61934858c60480014c20639058c4292c854f4163d024f82820850000639014c4162881ce8173909c84048001d160635018f6053101cc4362905914163185000082d818e208007d8d60a3f064960480014c2083e061180745014f41a320e0a62600050000921814c418290d8f61925018c21480028ea173d09d161531024f6362901cf8072d05000063506864083a018e61735858c60480014c20639058c42729814f4163d01cc62836050000639014c41628825021a460a484348001cc80635018f60531020c6362905914163185000092a018e20836818d6072d01cc81480014c2073981ca61738854f4172885d041600050000839894c41946818f61729098c21480020a8183089cd8053101c84162901cd4293c850000635065143741018e61a350d8c60480014c20639058c4283d894f4163d020b80a29150000639014c4162881ce8173909c84048001d160635018f6053101cc43629059141631850000946058e20941898d6083e820d62480014c20a458e8862745014f41841821042600050000820814c41828898f61840818c2148002116273d09d161531020c8262901cf8072d050000635060b61939118e61735858c60480014c20639058c42729814f4163d01cc62a3f810000639014c41628828ca2841860c4448001cc80635018f60531024c23629059141631850000845098e20929118d6072d01cc81480014c2073981ca61738854f4172885d041600050000938894c41800098f61729098c21480028a649398dcd8053101c84162901cd42936850000635060e43741018e61a298d8c60480014c20639058c42920894f4163d028c24820850000639014c4162881ce8173909c84048001d160635018f6053101cc4362905914163185000082d818e208007d8d6093d0e8f22480014c2083e061180745014f41a388e0a6260005000093f014c418290d8f61921858c2148002494173d09d161531024e4562901cf8072d050000635064b2083a018e61735858c60480014c20639058c42729814f4163d01cc62836050000639014c41628824a2394206888148001cc80635018f60531020c6362905914163185000093a098e20836818d6072d01cc81480014c2073981ca61738854f4172885d041600050000839894c4193e858f61729098c21480020a8183089cd8053101c84162901cd42a32810000635064dc0741018e61a4d018c60480014c20639058c4283d894f4163d020b8092e810000639014c4162881ce8173909c84048001d160635018f6053101cc43629059141631850000a46858e20a22018d6083e820d62480014c209210a4c45745014f41841821042600050000820814c41828898f61840818c2148002116273d09d161531020c8262901cf8072d050000635060b61942018e61735858c60480014c20639058c42729814f4163d01cc62934810000639014c41628829260841860c4448001cc80635018f60531028845629059141631850000845098e2092d098d6072d01cc81480014c2073981ca61738854f4172885d041600050000a37814c41800098f61729098c21480028823a4d05cd8053101c84162901cd42a4d810000635060e43741018e61934858c60480014c20639058c4292c854f4163d024f82820850000639014c4162881ce8173909c84048001d160635018f6053101cc4362905914163185000082d818e208007d8d60a49024960480014c2083e061180745014f41a2a0a0a62600050000921814c418290d8f61925018c2148002892073d09d161531024f6362901cf8072d05000063506862183a018e61735858c60480014c20639058c42729814f4163d01cc62836050000639014c41628825021a2d8a484348001cc80635018f60531020c6362905914163185000092a018e20836818d6072d01cc81480014c2073981ca61738854f4172885d041600050000839894c41946818f61729098c21480020a8183089cd8053101c84162901cd4293c850000635065143741018e61a39918c60480014c20639058c4283d894f4163d020b80a36090000639014c4162881ce8173909c84048001d160635018f6053101cc43629059141631850000946058e20941898d6083e820d62480014c20a47028620745014f41841821042600050000820814c41828898f61840818c2148002116273d09d161531020c8262901cf8072d050000
private def headSym (b : Nat) := sym b headTable 18 1024 16384 8192 13
private def priceTable : Nat := 0x10030484006011004094400806100201c400601100284c40080d10028304006011003064400806100201c400601100382c40080d1003860400601100387c400806100201c400601100284c40080d10028304006011003c00400806100201c40060110048c440080d10030484006011003824400806100201c400601100284c40080d10028304006011003064400806100201c400601100383c40080d100380c4006011003814400806100201c400601100284c40080d10028304006011004044400806100201c400601100387840080d10030484006011004890400806100201c400601100284c40080d10028304006011003064400806100201c400601100382c40080d1003860400601100387c400806100201c400601100284c40080d10028304006011003c00400806100201c40060110040ac40080d10030484006011003824400806100201c400601100284c40080d10028304006011003064400806100201c400601100383c40080d100380c4006011003814400806100201c400601100284c40080d10028304006011004054400806100201c400601100387840080d10030484006011004094400806100201c400601100284c40080d10028304006011003064400806100201c400601100382c40080d1003860400601100387c400806100201c400601100284c40080d10028304006011003c00400806100201c400601100486c40080d10030484006011003824400806100201c400601100284c40080d10028304006011003064400806100201c400601100383c40080d100380c4006011003814400806100201c400601100284c40080d10028304006011004044400806100201c400601100387840080d1003048400601100485c400806100201c400601100284c40080d10028304006011003064400806100201c400601100382c40080d1003860400601100387c400806100201c400601100284c40080d10028304006011003c00400806100201c40060110040ac40080d10030484006011003824400806100201c400601100284c40080d10028304006011003064400806100201c400601100383c40080d100380c4006011003814400806100201c400601100284c40080d10028304006011004054400806100201c400601100387840080d
private def priceSym (b : Nat) := sym b priceTable 13 512 512 256 8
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
private def x0 : Box := ⟨(75,⟨[23,991,8191,18541],[4],72059245839091611,57,18542⟩),unpack2331 267 0x7d35a88649d836ab508d25e544936ca892717532b48777f2dbc3467cbc6dedbe3bf77ea0cd3bbf66d1f2d6ed94f96e02126cb9684bcf2e7b6c134fcf1ccbf2a8243cb1a93683ea59384c5839354c98dd6346e17d419473ed776974ed2d7e3b18d873cf8159f6acfcd5fe5ecd3b078db085736bd836493ccb38324fce40df11dbfcb3f08f3de8d875e6bb66cda5f92be6f706ecde03b3f7f692be6f79e89612aeb94b24c32893cb791b0ce535bba7e349fdf92b61cd6e9f684dbba1166ec13aed037f71ecf2d82ecb530752a85a9432ec0e8718ad8337f692e52dda42a96196c177d4ac15283b4cb6cd272d493876c7ff1bcabc69df71bf2a12b4be58be656c9708367a396e36cecd94dd68497cf120c8829f0c8f153785ff2c63a69d84fec5a0637adfdf037e17e3e7cd6d5914f691be436760c1bced3d9df9d67e80e558336e478df5772915c1c438bdc76c2c32cc290db1d9b7adb2ef1b9c831ddb0a8fe767c1a260c8fc27baec83fd80d97844d020b753ef9e75ef7eea278d137fd569778d863ddfcfe3110caa80f50c66a1b48e6344cb839f1ab47819e1fdcf3bf877ff8b1e7bdba8be099a0a0c5f77add4fc848d14aecde7f9ff95d8e00a1ce20ae83067cc93c3746163a8fe0578ee819e682be9b9efae35fbc54ea5dd14533403c2b06a8d56bb33067f0ae5571f7eeeb1365c6eeedecf029a30a0c5a4aa55131a99cf6e66bbd3ced3f5d8828deeea456ee296cfe7e3576338d64005d85041ac513616a934f2ef7c79d0bf9d8fcd7b42f877ff97f0b1fce0a71c5e3fcd7fe1fc79dfe377fe2f19e3a26ffbd751bc33fd3cefe3751389affe18a26ff1d137feea7bf8d0c7ff9fc36a09479c372a068e3261062fcf5ea14189c7b482071bc81b94e5f3df862c75de3787ce19fc43bff6cee69f0e5b2fc673bee7975d99454f3ea416ab36a0c5e7633934799317c2a94786591c0aa5ad7a22a8b⟩
private def x1 : Box := ⟨(76,⟨[73,127,1471,3967],[4],1126210563288999,51,3968⟩),unpack2331 259 0x55c4414b70d52a69548d20d397c47b6ecd5db77a6aecff1e98f02aec2d52996650d522df5692048d56d4a756d9ddfc7e1f4d5d6f9876a4d8aa09cf6de38bfd9e4a0d49e317f3c70b4e5ce5db2eed9d73e33b63c6a7f98db217dd66f63b2dc37c51ff63ed81e11af1ec34fc7b6058fd52d37ebfba134907f79c81c8d31f14e0ff8a71afe6df90ff19ff2bfda6ffe282bf7e28a7df0e0f77bd14de3e6bbef423fc7c9460a38a7c7f47fddf250fec9bbbc7bc7f9ee2ce5f6bdb9857f20d7b7aa53fb995993f8a7f1efa6b74fce5cfb528e2ff8adbf5944fbd18bfd9e6d419673efcf67bca33bf8f76c83dc25ad6c190e2e3f735feffebbc7aed37be058998b1e1e6bf11aff2bcbf2be7b2cfe559ebe03fe66c6f2cf21dc27ffd00b2d53ead6f6a12642abcd5609172ab7eafb9b759eddcf96efe7c6536dee4595154a5d8de8f8ddb8d8179a8927e5be638ffbcfc4fd3070811d1e5ef17b0ff3ed9c78f1a76bbf0af292b721cb43ca6aec6bc7e727d95fe3b3f0e8ffa6773d2a9b7e964aa56da598665bf3fa6af9efd820c7f397e27fe33fc73e3f92c77b719f8a89bc08dc798f811ce5685d1ef19ece69e5db0f2086a95a7bb3dd9ccea249e61e61d43d8a9055b15b3b6168912dc13e8bafdddf4f7fc3a8b1a05bb5e6e47e70d2cdae4e502d699c3302da9db4cada645906cb9abab77c6926f98f94f3daee781c7f11f3f1f857995ceb4f978f6f1f3de350757242b5628935aa5010926d482cc86b075879aa2757ab2f2d571bb7a1da7f50552b74f467c628cfe550fb9e7668eebf421d1fd04472821a7ebc154aee9ea6bc167b88378f9fe3141bfcd88fed1efc0b9e765bec298f0286ba8a6f437175fb147bae2433fd9e762dd7b80511eb8fac0a3c32c28ae1d1bed89310a455dc1b1cd8497cf9d851ee6d84f706e537f0695b20fbc4510ca0af3442943ea1c865ca9a5cd4560571824b97682ac5ed289e046df2e67e87236d0aa5ec1547e349c1e77ed0a8b6e4bb5a816aed1395baf30f90f⟩
private def x2 : Box := ⟨(77,⟨[23,73,127,991],[4],4398921518751,43,992⟩),unpack2331 246 0xe55b57917cf656cdac3ad24539e7250a72c1f60910d5d221d3dc463c44e1f79d4d705369c66addbcf6b58f9c15fe96eb4d5d98fc3b2ae4e0ce7b2e22935e1044324f0c8736990a6126ab4d8f3b5135d340dc4b4d8f3b79dabb8dfb9b18769809b71780dc7144dffa9a6eca376a3f3bf6dcf44f62e90db6eab91a827c47f0cc13680f65354a669fd34e129a278d11a191b15176de5a27175bcb65c3037866cee6bfe3ffe5df4fe7b7c0fe4adcdbf5940b4c48981eca5594872a5af6aa891be9c9aa82a827c096ae525b79b6eb08ad3e8e7cf04ff9dfdc1084f8cff8efcf5361f8686fc399bf6c47de6053d7a0bef7586efc8e3edf3cc07f6d14d6e83bb00bfa11fc06ffeba9ad5111eefff8a79dea90b06ba8a7da55eee2377ada32d1eeff60e2ce7efe1d82e8ae8427e783a3f97bf3bfc14547e3f0f96f118ff3bc78aa566129c6b7b0efd0f7184afd035f9b7cda8ff4f870eb7bff987e33fe6145d33fa1d5d747aecd6f5b9ac73f8ef32be42fc170da29fb163fe73dec7f7b763dc3bdb92b70d914d61ff3a046b35d16e835fc7fdd89f9edd4fe71e821b77c78177a97fcf66fcd7ce427c0275e8c1cf2e43addbdc4161e79f5de33f7466eefd06bed957e71f85231f6ff8a07c2ef36e48fcb7c6e9b8ddf07fc7ff9a3c6ef817c75e673de91fe75ea62dec7ea776f4070fb7525b4961c48e8a2fddbe3d7817be3aeff3ae7f2730db9edb767b9fcdbe78c385c7bf04ad23b0651dde69778722ffc21d7f871ad7e146b77ffcc33f8b064b0b7acfacad5781256ebe0d52a1663ba02d8643f1feeef1e9f1af1510d79b6f735746776f4029b6380f17f3df17ff35fe7ca84e5a1b8b54f97f3a332ce1f655f73d3f153d67bdfd8bcc5a18616a95004ec2548a19db2ac1c870e75d4d2c5f264504e4d91f26b53a862a⟩
private def x3 : Box := ⟨(80,⟨[37,23,31],[4],549173277,30,32⟩),unpack2331 250 0x19311c834c8539311cc246429b5c460ce717e0fcefd08b0af9dff73631bb7ec03214e10d512d35fb5d526ab50928dc245e4d38b84e2f6d8f81ed9dadb03ed9b6d9a7bac7fc06cb965923661b9b06f2118768edca7b70b564983b66dc22bae432c761c2c858939af9c9a199b43f8d6f5d39b4fcd0aae4a2f8765c7eeca9baae0e413cc4e56a9e24781fd3ee44b839f0942900fc5a21e1d2d5de7bfc7c5fcb76e546809c8fdcaab4c453aa32216406779393c396873e3112ea6489efad6e7905916d5f1e1ae1179763c9d0ed2e76fcebf3a8f2769e11786eda815452d9092f9684edd7c0de1039709d65d13212d3905f4b3a9b787941addfb2f64935f719fcafc5d7f0e5bd46ef4e2e3783ff3c8ffc67eecf2b9f5f159eb83e6bcffcdddf79aa73087f11fe7a7eeb3c087655b8990b6432de188ae2fff3b41ca1035f2df0a41d6e8a29bca0578afd05050813a596d84bedd6af8f1ae7b275e86ef784623d7de20a2b4e1e3b151decf53adaf8f4b8287283094187657d96dea3c533d3bf40464629ddea41eb8bf8d79adc6a1fc193ed7f153574bf3d3dd9af9f9ef84b65bc629ddece353adafb10723ced2d094877158bb7a24f3c2d2e1c9e795c0d9f7984af9fa7f6ca6e1f195c3c3a9b7eb296bf3eff20ec0987c38ab4fee432bddf3e0e615e1c84ffd00b45de81bd17bd04dfc6affe1c660bde896fe1ca3578cb36178728e2f1359af9af985e19af303960dbe1d4f8b8a2fff1dce5046efb0f1dd9acd415d154aa6f3575c9abd5d1b4a30954de69dcf1ddf69f0e99f8cbf985f2d0d63a3f6f6683729e3a8a7c529685644b759070c6f984f38c2563e153d957a604fe1984de55525443a8b9ec4ea28b9f3aa56a21fde5db966fe623e4e9918cba9c09d38546f6adfa7f940277c88ef065ceca05a27363caa9b4a3cd83c264a5b93833e62e3bbfa0dc7ee9f3dfc5528ca40d413218954823b2dd962e88884aa⟩
private def x4 : Box := ⟨(78,⟨[37,23,47,991],[3],275041330353,39,992⟩),unpack2331 173 0x19a09a43845b6468296931248231f6d18e8b8d0c5e6a9a4104d2de14929966eb15e0ce6c3a159f877e45da4384caa9e7aee0fc3f959d9ecc729d4c499f2059f6e6b7553807f56a6aac0ef8fe079729f4fe53db2dfb3bf1df61402f3dfd3c30e1497d6939dbbbe8f846322126441cf997e33fe7af21fc87c2c6ae72c3c6df21fc87ed9186381fc68fe63256eb9edcf682134927987db15072997cf26a5cabaf3ead9868dd62df2c1f1a1866c5ba9aff046a3f2ab46e136a1688a29c68b074f22c36949728da94cb21cf258641b3d039e39f4e1dedc3226111fc3adf82d67d478ddb09656ab32971b0f9373ab4d565b6be45ee0aa58679b1ba7b6f7057fbcd3b7257662a7f1bb57997cf6df9effe6be73cdaf913e468c3b4d47c56f98bf811bcd40e7639c4f0ff81bc688c1917cc3da6ab0940e70fe5579978badbf241da8a656823da431da0439b6d72d13e4bf803db1f8ff49378679173174b83286feb7e34bf1dfd1fe77ff0dff5b6aaa82670685d1ede6d44e0d1b2ac96af89c11f9687c1836cb46f2921a68f⟩
private def x5 : Box := ⟨(78,⟨[37,23,31,751],[3],137476377009,38,752⟩),unpack2331 152 0x32a9c997d31c906424434864b6ad3c5e302de07cda4a269f003cb6ef96fc9736d66e69dd3d5a828c2ec77cfcfa7cd8b72c65038bf82aec45c8a12433c3a81f3c0432d13e9ea6026ea7be9f4296907b023f6923f6955d76aab04e4aad2a4799ebceb6f3db6cdc0bbc79d0f8ba81f94d18bbb67afaee28d30f8f9c210cd9d7789f3eaf8fcf9f563fcf36fcdb3de2f5bac6f3d3053d79d675b952fa94264249abafff1f5df9ab916f4e72d4fcf2d5a12913846e70ef4fecee2efc0777d0651bd3747f5b85a9fa7b1a7af22b9c940ad90e237b43d57aaf60fd51bca93024ca5424ed87b61edc8bb61f87f87d5989cc5f06474b656d32c0b47272a830ebd67790478705b93f7031b608d7cd459f8b7284d50da3fa3b9ebbe0f181f55ced7c4763a6aacddef2864316ef7f6cc7e69c7dbd53b568f58b80862e2ecb70e377cde3f3aff1bdf3aaee3f3aff1fcebff151fed9afdfea92e1f21fd05529d984a9b01a19eca439500de5377fa94b4a469f3d661d27f8e7c78f9ffdbf867e1451c2810277e37b61fbcabbe1fe1fe23f9400fcdb242c0e8⟩
private def x6 : Box := ⟨(75,⟨[37,367,3391,3967,6143],[],288384169892111413,59,6144⟩),unpack2331 278 0x1bce8d76ccbda20725b2485bd9b20d9116c7b79093dddf4d0ebff0fa13db1fe116eeffcf7ee3d82eeb8bd172ed6076d6d847ecc3b077fee88079f99bcf7b9f0bdc15c0296d17895094f612bbef8dfeeb8a88ac3bbc0837171d335e0aefc458b1fec59fdf35e0a2ebfe8b3ddd0db7927edb30f033b558bd75fd34a41ac908bac773db6c7fa3bffa85c6ee9c0276f58fe2e5914f875bc703ced8f74f6cf5c79fa8b7bc6b9edbc5dfecddf677b33d441d5c637f8f8c5e1ddf8d7ce3f62f2ffb1b9e893c3be6f9ebbf47cc7144eff07096dfe33f877ff92dd7a2f5be8a744eb104a38df579e74fe78ed28ff2d8eead86efdc0478dff79eaea26f96bfda79ff858f753fce3c3af61fe7b635f3dd27f7b7e78d3fbdd47efb96f0f9e1dfb7a3df8ba178753fda2e3dec7c67fd18be91f717a71f9ba22be6fbb1ed2e0ce818df775ec0735d45fbcb6efb175bd36d37769df896efe5a9ba4cf54536c1ced613462aebfc19c95dc630364ab63ad622b701f160ca416fe965a458a7b0e69d4bfa6b10abbe99fcea3ccf53df5d30145053b132e35e1f87778cc5e0a33bd43a0b78c3d7dbaf518fbd54e8d154afd9addf42195bc0a107a877f02efc1eaefd8478b8faf42f3795f01fbfc67bfe05f8b8f7fdb30229ede1b3f7406fe21bf8f7deb0089bcd3bf837e59ec1eaefc0a1ff171f77ff8efff217fc85f35baf23ffc43f3fd6d009ba3eef713a3f30af7162e0afb0ff844ed41ff96d2fe4d93ff4d6bfe6ffaf8ee09cda1f2237bfedf8abd91ca71b4a88d14cd62bbd4dfc476e10bdb8f4d3a7a954a8477b8bf3f8a7e69c1eebfb19dd7fb05784b79ff1ab89be37a6057fce97fcd5db097aee37bf0fb8ff537f11ff347f1f4aa57edd885ede0aff8cf9b15e6d5f7abb0552af468a70f29a0fe31537ffa33eefe88bfc629b0cffc26ffdef4277bbfd2fe6dbfc6e2bbd3b82a957837f477b1f763f414565dbd9aede55f8b8d3dd8cfc5c69fce7f2c86fda1a264df5a96760daf1b0fe6abaf9a6e7b5604456ef178b1f7f3582b83ffe0ae6bdc1be6cf7816ef383778e89da7b4059e7aea7a9b167b06876057dd4433e5b72db9c30ebe664b60df17c7c67f01fcef3bf78cc377f9b98e317ff69ddb70bb7ef505b92c60ce5bba282b1d4a21948ea865341ab4eabf4f16fff8d77c946b93b3c982638b7dfffd1dff6cdac5fd15d⟩
private def x7 : Box := ⟨(77,⟨[37,53,367,991],[1],549884768907,40,992⟩),unpack2331 242 0x3c4244f84d7c8c3e5c9a197358a8b2795147aefbbd3a082357b34c9e5716be0fbae7c84e7b6fcfaf21b6769e77f611a45baf7fcdb947fdefda3f94fda75fb78ed229767bffe7a35b32b747a89773d1f163cf1722e7fdba79e49378d5d41468faeaf4c2a139b249e10e69efb75be6c5fc85beefa015cbe0977c7f7a3fd8ee78f8ee78a79ba1ce3fc61cf7ceb486d3bf3534bec8f75082bee7a37fd3d4f8bb3e153727f8ebae07b3fbd088cab85a88f68efb8f672681bb1bb1dfb4bed1c781f34c335e15b00ff4febaf5fc476514ca7610af53c6fd0aa5b971b977ba7beff9b43dbdbe27fc83be3f6616e39c7afd873f66ea9bb9e20c1eaefea0288abce9ffc7aa60265ad48a29db11166af197147a4e0ced89e69dd66abbced69a1cb59f0cfe3c4124cb3176c223af005c7bf40ba7a8bb55092f87e1edc357ad5c7e6e8fc8fdc92a426b585ff89fe4e04f05be28966a9f4d7201a5aa5dd445bd0a15c5884e9efe8ef2dac69dede2c2bbfcec93f1a21c73f7a3f9d1813a7be326cfac8651ebafc6b7a432a7ae35b82a6b427dba9a2a94f83909b6d1a77b98c2aea63dc1f8ee7f14fd8bb9e21507078ddfbfc4747e035fdb97fe32b9af8dfcaa6bdd3b725872c171af8af1e1d7fb79287360c027428d61d13b3d5ddd47dff8bc614d5d7fe3bce9c71affff0bfa2ebfeefc7bff0e0aff877fc7f6e5859eba80a15c583113a7b78c220a829fb7d4a116d59975da05a1ca69419873984b9807c0b3aaa1cab6799ecf7f8fdbcc3fdb269f773cbe627608e1b247ca7145e2739c8b09545f95046fc0ff6ce11e70fc0f84abdbc87e40bc87dbc79e3e55975534246b4311d66a07e3db80b426b61d6079eff73b78d638460f534275e1f3c4f89f630d4c1b4a51053218bcdac5d1c55bf0f9d54f633aa⟩
private def x8 : Box := ⟨(72,⟨[37,23,31,6121,8191,13567,131071],[],604469121702350193225259,80,131072⟩),unpack2331 260 0x76a31553d166d30b2883f9279ee279da7b62e3f38ee3733dfb7a6cfe769f17105c7af7a8a63177bea718b5d058efdbc18be57d2a958ba2711cafba14a80fc8e545466d29d35ed3d7f9af379fc6f3afe2f7a80dfde8dfedefbd7fe341fc7f5cd8f6f4fb4e5bf761a453f988e8af7f9c3883ae7db3b73a3bb8f4fe5f1bae7883af480507599da6af178fd33bc735158163f0e62ebf1449b660fb9670c7f7637a6dd616f51178f167e32a94e511bade87ef4f7d35fe33f3d74dcf7e99bdfd13017bdf4078dd6b7a9f9d63b9e31badee2e7bf6f06e8b051bfcf7bcf67db36a6d48f925f2df96ed997936dd1dd7ff9287e3e9dd2459c7d8075c3c60eb0bfcc786bc3abb9cadb7994ef17336ecdca743be3f09cb0db83b9b15e6d7f28c16b160a1138f6cebb1efbf1a54e4d77994efe8b9183ae9d8f6679282beecd07f1c54d1773d4d1c2b8b3c06f5075d8922e5e3040ea6bee8bc1ff8f47a2bd4cfebde63d33bbe80464f60e3cd7b9f3ce9b15cf38c0fc593fab8778cec49177a96747c82e8d1641c41d74ed25f3cfcea076958e8af10527958c554f649db8939fc9f8459e7bfa7c263fe3d78ca375c3ef4f7f6790661fcee17715746bb2ddd1baad4f6ebfd6c9273eb4fa7edd67c735ccb6e72dd66bfbd9eef5346ebd01b977cecf4cf856367b24c51716552a2cb30ce57e590aabc832dbefb1a0ff77c6a2fbd0ea7fce833f9bff1e0c53a151f9abbb96cb0161afe20ffdcf07b7960b1c51ac5dda453e3ffe71e3753dd8cfed0a2157e79783e298bbffcf97db94fa3e3e7c7bb3443ee35dd59e425fd97a052f15c415ec7f3d4e94552af135c552a88d72fcf5ec3fc6e48f9ad9bcede7c23bb8f7f9e4f96fe17f97f87184afa9bfc77e27d16ce6eb19f68487cca8c55d193a15c56459272dd55fdb2ef9c4cad87e5ddea7a4bb751620b2d0a93f8bae98363b8a74f4f9d8a2bce65bd5d6ec51734942d0fd0ab618d03d49ff34057edd1ed229ba28becf7751ab72092de19b6ef1f057bb7389f74d7c6b7208ee7bfedcc4fba6bff044e82a94155df9a02bcd0a87146bd16cad5f71483fbd85b3⟩
private def x9 : Box := ⟨(73,⟨[37,23,31,53,8191,12241],[],36029154509269631,56,12242⟩),unpack2331 285 0x55e286a34a28ef5cf469bce5a95d5132be8d248eca984aef6228f3f21fd0f81fe74552bc7e053576dcd5df37e27f29d8f8eefb71afeb99a76bb357bf91e53a2cd3e2e8536cbdd8f7f89f34ef83f13f1bbf83e6d5bf6f17c07ff5d42221e7e7ff1ef99009fddf63ee35f4e72e69dfa366bc53e6beba36e35fb7a7e2fd89fec5bdc4dfa2f5b9f177df14c3bf9bc33e2043f4779c0a7b76709b7964b6761c6496bc99c13e6dddc7ff8b0e23dcfdd781ac7f6147562ffb72f9d3f3c73a7e78f6a244745fc57715c8e5438fed09b61e2d6c1cf9a7e1fa2c2f94dc29f81f91118e8b8fb70ea0be984a0f9ebb7a0fe1dfe1de7f615b0f849f375bdb1e29d8e8781ff1ce61d154ad76a8dcac8c8f7f378e78b572ec146f4ef7105f9c35c580a98e5b1f8c1bb7af01e2bbdc3d1273868cdbcbe31735767ff706789ebe05c5fb8a7151ff7b8e271cc30e6e7b72de39eba17c8fe263dd8f73eddd12873c87f1c406d16edd99fe61c26d49fe6deac85d78a8853da2d8f7cef35aa7b16856acec7876dfe23c6edbe52db7c8ff1439f2d95a7b2b3ecbaf5e0393cafd97ca842676eaebaa2a03e7bfbfdbcb17e3750743b2b197ca73e8a73cbfc53f280f3b53f08ef356ff723cf88670ad5ff8ff8bb9fbaf6109fec19ff187fc87f77d5813e02be99fbade61de33f3b6fe39d83c74620fff1b5bc86bae36e3edcf3779c78eecdcfa3fc97e4b1ddfb37e2d5c37b78ae7cbf2db861ddcf7629fcab3e58bbfccd340f0bbe896e5e8a9dfd342552b14371279431c872b5078b75d1a2c0f7b9a893db394ed6f8fdf9ccac2f4ee0db03ad5db38f151dcf1dee3f18672bcb9f0926129d78c77f78714438a2e1e3b9ca8dd6dc9e56d897751627fe43709ee647a3dbbf1cd59527c7eb9e8b36e017f6e8fed30d1fbc42c63b2beffe1bb99fb30fbbc3c5bc95f0397c0fc26d1d16ef16ffcec53e7d06ff98e61e7bf5b74f7bd9bc5dcf8bbf7eec76da3fd3ec6ed4f5b889f2f147fe9af7e7479f772b569c4f9a29a452f147bf8f3416f2caecfdb67b51a1dae7705d9fbdf1bbf74578ff18bffcd6fc09a59a2a94658265⟩
private def x10 : Box := ⟨(76,⟨[37,23,31,53,3061],[],1099926274661,41,3062⟩),unpack2331 282 0x2efaf55f24f1f40e111afd1ffadfa7f97ec3bfd8ee692cf8a817ba87a2cf1bd73d9272e5b8fd5ceaf36c7dbe76e159ef79e0570631bc78c3f1cf6f034fc3abdee755dee2ca39ef9def777672abf1439e78e78aa57e7a2cfe9eba17b970539a00887e39f1e3e37c547fc87e181c1511ec6e7be32c515ce5dde3dfdb987e1a8f3e36e3e71f9e8faf4b654f154a330ef38620aecf94fe47f0043b48fba80395a493651f2d477e75b0a3838dd5bc3b5a1c9aba8bfac2f63b019df0a6d54c859e3bf36927ef17020fcc46e81f3d793a0d4590e5a2d9e9f3a71f31fcf27e63e5bee89edf1c493875cf46a18be6a6fd3739fa6e23946bfc67bb85dbbfb11adfe8c7fe23c5b03e63fd3cf1ba3db886e9e7d37406f4ff741b492de5a1e69d0bf13f9a7f2df9a766eef89adc95f90fd469cf6cafda4940ecc9f8d973b76e437735fff2afd141afce3f8f7e14f5eee9dd1f7fd1f9d03b497dd17bfa34f0d74f10e8f113a20a73559aa74f6fcd37798cee62b9bbb9f7cf0cdb7221773a367b5f3b1c6bcec8ac6009d77ea36bf8b5fb5368a6e8d7c13dd938f90b5f783694cfe19cf85d8e62ec48e5217e11ca7f6b2d16e3027a5771d9af591486ea36f8b96bf0b5e2c56be437e27e618f6e3e74fccad8fa072e81b6638e2c0f98c39216027895a453f29fba31dfcc7cf020ffbc707f8fa1f3ca8f3979f1f280adb84d1f982795b4ec13f0a6dc8e2ebff6cddf851affb085b66049edd88f102e458b76d311b313388ec5341296ed7415f467bb8aef171fa173a3ed790ff6e71443ef8ff0d9ec4436e5af1e8135f6ef7dd89f0ce142732b9c2de97f755783e41b43f85468b69b57241bba432b8aaf154f95b4932a59f632050374a2b439e6a8dcc23cd711ca3fc3f83c97b65b26863bba6bfce10fc9ad7f14fbe2a5ffb447837218a2c5dea5e0ae8d46bc6f5bd3df7db795bf6c9037f5e3a2a0ac54fc5a4d7181ed556f05604cf63296c7e3fc1d5248b78f9ca80abbfa6⟩
private def x11 : Box := ⟨(76,⟨[37,23,31,1531,3391],[],35198759475457,46,3392⟩),unpack2331 266 0x75efb1af1d6473f17cb449b5900d14f62828575c019ee07c47dd4d6dee35031bb7bde7a71f3b7ade70dc75a82f8a23be1d7e73e778f7745177788ef19117476f8911169c7adc0abb5b1cd838d14f3bfe5ab9565329cc28ae29b8a8c5b953079bc5dde3c6dde369c6e8a94695835436c85afbe2f66cd795d9bfc2fb5e8a0eeff443fdd01f2c32fdeb82744b66d2fcf5f19cdc23aef1fca7e8c5d0613709ca3ba18e8b13ff1ffee80e1ff44f778f78ff38fc3f81f45885cf717fcf663d16176129ada2bd1702f45529db60e72f02dac73c77c09c4148e561d79f4531f4f504e5971c5907cd7fe7c45d8ac83e3107ff1a1fc2918c5f3ed8457f17133b8a8544dc6d1fcf684b2d43cd39142cb69ce12dbc48cf843f1c6f6cf5c7f3d4d68a7bdf88e560230f5954ac587c1ce6d2a786cdf1d75f19fee9f2bf97984ac59a82a6e796d982bf1fb45bb71cd0f91a3cc3299535fb7a5ef454d6e3b9f79d58c1ab8561d879e23952a94d426ea110be5bcf37ddb91cb74f1c5fe9f6f3d6241c59afd0f358b038b35b7358bff159aba9fef8b35151c56af43fe178b341fe6b6fdbe39a70ea1d0a8ab957f54296bc8ee8d0565f98fcef3fab9e1e4bc1abef608e56e8b17358ac51266b17ff166b9e6b17d22b35bace6b17fdbfcd5173e6bfd12099ac5f49721ddc6be1dbf13e7bf163eebf0a0138d782faf7c0289149eb18ab57478e7f95f8b9a00f9aec1d18ff36fcdda7857cd76a37e6ed3c3747fc7b8af15588e0ce6b0dedffcef3db7cbe43ae4ded6095c6bb0a6dec5f117e35ee8b8e154fdc65a1cdf77ecf02f875847afa9be8b141afba350fe7ae9be747ba35a7cf45f2af48e565ca2185bbee2050432aefb516e30b92abcaafab04ad57e8b8ebc66ebc7dbfbd3df784e9ae2bc1637f3b7777c6929aa1f2d87bc25bf3771c4dc876bcfc2c162e7b1517e35bb9e214612b53837a2ca22fda791b795f9f7c7eeec5f71e5ede0ec19e7efe3cac7efc52d9efb0a7063d679d7f07f36f7778e98bbd21cfcb4f57b4efbb4f7efc6f3e15634bc05757bc235f23ffb771bee3d679165717f1bf7ac515f08ff35dd159a8abaf166b17e828856e8a0457b05d1febd190b2557d7cec12efeefb4e58dde3615df4adaa9c24f2ac0a3056cd3dd8aef6a1df71de519f⟩
private def x12 : Box := ⟨(77,⟨[37,31,53,383,1471],[],8802050532791,44,1472⟩),unpack2331 225 0x7ea555424cdaa541cfc01fc348a735b77e27c38fdff8a8db86d2cf612c2b73ae59073079ca6b2238bee3dcd3bfb1df132f94e5865af205d5c943f67442bf9cc2448ddcee1c4fbb451af175baeaf62077546b1df806ef0eb763a6027e07f0367551da62ec548585867abfad6b1cf6fadced1fbbfbe47f89fc824f1baf6cdbc67ff1ff6c851e7c7e6df038ee051be5adc86eea0cf8bd0fff8fe7d1e7bcfcf7f3e256bffc958bc57735ddff8ff3781b9e9f3e8b79d30559ead84e0b5127c953bd67af2f826786e289cb5c79f877bf585752f4da39e79857a3bfdc4fff9d40d7b247c8ff3a8f742f19f8fe75b86d193e46fca7f78be09f3c06de43e6df9e9f9871fffc878dd5bcb2d550e153c0b1dcf6e6b1cf68a839f0cddf9a9fe07e2d41ee3d1bf6f8e3b9fd7f6fe140af788dbb2f435e1d6e0827f13d95fd4924ca583b2bbce03c9484e2e2f53cd7aee1debbe372ee1b4876cbbcc7f5ee0cb8b8f37c835afc29bc07678febd1fe3c5339504f2af54df9ebd9bfc4feeb19bfc49f88eef3d3a3f23f80201fce7cfe23f3e70b4efb8e3e78fbbabd4de785df7fbc3bffe1de7e14df5371dd6774d68af4663bbf6f8ece1a2ebd8b48a71f7d62b70a6f655282d73e5923e539f1cb75b9d3ff5d13ad1aa139e842f09a36e151bbfe5b827395ff5e657e5cf65f5cdfc917f039e0df3c8bbe9b4905acd6ea78fb99abd1f6e71dfbaa298772d3cb3bf1c8c7e7f90ab25c1abf8ee9fe81d95c9c37e25fef5bd805df9af5eb19bcd342b5097658aa18b671db3eb6cb0f9bbe75fbbfc1cc71f6eff94b5df157bf095afca0fb57⟩
private def x13 : Box := ⟨(78,⟨[37,31,53,367],[1],17201238987,35,368⟩),unpack2331 314 0x12428c8a999b45e0b098290e2d526fd55cd5d46b2299edbf91f0fb82a3853eddd7035f98f68ef810fda1f94ff0bf632dbd7c25867cdadb88eb1dfbe06033b77dc436510532c52c32de46b661ad35569c79e3463e7fcf376d3ebe2e78fcd3d04bb0efefe845857660d48451aaf6354d23424ee3b04c82190e5b84914c9b09a19f86e78fb6ea82d942dccae2458c83c488aa544f4375037cd679706fb6d3f26a69924d8538831c2b350bcaf4e5dfd758f7ef572ec579aff8bc7f34efff90e19c434df3c990c133575b096e10f855d309505066efd11bcdade2a2c2ee6aebffc53c051cd9f6f3e256e5a773f7f8dc6ec456dde86711a84e56e3cd7c3e6b74f35fd71065f195857828a5d67a885e6be73b4a027c5b766bfe1dfa05d8a6b7b3b94852a3817e28d14f8a8855d4d9add61f9f5fc59efd1cd0e7bdfad9aa387657d9bd2f80dc31c53bffc51ff69c3e658a0ac53ff8911aecd669d04f59bec29c4f839da74fda7d79b9dfd18c0b0acd1afbd6ae338559e7fd560afedd60cf7b719c39e7fdc158af9aa717c526b76676cebfa7b883cf4ee683fd357587c71735fdc655ed4a79617bd5e8513e1e7df7a702bb153dfb678637ba2ef3e2c578a4d715eccf35f7b9e1d154a1d95f8f710def4f362a9fd9c543d6ecd520f5bbf53c5c7f9aebbdb36a3f1b8911ac7650dbbe82a2a79c05456472a349071b8f1eb9f86fbfef32fc40fe5e78e3ffe5bc7e9db0971651b60d0d4531826ac512a6a5bb5fb1f227cebc689e1f8147cc1660985b191011b138c8e85a7e95df22edc43dfa9afa695adab808259009daa5010c72dcdadb09219b4e5ea8749bbb76cf21bce9f38c1dcf5c45badc5a7ba41bd9b9ed35dbd8717d1cf9d015f6e1ed167c14086532e0a7818d85aa5614cb74f2e81f21e6f201bb8de2c2e22b8e58372c9102ba6e14b4259cb18387ecf3beee8547de2fb35fd1c38d7ca5834ffaf154a9e769b877150f8bee6a1d1fe42e69df46e7dc37a1d451be79dd2584fcc5f66ba71f9c1a58e883abd9978158f7da7ba35cc25b477c7aec7b375c0a9fcad1230cc27bfb2f715057ef05a19dac19b418dd5dd9ecc0cb6fb9a75f1ee8a85639e34b1c5d2af825c1c5b0c68bc60e37147ddb6cc35d8fb6ed021b40abd670f69064934e18493636cc396ec46d2c5d97d16f28111a4192c249a1ca03630c937560964bcb6da98253ac8d7ddbc0ab6a16aaab851a55b3db206aafa6955b548f7d45d47bebdb73d911f4d2a91fe1f504c3⟩
private def x14 : Box := ⟨(78,⟨[23,31,53,443],[],4302315439,33,444⟩),unpack2331 183 0x20d4b14c4bea50e79b1e521f0c453c1f9b08b8378bcf6b987f3a68fcb6df938131f593412e85e4c14f3b5ca362e5c452e0e5d4ef7cd6399ef9c11eff3a669e3c3aede75124db96b4c25e78c0276daef10b96e1b3bb3db35fae5db4e38b7f76cdd9da1fcafdba7dd29fce7e21afe4979afe9fc4fc39edf91ce0d6be8c2bf1aa58d5a1c8f6849558d92b612f9b15458f152ebcd5396f7fcd5c57bc7c0a56856e5a9c1eaec54f6a5c0b47bffbbfa04249b5a3babbf1228aef34ebffcf3bd87685d563d2f8271b63561befef81bc247f926f0ff4c2dfa35dd3faa531732ab176842de6d7cb1940e5e52d2fe494fa3cf769ef1ee0ea517199f8f72194b2ed8266807e15fcbfeadca9f5be4a786e7b631617118b613e152e7216cbb665f397837b769f241b24936e6d3dad37c87383b8c0ddff135edff1fdfed9acf1baf9db6f347e7b723bacff853a2bc70325b27e41baff9ee68f7533dc7a081be6f177907e83d3bcd141574ffc48b1b359a75866fb715c97b2c6878b31bf7e1dfb86de4f6c95db35cd7f6d4d569d7f04e8c6f057464dfe9eb07e5b57f1e6ee28b9f60cdf178e918befa669dccf1e6fd3db5360e6f157aee3e334eb853cd9670e6ec1f3c8c5f7e6ea82bf4b534057ed51a6418dc7b7b3fb4d29eb69a7da4b1dade5ac62e85b⟩
private def x15 : Box := ⟨(76,⟨[37,61,367,1723],[1],1100366294127,41,1724⟩),unpack2331 235 0x6954908d31b423cfcb66e881617ebd8de29f347cf7e74e442aef985379a3c772d6f7d7580c714574f8a2ba78a2bb2cef7ec191a057ae329cd5ce9c5dfe38bdf260665b12377faec6de06249a62f8d2c339bcaa6ccbaee8dbab2ca46983a2b229e2d3e5b2a0e8aeba5f60701a2700eb769065e0e9965f3b6e2aeddb835b249ef77bb785e1a35f30d0f1039ed8dd8d67e2ee3fe76d1ce378dbb746653e57362f181771f9c771c6c6e3faf50dcfbf4635cad40ed5161db359506caf844ef33d63e75cd3dee83f26e2beea39b1712e9b3fb7f0a21ff204433cef8fdd7bfd84a43bc67caac979b29967d0c93f29cbe8315813e6a09ec7e5b3c3736e23421fe2d18fb7f631bc79e5abc2c8cde76c5d7721d9273a3872da3ecf6eb369073695a7c27175bd0dfb8d6fdef82352dfd503b1fe7ffd1beefc67fdd060eada694fea2cf6e33f79c6b1eed3dd1ffba27c369e7ee82b872d077f71de426f58954afa6e3fd482f7a7198729bffbbd057163cc45c6f466abea4190939e925a09784f67e793f31f857f19ff2f0ca7b4332d1094fd68e42e0a140aba183cb3ed25480b4976831ad50b94b55fadbc60e6d97cdad3dc17716eee33f982b9730f3e3f67f217d59b495f902f985ffa14e9ecda19bd6e015a59541f7c0b5fe779a41e2bc5d795093797dbf6db0866d8fe51f3cac57a3edcbbe9eaeba8bfc7f47609211bcae6a54d2f95d145cd681b831b2c0b5db7cb707adf1b49775a077ddd09809e655b9f5cdbae419d754b23c33ae235a2e6bc47d8bb1c4678edd239d36e6ecb6456ced67b1bd1f934136947cd6447d753526866296e447070651b321a61f26c4765181505a52f85a4a82a926979edb4ed⟩
private def x16 : Box := ⟨(71,⟨[37,733,15583,16381,131071,524287],[3,1],9903552861838215273574822947,94,524288⟩),unpack2331 242 0xab2d6405536eac3baef171fe8eee176ee2067db8c1d9f20b4c58235af9462bd7c0a35f0e8eeef13e795ef47c67ddf14f296dffebd00bb492ee8036e05ae7c7ba27c3817ef8bdffc7dced3d371eeb5c5d780cb811feddfdbb0b5eec4f6957d21ca64c5f1fcd5dbdffe3472d0d1393217563faf7f7bbbe71cda5a1427d6db412692f36c8fe99709865dbc9cf6c7081b7873795549794bc0ebe0796a92dd8deb7e503c7bc431ad7d7574f7e9fe9a42ee6d86b503f516ced0f99160d32eafc478c5fb57fce3fc68847ba7759ecff36da6da926702e6c1e70ff31f5690d00e9ee7b643b5536ba97347bd1587636599780d2da4154d82d25daa9b76bd1e9d8f9cd50de53745b2405fab04a7554a5ab68da0f3fb20d2ed9654c902536eab073aa6edce37b55260d27ec819a008864c1dac235dc235f754983d7cf555ad6436cf479e18d7cf609ba569f509b17c26df0e9fc217e316a960f5fceb354bdb8f02d3583c75df67a3725b5f760ce3c744e9eae12163432d036a6424cb0949fb2000e7cf0019a0088709eb2fa09506509c5bfb3c000720019a0088776d839f1cfe7b7c5cf8e6f977e39e136714ff46e6d2e1f377cefc27d64135076990279979cbe78979ee0de6f767b9fc097b41f595c23651b9b2892720dddba3b71f6f9ecffca71bdb6cdb3ebd87464d9cbc9354aa296c2377f039b636f3b89f60e75f36fcb78d2fd4d6a7aed241ee3db76a501bac695a097c60972e12146560cc3294f69aa9cd370033795c28c0aa09fa8d5017e11ad7542816adca556824c0aadcbc86c6b5092684a46381db8c25b1fe8b8cb1b0c036c767e302d1f694c3ea54cab2819c13aa4d8eed9d482858ec810b3a⟩
private def x17 : Box := ⟨(73,⟨[37,733,15583,16381],[3,1],144117036110181411,58,16382⟩),unpack2331 211 0x955284890e209265b13c22f995b39db3c68fc6203e680fc36e07f8d6b731e7a7f23f94ff0bcc836905ad88faa3414d3369a50d553404424e36236388ce1bcfa9efb71b3231d4c0cbb8c47845846e2ed9631f9c9ac6aa8468bed220711f2b447728c8ecaa691784e2f1b1769aa2f947c303da05565b1b0f0ae3dc0ed21f1a1e52ce467bfb6e6d6ce3cb6d0b73ab01b4997537260f22dabb501c8d3ff633fe29fcdc3c6e1bf1cf86597de6e9fc796287e3db70a18c1a4f36780003dd10bf31f899e7d7d8bacf69fa8d0c78b181cf582d98e7d3c06860d2e74d9b1b62a865baa5da96c26932a7b2a371fe74f6f65ff7a0d7e6f7da5efe17d46732cf09ce524ca85956823a926d9ab443c2dbc2dbc2fe63f31f98fcc21cafc209bfe62d9065f769bcdc23a4d6a13a0fa964292c0a8ac5d3eebecd02b7855569b29d7d4b6a5ab9ebaffdd3dff1dd78e8b1c54767beb8c3be76ce9db21b0663432d8b7751f965ff3a083fe747bf3e5f2df36decf6e9a154a5939b3bf0afbbd8727b754d7c2fcc7e638b8ff9afff362bebb7a3fbb1f7ff0809ff20443db6bf0afe5f9da687ea8e0f08f655a8a0e769bac06cb6092f2dc7b9fc47b9ed3979cae876522bd4196d9e8027583251dd637ecb2c8e16c8fba8bf612c5f2c7681f60321cec6619f2c5bc8fe263da24cad5b1dd3b5503179b47cb0619485b6a3d832a404d83cb31785baf298c395a109b71e58b7d3cf6c82ab56b4ed⟩
private def x18 : Box := ⟨(74,⟨[37,733,8191,15583],[3,1],72062916963463521,57,15584⟩),unpack2331 140 0x103235004ef1b1a16c24f8a4296c7356d05acff8a249e363eea3fb8debcb5bb6460d9ed74515cc5d73ba8b7a3995b1268af4f368a72684eba2828330da2beec4f7bfae805a29c50bf5d66b37b65dc3bfff8510ba28ba7faf57a28ef12a13778a78e05703ebfddf07c73f7797f1f3c0f0f6e1f377cdecb7df82a9504ea3bec6abe127e113ff89bffa14638370a4334030ef0fff20443f72cbf8cd10c3bffe371cd0fe5edcd3b0656bbe9e98ba140a628cc7aee3baaeffa79dfeea28719f2c2bba1ac39b4122cf38f1fcc2a7df0e0ff6dbe71dd1c77f37e3de7467e78cfb778f73900a8bc463af7d3d9e1963a28b7b8a812cb3aef1fe2c7ff8b1ae954a6142ea7dc08be6813433da16cdcc3da70d18eefc5d9a4d4d4a880c744065d923e46ef3ce71642bfb0b167e3384d2b766f2be90a0693dc0b0e7284bf208fe1bc1a39b5549a1c744ece75499d9c1afe128f6aa0975ed54d77f55361f29704de57d4acb0276bd7717ef2278abe146f5b6205a8f⟩
private def x19 : Box := ⟨(75,⟨[37,487,733,8191],[3,1],2252110669396569,52,8192⟩),unpack2331 207 0x1546fa4434fa09a6368249c3b6e87cb659f773db6cf74398ed9a6d90ff94fc00f9dbcede649d52810c329879d8cf111096c4c6a3e366add3c05dc6e2de00e2e993672529685b8a48679b1f11f9d8f21f7476ea8c6609bd5e6a6067f6a169979fac22bbfdd79162e3cf0f3e23a2e09a14b829e512e8a769e5a1c803b9b7865a3ff6375b3d647fce9f0db395d73c3590f43a7bf3722e7408ded409376b69c3cee6e65462ff391685012795bd28b1dfe95d7be4d9cb0a74f7eec2a3970eea215d1a29f3fc9ee3d39affff388eeae7db09d3c0b6c4e6c7c876d5004ed5807241a8f83509c895a426461c84aa8a49e28b9ea269877bf67e11f96cf0dda69f9b433c7ced0758911cc3940fbb69c6d9f6cf5df4f8bafb3b066c259926eae569a82d4f62b17dde8fe6b77ffc73618efbc7de7a3f395fcdff9cfdd1e96ce1e7779e3b4941cf7ae9ed76d92838f4ec7e9f089c5528171f875e70694dd0692e8b04cac130ed396daa8ee6ec744ba3945e7bfbceb053537c8dcc3eecd5b779e73e207e3dc2bbaf7cedf6e69de00e3a2fff1eeb98c697ea5d0a06d6dca63e53d781b5d63555aa3214f0c453cc87339916c0f6cca368a2e039817e51a049e2a2e5af8b00737f583f24000dc8c1a71c1a7ada500bf8d87e7e6e7ee515647eb4a954256a774d360abc3da5954bc0c4aa07d23c25590731fb027e⟩
private def x20 : Box := ⟨(76,⟨[37,367,487,863],[1],4400093683929,43,864⟩),unpack2331 202 0x8164434dd1490cc62eddc8d635f1d5e14f997f13f1ffe3fffe143694133fc99edce66d2cb36abcd85c7d2ff0955d7b8ac2138e3400399f6f995f8e7f379b82423cf8e6be0e6cfb7e6f7d8e18e724d1f96a3f98c7742e3ffe0d2bfc2788fc96dcba2ebe91baf4e7be7b7cd7e9fe5d46bf01fec7f7eb7d8fc30876ddaa766424c3cb3f9dd5725d7b56abd1fb9dfd9f350ee3e6d80d997c51b766bcffd35e338f5f66302fb2bc19094b4131b95b4e19fe9c8af732f875f48dd7dd3b4fc9fd7d419eb2f1930e3ddb3046cfe3fd7c6af9ed7867ba3ffa38dcbf9c9df73e1bdd9fb6129acb77bed979665db32e132fc7175dfd00b16e6416ba1847afb5d8663c33d7e23fe39b2876cb63763f5c613b7bf46cd65ba7fc71af77f1e07f1fe9e1b16d881f92ff4ff1fe9d839717865277d0921986eb439ca6dde11fe6c3253fe4845eecf3ddce5875f3ddffb3c71fff1fe33f09ac1ccb9e1d4d2861853befdc236e8a2bba7751d3cfe7cdee71fdf76230ef9f9cbc265ddcca56ade6aa9679a0b676bac6f18ddc83f40502773738ff1fe9fe5e71f38e382326aa7e9c88a7620725692e0523f1cb71fd177efc73fcadfa71d352953550730cc6bb8ff6309f6c963940b5adf0fead04f5faec4fe7a708d0f1b54bfae8db6c875bb1bf61d222ab48994c46e2a⟩
private def x21 : Box := ⟨(77,⟨[37,367,487],[3,1],137662258941,38,488⟩),unpack2331 217 0x6062599499226d58d8531884539ec8318cc33cecb86609e19867c8bfaaf873311cec6429b410c73e2a45cf375c7bff08d287759abf6e3d04fe9f0267f623b44fb726b33f6648659f36b06c4f34fba16b3edf81f6392a0cc593ca05f62639423761fae8296872158dd42845f89097786914dd1da4539f087146079d647f581df05711bf1eee339ca8df0f3ba64d02bbe3de70758dbdab571c44fb6e9e44b5fb1bafc1d8db2795bd4511aa94d073741c8678a50a730f006990a634a8839c82a08dc584d04939a7268386abb09a09fd845db2272ab2d13c0fe43c268ee29d4d43d9049ab55b31ba8af45cf88de267a7746bffcee9f2a317f5e5df2c7da81f87ce11fc5ff6b1fa9619684c612d2f2fbc39c78dd0b69004f760cf8e6f36f69059f38bb8ff3ee9abd154ab8cfed0e78954094bf3ecb13a04f2a8bc74d76881b2a693224e4c873e6447da58a7947b671b8f7b9b623731b4cbb5875e7db0f988a5a4c8539aa69e2f1911504a8ef07809c8fd19d826376354cb17c224c2263456e7d964d012013a0d3314da19865b2ab20b0367e019db4311ce4c893f63f5d45fa0966c1441ccfb59f4f1edc368be4c8f3d79555215a9f55bc86861183e369cedb5f46eb9968bf2c975653d5b963cc803e43f2d132e47fb6daa81faf3214f1fbe24f131ed879fb7424865d8a881c7140e191fc362ed6a186c5926c5f0917ed63d956111f815555a0ecb82dc16⟩
private def x22 : Box := ⟨(77,⟨[61,367,443],[3],68817123099,37,444⟩),unpack2331 121 0x1cc47394322ced22fb8f258a4009279d68bcdadcf6c3ae0e784b14e6e416875911db168cfb7b8f5be188e5b0c4932441946c4419c88139647733f65a2fe6d42555a88ef12238fd9d8f0d5adb31f38dd29e994322f2b406609f81f0c4533eca1d788cc3f6b11f609fb69fa1b4914d5972e0e6d094be5a4a76ad1d97833f29c7cfdaaa190c30a5daf78370f9951a26e6e5a36172e8d97035fc5d9f25a301773c7b7f9ed42b415473fd3c65da2ed986c6f2db35b3c72dc73e9cd732db1118db6ef5975d920b632513b88ec2ea3733b3bf1c7af91833b2bc3cf237efb7cde59dbc88abb828365d144ef4768a3a601d733b1ee67057d9d3176bbfb014eb9f004d77af97053ed185b8ebc8adc197580a154d85b8586b54f62d3c78bb31e362f098b9862fe27d8db87b0fd0932a⟩
private def x23 : Box := ⟨(75,⟨[37,23,61,431,3061],[],17600828780957,45,3062⟩),unpack2331 303 0x41ad64b9dae79d889cc8ce2e8c7db0b75a37ad175ffc5f1ef1bec43b75ce1c6ebe32b4c37753857b8fad449fd875ac9219cbb7ac7816f5ce10cafb39f79a927b467bf7ffcdbf2e9ff3f3d9e87505cbe51f0472aa99d946d449f3dddb2b4ed2be35afceb9d3771ce15faeb68a721bb758fe07915dff7aeb00b376c6ebe638b7c6129b853b641cbda63cca8eefd990ca82a282a94b2872a95f7306df0afd1a7c26ff08b3ed4ffc779aba697ceffbdd1173deb545047af4bf3dbbbffc9582df9363bf1dfbde3166c7bb39f693d77e317cef8cb6eb897dbeebd3d8679ee0e8b90ca826847e5e12a0ef1789ae6bcf9afa0062f8c53577051c19f8ef15816eae7915dd234576f06c40908f6552be47e6bea88656f391f8ae25777d11adbcd79f013b79942865b3e4fd9aed0e0039d83dc9b7d11cff023fcff9ba30efe6e3c15fb68128bb1fb616f63354628aece0039e7c73eafdf8c48662a2d6f3b8b8b2fd14cd05da6fb625f373f7c3bf345d6195c41d9921951698edcb979edfba7daafc7af5deb9455e75fec57ed79e74b6ee4dcb9f6cbdfb8fee8fe71f36e071f68dd84dc981945a1551b9170ef7e767fddbdad0c8139d1f09aba76c28fc0b3ca0cb7be8b1e7e653a8b399d905bae84ad8e710ad8e436904c83809ba8fd1b17ecf2edd7187b9857b833f89a15f78a43e57ed24f3427b63cc71fff3cac6ec68feff66f9a6ef8ffe3688eecff5b52564d560b28e70cf57447a3489aee44e4e126586bddf19976e4d103dbac6bcf43b9efd361987edd626bf2eff1e779d854f66e51bb769da3bacd4d3b45bd2ffcdfefc63eee7b4c775cdb995115baceec2be99709b6175e8d14690b5ced166812dfc71ea28b050432b451ad8579d46a60de53d44ef05df80ff9dfb72afba7a5fe331dff618be783fee09afd27ca778fb983744744ed22816ea34f3d7523bd77904ba30af9da5e8d13a33a857efbc0b5d30b561ea28ae82daa9830bab0af067d86aa05dcff634405bd233c6e9ef3e49b1fd649ba36b1f7dded4552a218eac95936c0dbc25af877ff2d8ddfd48ee05f53e12bf76612a0f250dfe3ea7e6185bd68aacad9d5829efdde8b3daae2bd1fece28bc5ce16caba2ba6b9e8ae35c59eef5c117ad85c0df8bbf446bfeba2893eafea3f7f97fe6afd82c46e6bf9f60ba38a825dba0472aece5922ae590fd9d145de5d2a95790a3eaee79d7bfbacf5e327229db⟩
private def x24 : Box := ⟨(76,⟨[37,61,383,431,1471],[],140848880436767,48,1472⟩),unpack2331 199 0x1f0b439fa79dfe9dd6b24f30d6ea9285de117bff8f7ff72ec7106dd4d2c21dd14c5fbfaea6b0fd146f537f560c8e187e18ef0c7dfa37b7a5d489545821940b1f096adaff2def0ca5b790edbc62cbf816eb563bfbd2d9416bd460e7866f2a583f2d5341fcebe5aac7e7fbf137f825e7b9817f25b90b3e86769683c58e788abbda8e0cc5ac5ff478a7fcb5fdf9a2bcbe37f05fa6d2a259bf9a0fceafe2e2b9fabcfdcd5e760a0a37f4b9fb9abbbd99c7ac7f022b96ca85af411db8f1ebcfc08233cb115dc4f2af06da35c29dbffa288af7e6b7e536df7e771cbfdf0359fe4e7d8039dc1cfbedf0f395e7bf5784ebe5dd4456c0fce72ad9071afaede8db72c9ed3f3f3d6e9b04f79b7ab18af43cfecf5b7a2ba5cfd145625dd1462bd0fbf9af9bbc11f3573f79df19bba7f23f7b8ee0fbbf88b1f78106fd967f2aff8f735f5b4ed958dcfe43bf2ffc64edf2bff2af3da946ef37f81706b59dc14f6461282f41174f7f5032d957de93ca0b431e8aa53b3f66be2c73c450277907e258befdfcd3bfc1bfca5fcf06f9bd81a77783fcf706ff01bfc0eff90239bcee3ee28938eed3f0ea79eafc737e8dd0ff8766edcf7e3ffe5b1e7e7f8f9eec7376e6ff3dfe2bbbb8fa9e1dd3f1affdc3b48f769f8d3cef7cebd62f72dfc7bfb4b1ddff81442a2beae95e7d5742a4572b6f2f98683b9b918acca1cda8ff7df6e1463b7379a7f5fd1fedfa9a4f8dba8c7b4e1ed0dd72353eec7db0b9bcafa3e0e6ea0b26f0cc7ad7e74f73d17f4e99cfab57306a5ab6b269d67ad5fd1d06b433bc028acae9adfddd45dcddc154ace5835a375f7de53cefbb72c3ce579ef⟩
private def x25 : Box := ⟨(77,⟨[37,23,383,487],[3],1101423105369,41,488⟩),unpack2331 211 0x394124bbef6e12c5f93225356d5542219e7e8b930135064a31b4847145bbf8dd7fed3ead3a77aea038ef395fc7ae721362b45193a9bac20cf2c057f255a070ffa3efc6ba6bddf536f13f8eecef5c0b8c7f3a7144ec9c379526c0e4ee35ddc151f97613699d84b756d5036aadaab6aadc3f553d23cc8c68bcf6be2a8bbb689de7d0818d05368642998fd9aae5513c3db9fa198eab739659dafd8fdf2dd580ab81455a95e7863fbfd0f5bf4dbe5caa997b063e3636e6584ac91ceddaaa19ab6c4e62f6cdace8649c68b0cf6b9d8f81fc6b5ba3f2f827386e7a79724bcc7e58fc0eeb3cb5daaa113bbd1a1c2dfb58def92c3215f5d004122762f38dbcdb9ca6bf3e0d0e43131fb6e21701cad2b5bcb7628afceb1a278c3ea88290b71701dc43a11fe956cdde4aac97032faa65f9a7f0efff5d89e584ec7916effbae3e0f9eee9bdd8a62f1e6e61778f73f31f94962e940f6d6c1b252de184a6ecf76914ee3dfc7f5d8ffe04e8f838fae6efb9bbcc3f85af74577f0e5df16ec1badb4db9036b7694fba3ffc577f9d7aecf34fedd17300ad9dc5db77f2dbc4751f6f4c7f1a30ebf9c6e4b0cf864790b661ede06cf3bb779d7dc7ba28bbff3d742fee3df763ff0604cdfcc7f1efc2bed2f75ef1ef7710b85a93ed9b78e7f8f3cdf9c7e5efc2bdb2fde8fef7b430f995f1b7fd886deb8606efb80703acec4930131bdae371fd8e059f366d472daa5e431f03d71aaf5f0ff0f⟩
private def x26 : Box := ⟨(78,⟨[37,23,61,383],[3],137960594307,38,384⟩),unpack2331 253 0x1926392acd5072033bc21687309565dd14b14f68583c55c1a5db94f75c7f9e9e9139da53d17147fba9affcf7f9bc0f85745ec282fb16a24fd9ea2e0e5bc0f24da1bfb7171021f13cadeb6593670afe3ff9feb3c3c9f0df1ef7c367afee03871637be35cd6ef7f85cd7f6192da1ed8e8a057646cf1bef45b76296190763946cb63763159f7471de6f992047f5be4613577f213dae9f1e3e7f8ff3f8f17aba9b15f2805e31a6f9e7c22f8bf747d9a8fbd14378be3e35fe27fee817eea5ff3d4fb605ff15fedbcf958dde71f4549f2b1fce117e2a947fb7e15f7de89a7d3747ce432b74637fcec6bccbf8cee7cabaf1f5373f7be33f8d77c3b9f7be8fc7562072f9d03069adfcd18d01b8e3f3abdf7b4e3df7dc145d7177e8e3bcfc62e3d5e9b45216e79f4574d5ece8aecd5e8aeb0552a612be47caa54f60ae8e0cef515d826ed872fcc79951ddfb3c5dccf8e9b55ca88f3d5bdcf7f15009de75b16f7d32029dc75ff6598e6f3b9d86d8f1577fb8b15914ba6b8d4557bb58e6d3b26dd23ae12d326862bdd47e8d1617dbcecfcf6f9c4f6eee8e19bb4aab5e654bc0effd74bd4bf96eb60f7d96377d864aae3f960bf7580d261685be3b3ca8e2fd9fbac077e3ef6a455de19c51f48e2fe99cd5d33f2f73db7d1769cbafcfbbbbd1823d45694c9b610eb4b30894d7ddbbfc06e1d0add1ef17fb7445e38abc11f064ffe73fed1f7f6827fcabfb47bfbd8be0ffc2352ffe34e4ee3a275c58d13a82269ea6be615af40bf14f60432a5a4b687af1613a849bf5853cd6aa355a5f5afc85b573c8b2e80b750962e1574c2fef60a0af059745bb1e6ff1dfc67e3f79a017b8fdfddfe71e7778f9fcb5f1a2caac52b56cabebaedfada92b0735dbe883f1baedf949c1515f0a0765716552a5e96cb03ddd614f5afaa874c285ae6e4b73b96a67834fb5a7b41580e65b0d3f9fcfe7bd1ba84128cfd58bac3505b2be69c2c6e0eee3ceef1f3c7efdcac1a83f62c4cb8d11b98bce2425536522636c790f⟩
private def x27 : Box := ⟨(78,⟨[37,61,367],[3,1],17243116623,35,368⟩),unpack2331 248 0x318c8f320f6aaa076a95a8c7271b6af1a36f13e133233d97016009711f1ba89678d17001ce61f690f037955464704d51b12d2aaec4d460b5560ce1ddfb36b5bbd0b839fdb3e2e13e9b8f7cf1ffcdf0abcebb0a26fcbf127898f6f34704da411369fad05b82d6990e78a6b6990d09c8194c775359fcf6ae43c119b659b6b63cfbb154d04f655da1c2eae0a79c973b667b41d3d4d74256d98339e8f8dfa74f457cdc188121950d1d9571cb3e4f06e1eebe0f994ee7b9a0d255cec9b845f1ad7fb00a165fb11df34178ed9dbb7b4f6f3dcc28af1783e6bf7047ed1ec57ef406058bfe82b0ebfdcfdb0e2b7577b633618cfbfb009772b7d4bda65ed3eab4b745c97e9a7acadf5d5824d4d7a29ab663fb8af45c96e5e5b5bcc7e5aeb8db5d76047e406809aa5c264334dd4524338ae1687392b4b6ced998076cd68a9ddc61dfff1a1d46f287e87754e672b2f5cbb35fcb639b596126432af5d81aa28babbf947846e1db30bbf8f5e8cfc50c67853b1ab37845767bb0581f8615eb8c6e7bf533f6e97fe3c3b2b1bd7503178bc6bb78f65bf3f8770fddc4df37b8ee35fe3c13d052794cfe39f947e7b73178b9c38c9f9871c03cb6a5735fe75cdfe3913cefeb7f68afdc7af0db7cee79dfd9ff1b7fe5575f60a1c8d13a159ec2dec97c5e3359af9e6bf409b4afae5e0cf98dde2e6dd3eee7c38b6eab235b76c15522ac6a45a96a9870b5d8370f9951a2779d8312f570270240276a6924124c1a8f9455db75455c8b90551a5da76c1a6dda1f90765c16f0f019d029d6968c8932da6432c82dd25866f6792c32ea395b0964124da627dc51b60d38fe9628e79453a9a06e4706c2fdb55504a3b0cfdcc452d990a726229e624781b70fb6d7b44c2449f6f6556d579fb25d971fb82d91f83f52a88e0578f269b27e⟩
private def x28 : Box := ⟨(76,⟨[31,127,863,26863],[1],70369602957363,47,26864⟩),unpack2331 121 0x3088289fd84d07d46da5344b425a523484d8366bdb8f9dcc73dae6aa3911f299abbb72096eeda6ab3bb8c5dfb18bbf5aacacd9dbcedb4ed069db9ed6379412a48cdad0cf6da50493369814cb33875ed1c8c329f8ca6690f36cc183f91fe237e6df9d3be27f81ced1bc1a37f1da125704fb75ea06ea12168ff6cf8d177f9bbf2b7e1cc6e5af1b9c6b5815adc2fe307add1f6df5468eac82461cdbc87da61f21ec16beb1895369c7c6878757b31c3af1b0e8c256086c2556addd86722f30f98179f1cede7c73e39dbcf8e7c73b4033db9f8e6930339a19e9da05223d6b6ca47c0ec14124dbc5a31f3f60c2d6b851adde70f3cb54263009f4c192cf6e7943d5707e6862661ec12ed9987e61f9ed⟩
private def x29 : Box := ⟨(76,⟨[23,31,127,863,28031],[],562957696850071,50,28032⟩),unpack2331 113 0x1f5c42551ce70d9b58ba209acf65ff96f55079d52447b750b7afa792a27ce057a8fe7b24f9d4e849fe3dcf7cfecf60b38eec62395f9dc3d9666aeb8ef9d1c1d9adccd7eb6eb153c073c73e9f1f5bbb4c94fb79ee7d13b9df98fe33e2b1c77fa73b17fcd5a3c47b738a8b1b453cf7ee7d3cf2f88f634de186d3b99673cebbd127ea69e7ea7415f2d556beee5f0cfcb7e4a7bffc70b9e3461e7568fed773d8ddb347dba98dc48a152f449cd3a81f21e69d70fcd7ff9ab6ee28f5c71ffc6f2f1b73b35b7f4d3aff44e9e8f01ba8c0b04eb67a71ba0709adb06b79a7f25c7d79df7e356ef43a5f04dd7a3739b1dd1e81cf3b6f96a7a23d75fef3a053defebb7a217ceb8a3fdcd7cee219415cd66c1e2f1b17c3a2a949c0993664b2d547c5c07e3fbb497dd065ee88d096a7176b58ddfece1bf03cd5d7e⟩
private def x30 : Box := ⟨(75,⟨[23,73,127,7927,27647],[1],36030116457583467,56,27648⟩),unpack2331 261 0x3c269529aa7c40ced1c5d4d04f68b9eee9f0e0cdd9ef75fd167adf8d583e07e2b439fdb8ca16aa0e78ccbc3964521f637ae7d753012432817f1ee0c27575304124c0d049306888699d1d906a91e73cb1b87934b760019ed9f6800000540d2918c6f1b04f0e3de2c154a588f369dc8e509eb0ebe6c3af3b486d93672f3e39f1cf86cf8e7c73e33db9f806ea82d37d4a3cf6c3104b369a0631a983150d28503eb6a2dc5d5be5aad11776c3ea5593d8efb1bc425b2b67c73b79fa0cc36cc3e76cfa70e45dc955698b637eb1bebe372d52b4fab5cf8e7c007c4467db6cc86ea9b032f3db9f80f0f0b74f3db96a697f0dbc3f0f0e5a8db4d507bb0b4df770e136321a5bb535391a7cc3ecfe6f1f767f30a31f739edd4cfc72068c8d0ca45bda5c2d77c95b737e3424c9edebcb027cfb3df97a7f1f972a684b70e2eb3f692be7196fb9afbb3cf760529a9b695b04e5b4fbda7e375c46e7c6ebc67b73a6cf8b78e8bc8bb9f1d529f537d04caa743cf75887f3535fcb5ded0a8f750b9d3f1cfe56e5db360f76269f4f3cbfaeb833cdabf75c77fcda56bf0cbf6c8570b52ab483bb502ddbe7ab555a5c0dc86fb4a05df25f3bd9260bbe70dcef5aa09ebdd0f1db85c368fb1082d37c7c960d5f03b5f92e0c27ed31f9885a94eefeb67b7eb26b772c27ab1dd3e7f58f76757d42747cb41a16a57b33b633f018fe9fc93630fd4a61ced8b6a0ed429f526e5b72b755a0abcf67b3ef7d8b6d411fed9abe9a31fd5a9645bec6f7f5c8b5e0cf9b78feff0da1ed9a3954d127eef32a37aeb9b84ed3fa6d57d985afcdbbf395af7f30137952aa7ccfbdc6f3a727b2aa0b5af260ef3b08bbb8b7ec1bcfaf5030799307e7d324fbc5bf94ebd40ceff01c55f03⟩
private def x31 : Box := ⟨(74,⟨[23,127,991,8191,15767,131071],[1],37779151175343446764947,76,131072⟩),unpack2331 307 0x7d4a36a625cfc7be161ddb7422edde3ddc34e845ffba3f2f8271b8e7c613ddcd449058b8f53e7bfee3b6e9efd9deeb0b5cf7fc1ff47f8bc5e394b0ca66444e62e503332a6786e6a9d3cff36e419efdf8f3297cf67f9b18d87fc8df8b68e4160e556eb19ea9b377ca3f7589f84aae61eeb19f9260d6e50216d1d173b5ce5493aaa7ece443f89be55d5da47e35bfb7ed8ff12e872a54e8799f4f3cbfe88f8d7fa3f1879eca92e3ff8fef7e75fe3fbc6f2a5e6800fe3dfc7801b3db78673f5f184dc6cb6f3d71b6a43ae6c93f0e611830f21f758e7e65eeb1cf92b383962dab73eb70e5098ab2164fd3dbb23de9f9e1b1e658a3eccaf53df8aa54fb75051c1771cf9eeecddee2ee7cf6e3b3dfa35ac6824b6439063566096750e656ced069a89a73ddb096d564217eaa8149fc6378fd85a42fa9643f25fd55c49e38df637bef360fccac19e8e6c5b4d993b9f00d36958739ee7f3db9c9b4a31ea81dde425fc303deb4396eb5634914e381f96e2e4e04e411812de538ff0d76d54362f9add7a7f0cb5d9e9979b65b96c6f6db9684fb79d38dd663ce546ebf19f5034d69340c7e6d854c544de19dd73d9bfdbdc4b9afe9debbcd37f78a1aff3a833f9f5e74f576d7d0664e669c22f14c8dd70fe5097f71ee9bd8615d99ea185d153150add07ea90877de8bb9ff8f7831f8c2541469f478fde3628fec6bd67bf154ac7cd5d70f9af9d5cbd35f3ab980af17d48d16e0f954a75050fa29778f3c1057e805eeb14cad04d67c95360daf8d0b7c767970c2f142834615d16ff3ddd1449bde2e95f1bceefff70501ffb1debe8a71bf5183827395c3b739f578779bd1626f3dccee7bf02e0916ea2ff1efbf86377c5fd83d026864bbe28fde935bba7c79a14aa97394ce849aa50367334fd0361eca939966a97f5c28e469b4c360b4cb93cfc0034e5d51a193b163f7ff8d6a7b164d2a832304cbd5a7c5a7c34fc67e3ee7bcd0a41b46f2a27cfde0fe3dfc7a0d374a0d2a50640d352460973aa81a65b000079dfc2a9a7d1eca0f01082dcc23732c1a6aea40d9d9839eaa0692b825cdab9ecafa06a7ca972373c41a65aa411b0fce25cdaf429460d5fdfab4851a1fdc8237ac82a8db37cc7ce3e6f79dec8234bf554a3043f98f9bc6f298272e3f9e211b2fd54c13a3cf08554b55953c37956a529329ae48637a955962e58c1d6ac6857⟩
private def x32 : Box := ⟨(73,⟨[23,73,991,16381,131071,195071],[3],4835718056063237523445791,83,195072⟩),unpack2331 210 0xfa0cd4c479fac69377296b518cf973e9fc0dcd08e8bfc2a3fa6885a4815472d849618c2df2d184fb7c946fc0de76f3b67dbf2db72300f1addaaa047e30781db0394b65a10385529cd6ec5fadcb50a04a901ccbe2c6de0365b665fe37ad5810f78f7753747d7b4bbc43f1e1e7fd33eff7be8eea4667b5fc297d1ecaa147334fe02cfde86babc877ce57f1e8fdbb83e615f9caf3df82f12bfdc33d3e53ccafa6c7f94ea79ba7b8dda84eecd7e7b58df776ca4639b4971e7e61e425ddcd00fdb3f11c0003d836000b7ac8f9e2139784ca1f3c0652153831f3e28fd9f747ee362ee7e37d7e61b0251cfb7f301853b197e5cd1b50ceac2d659ed0b53647e34027db69db36992fd2004fe0390ec00196d27ea5b69d453e4210fe5fb607f98cb55a7ed92ebf8f5b36f5366dff5f259f2fe17e2db7cd1cb9d4de504b2e869fc4387e033f37771eaef28d2db9e9fe13a86eb19bb4d94fe13bfe4bd51bbfbb1cfb496e8f66b178fc1ff80ffc67f7dd6735eea6ff064ed615f10a77e35fb75c1ae7f9ff9b4ed74fb7f35dbfc91f694f3f1aa846f761c6dfdd3d4878d7e3dc1f9ef365e7977c0df45174bff379f6578f9dd1ee1ecaaa35a42d7e4852d56fa7a04e8fa7f1de41392146aaec09c9a40bf9c7b9f298593da78da78c278dd4d5fb534fa09367a⟩
private def x33 : Box := ⟨(73,⟨[73,127,16381,131071,364687],[3,1],151116549551449254652059,78,364688⟩),unpack2331 208 0x4823550f28728f650442551cf90eaa3d946f2a37d33065b90eef32aa8a7e47f9a38f3bcd00f94796e5d7f89f745dff6f9b5bc879fbf8e376f95c3e24c777fc3b6cd3beed7be1d03e63ce1bcc3e72dbc2fe61be178d0d9f4e768e6b701f8033e9e3ea7025d9e45da76c8336ff7e6be742fffae93859f8ac5d3619fe5ef9eb8dfcfbd6e75ff0e95cdfe3d1f74de7729d91e098fb83e3baf63c23d77f74441f8c7ffa681fdf2ca83bcfc7cb5f55f02fbf9c747e708fe5e8fcf0cb97865e5fcaac0f3e778073f4c1de7b7f4f58773f1b93ef0349f1ff8bdc79cae6be71bb9db0328043e5e0d2ce8f6c4f00e151719f96bfd85df0efd9fe63c0efa831b6af6c876e7b9f9efbcfcf1e77a483558cd211b852b19a7092b45e415442ded4de504a7d576819527e793092ab96169b00064d30db281ed02506d25ab2962da7b9f2d95c6f011b2a4c6fad5ddfba23bcdf96fe639817ef17bfc5db7aa355853f23987ae19d78d2a993fa79d1be7a7f929835675cf7ce9fe375f58d52175e40b6ccaf3c34ab8dc903390dcc97e2cefe47f353e70db98f3d376398bb4517eed03b643ccb4f8db66ab4ddbea6a64276a84b45c338f347db2ef698f32f96b8925a19efe11bcf450e33dd60cef679a5fcef6d9eff2d7b432ecc19d8be1c43ca9b7ca036e609dd6099701b7049a215a6604ca0363069c6840d3eba8367bbce9f9b76b538409e78f3c5a76da76ed21ed9dbcf1e780⟩
private def x34 : Box := ⟨(73,⟨[23,127,991,16381,131071,149503],[3,1],19342842001403497272275211,85,149504⟩),unpack2331 192 0xc49959331ae5b20428c669767b858758546cec57e925b8fcfa47cf12dc78bb9f2d2926c7eb7cb75bb1bc64d957ab643b42a9d0653eac51e7ed08a8499f4fe5b9bf29feb04f0e7d3fc601968ed9eb0c97ed99769379527334b7c64ce1e7087ed0fe3a1f2fff1c23591f88505e2347fd1be17fe76fcad5fd317e75f85f0ed1d6f0bdd479f9a9df03f21bfb4e26d36516e5aa45a0daa827fc4b2d6988f3facde54493871f3afe173eb6497bcf39f636739b1653b45aaf8080deb5a71ee8dcb7ed2dc78bb9e5b8f1773ca76877a365de2eafce8e89e3698759edcfc46fd42872aa0cb4d94d5b04fb656a410b9007694da132f698fc08c3c0ed09d7289d6f289d9f01a1b4de542311e78d8c5bed9ea2498fddd96e17dd1ed84fd73873ed00caac7b298d32eb7ac7e21f89d8d7b735bb3fd46da0eec3f313edf9c0007e602d6a523f36fcb43f31985b26f29b2e5550be9a59f6c8777faea6e59da1fcc68b8b3edb8d00f87cb6ea837391bcae1349eca0aff9e3c0f79dbbc3edd7e5fb7401692f87875e39b5be1d78c9b8535436fa90daa8853d94dcad32fc356390a15675cedabf5c280c91b08c32d1db81b88abafd60940c25a51d4d1083aa10649f2a3b26842b42523a9a103e5836cc30c943⟩
private def x35 : Box := ⟨(73,⟨[23,73,127,16381,131071,190271],[3],604464678837091739888127,80,190272⟩),unpack2331 166 0x3852dac633ce306378d8d905531b3e38dc83b40c6dcaab43bdfaa609ad08cab844eb7428d5604cad46d6c5637ee76fe3df4763aef178f9b453f3ce7e217e143e16d4810a1ecab91e518f69fe8f655a995cd7374f4ca7b81213fe8ffe2ddd7b8bd4df7c02a61dfb79f073e3efb0e3f6f3d927e5f453ee8cfe3ff9defd6443ed6bf1dfcafe6efe144216bea2aca6434ed57d4623cdb548dca055073b65246ee777c4ffc6613edf064813f8fcc07c047443f02ff1fbdfe23fe17f97f74a3dfca7b731aa0c1f9b7cdb85a95249edb7e1cfe26fc2f6cc04f62fcb7e7123282d33cca8c329d4f3ed8c9c7f6ecff02ff3bdf89c27db78feba67dee9ae70de39fe3b96f3beef12adc85c8d376f62334f6db3eaaeadccabb4fbd6e4bf850b0496e4690e37b4daa96d8f9f36f401c6ffb96cb96cb9ecf67de000e7aea7eeb0e456eb19a15349555a5253d95570a41e6557ff31f98fcc63f9d799ae7b74f649fc46f828041f8e8f77ff8ed9b7c3bf538545c67c39765dd77ba35dbb1d7788abaf2ef88a75e9f482355f4ea9a42d3b296a9dca355d21482d4e1566d3c5a7c73b79f19370bced⟩
private def x36 : Box := ⟨(74,⟨[23,73,127,991,16381,131071],[3,1],9444810245295782030301,74,131072⟩),unpack2331 298 0x4394d54c9923392847c6d304294a83697d654937515adc7b03c76f60c481ccbc9695503ab4a40b6e5bf380426b592e806741b918e7b67ec3afd846a7bc8a1c06e3d44dde30336917f9d69b639e5f6e05388abb7eb1efb79b452ed163fc6e81c7e79c7fc612dd6371f8d4eee06be2e9f0f23bb802ec530120d38ed021db81804e81cee56c6ed31bb3dff1fceb0bcfaf71ef7f1fdbe686cb293145102c685a52af3c686ff8d5715ec147d9ca19ea7da053b4294832125a136cc5d7f879b5f8571e7972dd51da2fb0f2c92509a49f2bcf6cd00fed2201f2d6b520c85a7e8086d3642a83e9a5a68495d684f416e172cb75e6afd84db7bd688d6e8373dde9d1c29fe44b7be255d05e25670b3eaacada6379581de28b167c5162f3c5162cfd503eab03746bcfcda128d5234d833d5563727234ca6c1be773de6f1ee63e67f1587f88bf90bcf85d8f1aec2a26bba7b597c1aff32f3c3e39f62fbc6934eff4bf9d6373bc09d9efb4d86d3e6d9f9dd3d1bbb3d7b47fe1dc5f0ede817e5b2fed5fe9a391a65f5c243952ce679cbda88fe6fc3c7eef51fec7f8f379f5c7fb3b54852c57c97d05a1453fe0587f1e85a423d955642867fc0b04ec2a267e770bbfb875e413f1b5f3b621c6d7e852cadbc827b7e27e7ef69fdf9d1ff1c1e7bf3cbed8f55c6da596e6f005569237955ff0ebcf03b55ab02df57f1a5d7960cbb0675b066bb04b2aeee583249235722ff6bd3df0d5eca2746e7c14effe7135722ffe7b0be71db0a46f7fa2161ddcc3bde9b8d5043e59de49bad8336ee446bff9e530b15135dd9f8dbbe92655a8d26704ed30214971e5b914d52d9efa6aef45149ff3f0ee7a9a377a79f7feb110e41be1afe81dc88d69f34f6f97dfe5535fe7c6b50f3e49b7fd724cfb8c1ec1546dd26a827d33066d0327556812eaab51825c60f60c6dd26b413850da064e95a04b56304b260caba6094aab6376c2518bf6e51f60cc6c138f96feac932b20eeafd6610459c51716a22a215dd15c517165710ae2d118285b58932a027b66f37e3df37a1eca82acab39a2702d2f1f845c5cf8458bcf8f13c7256a46c0fae054da38169afb2d5facfed4d03d7e3de413681972abf597f2b62be0375f95b2bf6ac6f2b3c8b581c2637957ef0158b4456d605b5fb563795826872a7d5b2af884dcabfd4aad2ea694e8ca11202ab5c6d803540b17f50c657f37bcd9e⟩
private def x37 : Box := ⟨(74,⟨[73,127,991,16381,94207],[3,1],295149439012503259179,69,94208⟩),unpack2331 176 0x2d8a4a9c31c809d89344118e8bda9bca9cd0790f9a8927e3625e03aadac6480af46e5dba3b7aad6333025b90fc556ce2c19b5c4b3e852a7244eaf89fc77a7e76eac23249ad7d05ecb40c7b40ab4652ab3b09536bc272bc97e37d75328e79d3e7d65b8f0eccb987f8ce669fe6f36dde3f61f873f89bf0adf0a1f94e38007e17f0bfcafe13a3794d088569d093fb8b8cfc3a4271eaa79c3e6bcffbdd5e79e39e0b74fb3e5a0f660d2bf3ef7e5ecfc6d21a27cbf25f9de0d9558d13f2c259977dbd3f36c4b74e3edadcab5560727ab32eee7a9b97e15dd3d3fca3a3853bfc7b7f0ea3be185479db82c3a9f6dc49e59d85aa9b90721b0e53dbbbcf10e48bdb0af694bf163cfb6d4eb0caa1db256bc87151dd3eac3d952d1867125b7a98d7de79a7433cd75afd8d7c13f25794b45873b6e9acff857ce3571bfd6fdbc6814dba6839bbcd7ff1ff3cbf815785e52d5f281b2480dd2342556b978efa7e7c73e39da128db8030364924dd236510ad6df98f9c0005a8db8001a72da072c2d3ea37c6b439da15340c60110e564d0da686f2810e568da64bc87cc36e65e7b73dbc6f5ed3cbe71e78b66db4ed⟩
private def x38 : Box := ⟨(74,⟨[23,127,991,16381,126143],[1],4611722378035101423,63,126144⟩),unpack2331 131 0xca54d527b2be9b2a64549ecaf1a2df144b339913da2ed06a95be5a1e2092433d30f220023f98ed3eb6fcc00004fb7cdb971c8f0fe7168f87f2d2f9edbf25fdd62fd2b53d952c6b99f6ced2b7e289fd57b75cdfdb1f6ef53dfcdc29ff1fb4368a279cda361b4bf55fea1387f145f145f1db85a566caa69d88061d76e4e4513286a9cd738fcf5c6da959fc647f1beb8d0f8df58d0fc6c3c0dbacb7adb21e5beb8412d582dc0ed9b7f4d81dd4d25866d21f75f1aff73b7368c1a55ed747dcf7be71e056f2d961bae1a4537475dee8fa637af9c78163037b561dc47dc67d827dd68197776811db95b9dbb40bbe03bf21fc46960cb6e552c39b7cdbcedcf4c3176de2edc069a83cf6bc87f3b790fba2a15f8c686aeac68744a361d6343d638ade41396db9ed⟩
private def x39 : Box := ⟨(71,⟨[991,18541,94207,131071,524287,1048447],[3,1],2596153148165844142474406360366691,112,1048448⟩),unpack2331 304 0xdf5241eef934b11e438d5319e6355f50b3c396a4fb5a96406d293fec02ff61cb7257e63c5e06d14fcf937633eee39edc879b63f11f6e75b795fc1b97ca3fe39f8487da63f0af84aff01de56e4ff0af84afe41df2458d8769e779e79de7ced8c930213306760956de40af9c7902bfc5838e9214dad4686e9e779e1256776c76ab616d6a656b926bbc6e8b6650f2d76e8e78d85d8dcb6e5dcd8af3c5b09b72cf5b73af32f1beee6d5b169b6493ccbfe3cf1549305903aa21321a427b666d1b2b52ae12a82792e1f1c6084e3e37b4fe021396893754496c2c819f90061cdf0000427db60e9e00109cbb85dc5c7dbc910f97231fe7747eaefe8bceaee41ad6dcb4b472c1b4a123cf6b4a12ec6f8c06dcd92b5da6d96d9fd65b2d536a52c2592b0c973eaa6e8e42ef3281ad553d1e6edaaa53a3f5546dae53eb9cbda7973268b7ba89f8fed3ee8cfc279395a720f8cff85f685ca5a0da0fcc4f9590f4769b3dad4aa9a4f2d94d6827eba69e504972ca43ebb4f5613779c39a19f7839bad0dd2c6e1fdc5d4e5bbfe4a0ed3d7997ccb51bcab4825b92db92ed92ed92d53ead03590d2415588f3834ed3686d684ecdcf6f8cf6da9bef995f38f8c579462f681a3302793406434871aebb8cf36e2d684ed6e76b7a4477711be4aa8223e3e7d825581f979f120b4f59eee729bce32dc3b6614720cbb0cb5a025aa9b6b68470769d66d2ed0964796dbe33e550643849a3a6c1766c1d7ca3a3e373849796ede6ef32f28debcd1dbcbbf13fce038d77c62f681a68ed3d60d3d60d8e9f2b369652a60f530738864d3aca54c16b6ce2d9e3b4e38342da482ad1ab28d6b0b4d9b0ce4e43bb03976c0776cead904eaf9479f2b01b2ed92d5684e5096324d824bb06176c96dce2d904b583497b4e3cb17ea5a9a3bb662afa80da4f946daed3b3798425b2f8d77c96d209492969be4e7cac6e5aac130fd4a30793db25b4827472d2f28d74c1ae09b7a8d5483cad9f56a3482cc09e5a5⟩
private def x40 : Box := ⟨(72,⟨[991,8191,18541,94207,131071,442367],[1],633826832851108777357117563609,100,442368⟩),unpack2331 212 0x846d90d2d904fd3a1e4259c26ab8f0b58d743c84e5c26fa732ccf6effc4afb4ea9550cb49f3f7823f3cf943c32d63f1f74acf6de84fde9fbdf9576f2147cef5b0c8987959d813f976904dbc06ab6fcaf3c1b769fbdbe176aa13d6df97b907d46b9a27326dc91213f7a7eae6bf2b9ecb11fc54a6fcd7344399350b419fe907966a822ccffd7f8a947e5b641fb6b0ccbc89fde8004fe16013f85bbe71fcc9aada7ebf6a13bcfde9fbd2da82e4790009fd5cfdef99371f9fdecfe1613f7a7ef7dafbf6be87b5f43ed5ff2e0d6a5349bf2f71bb40aed67532bb7de87c783c6f7cb8d57c570e715c66f36570b715b66d4aaf1fcf3ca1f37ddd63cdb9ffb317cce7ac9fbb0667f7f1443a66bf3cf656d9c3ce6be7cfbf3f5796ef690f7da137dcf3b84ed146379953e56dc139fae7db17b1570de7ea6aebf6165b2b8bac677d3dfbc7ff1bcbcb77ddd639f3d7699b755dcf74de7b57767be6d920d9f2ed22cd3505a6434f17411a596dacdfcb1f8cd0c959196e19b70f9b9dc6e65a0eb730b672e5b49cfa334ee7cd5d9f3f18d8167f1b42170326843cf3bdf362dbc48d0e754a3050998539f8b670f395f257e6be5b2e5bc67e32ac981396e39b602a0e372fcc07e625b4a4e79dffe716e766f2933d243be7b8d78d9af3e7e33f1906c216a569507c6b9dcf5c8da836a596ba1cbb9f16ad29872b4e8⟩
private def x41 : Box := ⟨(73,⟨[991,8191,18541,94207,131071],[3,1],38685807230150388678726429,86,131072⟩),unpack2331 295 0x24c18a479b5269eec8237d2b1663064a8590da46fceefb49007e3443e00fb46887c5504db92e79ddb93703cdadc06cbda4a5b7956fd3fb17f6b661db81bf39af81cad91db31c9b21c25a5bb80cedbc0dc61fdf8d10cf1b7d6cf1f1e7f94f840db21184da9c25836092d6c6c3e61bb40ade6de76c1a524b8d8c3609d6d30ed396d818f21ad3e3744f532da4337952695714b672f3c6e9aeddb25f4260924f8dac1b4f5aa51b59b3b4067582a9b11e6a946ecff18f655adae793e747f3df1bb72aca0794165ee3be6099bf1fb304424d09e4c138f1bb58277637c481a69336064e3ee7ded36da0cc212ddd9e5e2eb3b04fb637db8d0b5cd3b3f1b2d824a5c81a7a834f60b4dd9b76db28fb8d6e7ce39cb069f594b7aa0d38b0379d5db1921d9ece7c66f3de8bbcff97f13c86d67d419d9f1bc992d09487995abc3b24db08af9add9f9e17f88e001ce1bf3857fdd9f8f1fbfe1087bb0e5cb7a33b68c7db9e301b56d04b65fcc72d04f3c769db3fc90dbd76cbfa9095abe553676c7cf935a9e9b9f92dcc3ce8ff5934f27e2e9e6d96ec41cb640ad0994396ddb65df25c1a4b06cb26554b6de78e52dd36747b5520cc09cdb896e565b2c837b6d3476e6558265da65096cb94b4ba9b3751ce0d90efe5bcf6cdc3f2bdae5bba1619f584937ec8edcdff96a0ed21327a21fef77c66fef7e6ff9f3c3e77b73ef6e6fbb677d943195c2d94af866dafc687573cefcf1bdf73d9e0b67e67deaa1c67df3d506fae557dab296f90b4d5b433df1b86f84db795a09b5c90b4eb804eb490692a9681ac996361f9479b654cad499958b92b4b90cbb64b0926824ad9da12ddb9f1cf8cfc5a130f9e3eaa80dd1b4d418d20dd5460fab51a41dba9a7a695a8175b32ed32c1b23da65dad4d1239468fe06b794f24dad9abade0d03d4d25f60cd3b0656c6846dcc76cf585b1d216daed8ed56cd124c1ad90468d0be82375⟩
private def x42 : Box := ⟨(74,⟨[23,991,8191,18541,131071],[3,1],9444877411375576545381,74,131072⟩),unpack2331 263 0x3934523cf9b67696ce898d42eea33bbbc8a3341a6584aa696524cf081a4c849f8671fcdbf1df08ec09fca872b681a32927f397e237e3dfe3bf95f095522d2d5f50190d201b722dc1a4903da027fda5ffe05837c767eac5bf3fc77f2bfdb47697d4af6855646f97f2fe5fb17ec5ec1125ae51b97f084da552469eeb47e76fd19b4aa7d6f9d078df238f7cf88f7cf6bf5180adf30df30c6f2b2aa3267d41b9612cda58349ab20c9cf8e50b57fe6ac27ef79dee168401dee658353eea8668e72e6c1b451e7772ab5f58ced56b18a13b17c2d4d34028fcea4bb8dd04fc60b27ce8e2ecfe35dda4a11a5ed8a7631ad8176d03a2d092e0d03c1a76da076e501b6e11b66f28f81b6d6ce1e72be38ee680063645cfc65608e096118b3260ba520dd1b5f40d3ae4119d18507151dc280d531a26d3ed3cdeef4ea3e3320b39b842ad5482179304bed2d9f28fd4d2e8e8a4ecdfdd463ff0afcd1ee820cfc93edaea69dfca37777bc7a0b0691f534edca3769fd70d7c6640f9e9ff0bee85df17185e2e1c661e869c1d9d9c1971d6863b8bbfc7c6b3b173daf9a81ae94837a6ab280e70778f4fc1a3bb40d3ae40deb9034b9f6b81268e3f829bfee453ff0ebefdde7b83f854f950efaf73ced4f024dd72834bfd34eecc0d5941a37903126dc823249768b7f3cfe0cfe6ffe09eac2328e6436e9bc0773c2efbd8ee70b5c7f817ba89e5ba4bcee7974249be4f150ee7946c3af8c5aa4b6eb7bba867cf3a9a01b4942c1c95a08ddd69ca1b4a7ed0b3564db49b09b72da6ff8dbbbe786e41b4d18e89b3960c1e4816a9aa4d2e4d092fda3be33a706704e4dd482d03cc1ba6b5a82b553268f9062faa5276aa86f2b94ed49b7d8c28316613935f718506295f6986feaa03d955fce40d784e4dbff31da812e50aa0649990316535031736a40d5fe5adda906d9db19db0d6aa92d5990461fab52686d36a08edb2095ffa93474bc2fa09f2de5e9508254eb738⟩
private def x43 : Box := ⟨(71,⟨[23,991,8191,74167,131071,221173],[1],309486869877631634015179953,89,221174⟩),unpack2331 174 0x6a6816244a4ca420aa7d329e7aad6777b4d5d56b2a8328e5df6329d8332286365d78dc4da1864b1b736f8d4ef679d2f827c5d3f9b7cf1c6e9e5595ab391e7c2b4d5fdaad64ace65905f61d659bbee32cd83995e1c6cabfce3e35e9da5f3bdb4a06d7b9e753e98499ec9769cbe71f380c6eba23f17336f59b75eec79b1a412f3db86b75cfdd4d4102dd1ab9da7405a548d31baff63753f2816b11e71f9d0546e1d8567b55025647ce26126eaf8da3f319da1fcc4c2c54b53047072deb36979b178df54849a923722b9f38cdbd79e002dc97ccb54a035416940f77cfa6e7ac8499c8f3d3ed818d9f6cce1e70f3da001b496001e6df32a3bab9e69c7756c1b21b9b75a9a5003742a457de28b8a1f7b3d766ffbc5237f79a77ed4372b0656455ec3b9bf5ef148ac3bd3f31057535a6ff148dfbe5aa5b84e469c51788c8eeb0fe7b9af47ebae3f14517a462d174cd5d667f4f663613bf145e2c4ee8a6b17cdac1fbcf6a3c39d73f9b3f357eef61d02c517168ee88d6980575fa9bfe9ed2ec5159afc47f8c6ee3dffe2e33fb7ce3e6f7b8f69f3abfd882c7d4dc20b59fd90214aadfddd446b37d34aa12576aa8632baa416c5601fc7b54c98370426b50c56de4a85f4d6832bb79c5da2357904a104b4d2ab742fa953049f4de53210558ee09ab8416b10b7ed9bf0c62b4325c31b7e11a5⟩
private def x44 : Box := ⟨(73,⟨[23,991,8191,74167,110587],[1],1180613061528981113217,71,110588⟩),unpack2331 254 0x768a299c982d5895345cc5feeb9a0f74f70f306f7ee3dd3cdb79f6dffe9e33d83bc7bbea7f0e0dfc85e3e75f3e7f920deff9f2427eb9f0e048b91bf82bc50c70ebfbddecf62bd85381410ca99f0e4581fb0eb70027769a4ac4799423299a66d48ba7a656905134f2681b231f71b29505af92f691be6d6c256cf687995b90fcdbe6d816c98cd36c27571759f9edc6ce8e0d3e8b665cfc5b9d760e4b3dbabcf5cf9d013b3803e71f380b646f9e3cdbe6df3c79b676a3e3c55dde823db8d436e27e3e7ba7b919cfd5e8b985fa5eee3ff1e343a158a82d51838564065b5109ccf3faeb34679de92b7f32cc3c9736deef8a5e75eb4518feeb358b9eee0df78dc57ba9ad37a7b753763f50d5efdba5f8f33f7179c0ccadfdeea6b9f7535cea9d837aa5284c15db9e3b66fed9bf6e625be36e5edb3896ac6b91a7145e2cda43d7c5178a56d485afb6b2c6e16fdb37f6cbdf980fcbd846eefd1b01877b48a70e45fb8eeb0bb8f577b4c3e35dce54f0d1f43a15725aa98367d4128db3f722e3e37ae4591a49836925501bead0272deb9697369736e240d9779e2d0e3eda19d30788f69a418ee5b8cfc5526092ff31f2dfcc7cc2b1eae32104a5487283bb4b817834b9bed2e05eda581bfe71f38ec12fb455d9f037cd5b779a9e3c54ff948ed8f6d2116e78f31c2d8ddfa9a09caa68e461318f6da9a717ba388e303c76e1dd6b69d6e3fc6186a686775a641dde7c4b76cc1a480031f3e3db0b553a872200355fa92529b4c49f3f5cc3cf2cb647fd13d67e7b2821bca5514b4f65491bca64cec569e5cedbfe5adc952676c67e33b5e090945ee822c38d2e18d1edc2dbcc05a50ea4f94128932ad5b9c6a934eecc0c8fd145e48316d849769a11239f19f80e4d1da123e7c04ca1e121a1935aed9f8cfc04b504bb3f0d6a5544b61ffb6a84a4ab738⟩
private def x45 : Box := ⟨(71,⟨[127,991,8191,94207,110587,131071,149503],[1],162260365723575092185611830065809,108,149504⟩),unpack2331 219 0x6a6940b9aa5b3eadd3d84bff376f6b1663fa67eeb9aa5d3dc3bb145cd8baf9ba8b35ce569dc8f33d95c2fa94994106494f946f2a416c834cf0b393399a7f357f02771518bff02fb5f7f098fff217fc85b7e42ff2f7e5ef1e5fe0cfb6beb49947b2956548344fd1f68aefc47f8ff83eefef4dcff9c7e5b2ac9ae479ffe221c78d1fee9a1e413fdff7f9eb867d7f209c27dfef73ef09fbe37fa83f5df63e77630cdd8f02a84d9c1fb955379484872a5af9ef79def3c2e6ddef3c2eaca6d7863772b8857696423d95c2b5a4ca94be60f79ef31add6137759a052a95759a08f04c0dbfe85bc29683bd46f290ad40752cf69a41c8d3f3af42439526f299d492dff51d453fbdcb28fc20f3bdfcdffc28fa3825de4a1b7903726f97f2ff877cd67f1c59cedd12f2d7caa4209f5d37e3db7257e19657f0cbe1cb2ffe553576f7e0529daabeb7c7b3ef5be3dfc781bc29b49f829edec7ca6da95e7deb7c7be77da816ef90637bfcefc2d2e679e5a6fd71f872f9a154d2bec6ebf19c771aafd067d98dc2fb7caf8dc2ffe3de727d04394932a7d350a10b27b2ac14995548354e750495bbc79f395d7bf12c010de5783411e5d1f7d3986bff97bf3cffc66fe2a024bdbaf177a6dfb7f14fcf9ff3bff37be37bfc760b8497b3d94aadf5f38debe07b3d681f7e07b3d9fde1fc7a12da778630ad8afd4d0aa69411671dd7e0dc7cd6839704e4b6be9a10459e2fa3de516fcebe7b52766bcd6a157d4b683c6e0f64ac155a4fb508d2a95f2ddff553604b7fd54d024fb9b77f0aa695a42ca5e785e3783d686554dfe9832aa5784db7b9cb67b767b95f3b09f75359a6defedc7deeb34057b66f96a81637950869c5178b13ba29ac58dd70c1f3ebb7993d690feb745442bb4a3145f145f6215e296c517c531fec42bc56a7013032b78fd5206f29a7b2ac1dd45352b6a416cf5d526c8697e6f6d2865427f50324394c9329fb285b34bb72f70c6ded0e6fc38d7e1c6bd⟩
private def x46 : Box := ⟨(72,⟨[73,127,991,8191,94207,110587,131071],[1],79229224148150751018706404519,97,131072⟩),unpack2331 266 0x1abea51ae489009d86da7ed9ef1f9d75437eb8f658ae3c9504f2a0091fff1bff1f86ef5fd8eca82b9bcfaad9f5855d7151ed7a2e2f9f45cf6ebfb35ba68dd795cb60a7e418d52ceeb35df85a72b07763c4867102c7f834d5ec15d1c19fce0453f6dff7a8fca2d9561d78b1ff4535f745f7b80ffde3bca369c3ae5cab6a525abb5ae6af1b4a05b817fcf3e0dceff5c7be2bd1b0b706fd85701fff04e345e295096def60ceaee4535c5c3ac0106bd73d6bc8fef71ba28bb45a78dd53ee3d4ec13be6807ea4c1e13b4dc4d3b5269b9966508de121419674f9485212832cc1636cf871a0d53f94c1927f2f7f60a21f77f4667c629ffa0b8499538198dd0ad5bff6b3cfd5167e63e5967c0261bfe0c9b78fa90650afbccb946d1fe2e21ca34aee3e67b2beb26c739508c9e0d42e141b24f6555429699ccd3853b8f9455296acca3909fc7f1eed3a03e4a6f2b852b553c0bdfe9a05f78f3fbc7783ff477417bb19b7d24ca84909d8533b7bfe3bf11b3b3bf8f7ceffe311597c7d88aff1ef6aad6ffc7bfc0bfd7bc19c3bbc67ee47e6f7ebdf1170ef7a2f1e65b95242f1d0b3ddc2cbf97c1e0b0f8fc1623c13f04e7d14e6807f37fef428e1d8d668078dc734036f2bffcbe0fe33ff057f64ffe1fd9c13fcdffc7bbbe8b93d9525559415ff1bd78dd7f8fccd5d1f70bcc103f8510dd1f577e057b13095303559f5ca2efb9ddfb19f3ef40da5dadb15cb7bcdab21784bea8f65e41eab6ed47b3d94932b15655b41ed9bfb66f672b6bfbb19ffdc15f96bdb865ff38042f0a76b5bba2c67f367beae009b061eca95afa8424e536875eef8dffbb0578feba2fe4d9c1ebd41bcd6e1f7c835affc0bf9ad3f913f9add3a0930957a9e4a3d6bc0bc90a6d6aac7ed29c1ec2d4da4f613b49ef3e176e7213f3693db7217f746bce6defed815fb605426db5298419a7dd1ae2f3dfca31468b5154a96c68b88102f0db256a5033f36949066f5cf251eb5e9e0486a69704aa6ca074bf37bf385da6d41313ed37a6ddeed97bb6616c6f290a5038324dd0a9159506cb313b65817edb2c0b59404f8dbdf37be35efd055290ef69a41ff65b501b822ce42d89b487bdc86d13c86d9d96b5406c4fe6f07e5e9fa6907e4642dbd690f7b90daf721b64dfcde00cad355e3f6e06176f30bb7985f9de⟩
private def x47 : Box := ⟨(74,⟨[23,991,8191,27647,74167],[1],295155934351160089677,69,74168⟩),unpack2331 265 0x1a8554523cc96ca279684928aa5bc4869e56f23747ff3e5b0629227cd0109034fbb94236c8f9b5f6867dd8fcde780e2eabb21694108d93212659ee17db95b32cdb876cef876865bc3e7f3f9b873e0033ca9b6edbbbccaf9dec1256ac849b4fd073e39f19f80f95827d3ce919edfc747ff06f2387703ced6aa0636ecd5bc8306d520691805528d2ffcb708ca4898f8adf1aa479035f6fe6975dcd4ffc2ffcebda53098358932069dee67eacfb5eefb9a8dda62c0135035aa4f3f19f8000f9a9ede680ed11f9f001f039f6fe17e5bf2d6e0470ef14bbfb1e2feee6bfe3fe15493418cd377229c8a7793dde454d7722a70a8f654a33d95342d4e5b70bb70b6f31284b3bf31e35bf2df8d8f1add52d34989136f1d175f4834ea59681cbcc58ff1935c29d8f6f855c8b9aa61d7d39ef4cb77b50493311e6436e5f9d66bde7bb9f5ebacd2cb9eba66687ce1774f79a124d623ccb01b734cdef4512e1e64d7ec3a15f3c27be9c1aafee151ce6bbb9f3def3bd6cfe36432df1ee31df8cd839e13f3a789e502c7fe74f7373df394686aed9deb677b9ef5b3df6cf7f3efdd66a796e5dbcae16e176e16d4249ba0ca54d743cf759aa73de9f4501ed2e56703eff717b051fb7533baf4f19e3d23dd0e018a28bcd8a2f8a5af45178a60b5529e3f6e57a9b24157f3bfe77f9deedcbed342a94f3e6f6dcc4fe36f1efcc378053be6170f534fa93550c25c15c8acc1a5e57b4bc07eda5c0ae16bea52a6f3e9aa04294df6f1ef8d8fcc7e33ded1c7cffb0792b4684e5d7683ea4b6d52d492676c67e33d9e00da6faab6cfc67e3f6d50ca156e70013bab681bbbb0b87a9f65cf5f25e569d4dfa95a92fd1dbc8551876a9df4db524ee7bc1394bcad1d2c10a77cfbd2c10a77cfbc18856baff8f21f90fe5ad354a3934aa⟩
private def x48 : Box := ⟨(74,⟨[23,73,127,991,8191,110587],[1],147578622479474481921,68,110588⟩),unpack2331 211 0x196beacc489f090aab58e4890b5955ecbb0c2e2d150bda43f259d416afe345c52f1fb7535ed9bfbb3d4c7bacfe8e158b3e05b6e11717f1d17152dcfc6cc3be7f7747c6ddc0562b3b5412c31f9847a2a9467eac969fec157c2355fb4a7ff37a17eb858ee09e3d89aee1522a0bf0b7cfcd58e8b8a576143d4aa53e3daa982391e7db57b5934167b673f95b2f8c1511b4a740bc615a2990b5425d453fac9835ff6964fb617aad3e7f6eb12d1dea8b149b1edfcc2d4fc7eba99fd74f537628b37477a8a68c2b153276ed816c31eeb4fd74f71ee8e8b9d5b5997996a68792d0ba3f20e2ea28df946ff6872bf518f653a1243b7aa12b5924256ff605b95f6ac9a6fbf8cfda63f97fe6fdb3abcf7adf37fe3d6f9a5fc85b607de4d81aabb7947fcc7e5efcc4970df04cadbee3ba9b8eeaa01b2cdf9ed5f3da261daefcc04f656d043794ea3993d95b4d9419271d16295c7dd4482738344f1c2b151277f979bf1e6a1cafd06a841ce706bd09e567b9c1af7f2f784d82d75353ea6e52af6c257db0913b7097d5c827524f95e10551265428a6dca05edbcc2fe6f7c2a9823a8e67549b9784da6ac9b7d54e4d57cdb7f36dee76df9db7b2c1ae06b5d415769ba83e73decfbde51aadb42096d63f9ed0bcfc2f3da1601f0a5548773da179f85cea933a5ea09bc39377dbc7aaed4a3695bcc2fcdbcea0e78ed859e9bcb8afa82589eed847a9e33e8820aaeb7097e90cacba1be3b4d4f95f52ab2bfd833fadfaa836b36b836b54f95372f7e7bd6bfa6087e33836bf529e67decde5306792cf6546fd75e7e172f1bf54b3f0b6ea097b412b5f37505d6b5507af5303bd4c05a1cab412b57bd0d8186555b609471fc7a9fb808e562350bea5548b70db9e361e12e76f5933f8da7fea55487849b9370ad6b505604f608e978ddf3ef4fd4aa08426d483c6c3461b0733b172d7d5ba⟩
private def x49 : Box := ⟨(74,⟨[23,73,991,8191,27647,48767],[],4722461786179481255407,73,48768⟩),unpack2331 155 0xe5c8b6560f571ff8f742ff008aecd43fc7e742ffcd2fe60452887b724dfbbe8325f35feeec5edfc7dd17ef8a7f8f6ef1ceeb1c3e7bb83fe33432d52f9efd30cb2ffecc5c1fb75e9a7d1482f870ddecc2545e9cf8e169727b64a8fee2043781ea79acb2c2fd31684bac7e71c8b1c2e7c61d7f774f7ef8df455282ae9ac2378f7bd3a2c93f602b7541aef8a7f2be02bbaa8be137fb459eddfc22dd9ff10cac1406c5f886fe69784b04e7bc13a17fb1dd54b6de3db0bde88b17e2a308d64f170d4fe03c86a21f2b047f714c75ebf8d69bf172127ef0071a0d96d3eaf8b71e0438feffe4afdc3a7bdc6f5f199db56ef1a7177d7c63f373b8ddc2bb1cf1f6efbfc4f2846ad17bf717b8fd76171ff0fe763ffce8fdee8e776f48af38de8ac319b65e2e81778cf1dd5ddb977e15f8ee61d7c0d85a47bb1841763ff9cae7778d763f13c5dbc19fe19ecdea0c6df614e9a87d162ea7c62f758cb7ff1aff2d20b5f9eba6c1b1eceea30f9b437fe3ef9eac3ca9f769bbba8fbe7bf2ec585f78b17d121957b88f254b410cabd8acd5d0afa0b1dc06ed4689dd3f5d46f4dfc5fc2d8546f30bee204ee19f542618ffeefeff65b1bb1fae7df27⟩
private def x50 : Box := ⟨(75,⟨[23,73,127,991,16381],[3,1],72058733398660131,57,16382⟩),unpack2331 289 0x1f412c5284dac424254e42a541cf2d2fcdb1d16011b431ccf628fc4767609ce20668f9f4da948f369b19d1f28dcb8dedb4c3f36b7612433c5356c0fc9362fc89e6d518e9a090c6c3c932ac934346d882499b44f2c709136c4767924339e37639fe045f8a6b8d13c0fcd55aa8aa7896cb1c788f8bc7490cfc0d10e5925e69ed3d7cdb6c4124cf63e2acd534dcb10982d55a9470ce7638dc5de875351bdadbe34980908d55caa019d009d029d8c135786ae35507384f59f4f397d10e43f9a45dd8acc5b031e5b1f1a1da531b0c68dc27e993f067aacac64f955328e7ba0ca6efd3cf6561bca0507b40db9ab7cd6df6fa6c336cda5cb65b4a029325b872668f09ed9534b40ddfcee2dc0da5dd1faded94e0d281e6c1e7a7e6dcf6e28c88bb356fc55e5231cc3ede16a973d4c13e3f3b3d3c32904e2efff8725a01cb7c07cb7b4eee763c5170e4bf5572937be9afe1f3a37952dac7b396bb8bbedde2e73e1bf66a7f36f90b7962de47ba6bf19da5b4e45fc7c5385a211a7c3571997cb65b81c6f6fcb7c476de365b0ea81426b56833f19f79b302cf0d00081ca3109c9c8cdf3687e7926de3cf1f98069c6c12a92a826d38d826aeb9e3e65fcedb363cfcfa3030f030db26af1578d18078abb42fe11a5f962a3e2a29bb214da536f5d90a1784e15273b65fdce4d7d09ed5f3b6be3e2a22bf3806c921ca0652ce6ddb9b179696a9db6b4e584d8b9833b969730e1327f36dfcb42fcda5d82076ad003e035bb4a074193567631776e0d54d21979edc0b7106ceefaada6d6dfab0663cf6fd8b23d94d355acf69bca0aaca83996c5eee64dcc76092fcac18b86dd7b65db136aa9534d560e2f6fae5b186acc326f773e2d6531fd540d48da6dda0b4bc1a27687b72ea8db5f1a30daca439f8ab2b523905a07b063a5c6fd799f7beaa8d4204c9b38cb183⟩
private def x51 : Box := ⟨(75,⟨[23,73,127,991,8191,27647],[1],36894989245481213901,66,27648⟩),unpack2331 209 0x2c85326264b6064c9cd5e75efef3defe8bb5dcf1ad9cb3de7dd3d9943ae2a1463b9aa20f8bddd1afdf3c6bf46ec6f1779bee3d482c6ecc13af46128d5163f87a04be39e6281f34e857789ff3a0e3769eeeffe85713c22f8b4702459abc667bb83fd85719e8bc67e306fc0dde452ef0f561371278d0b41e5abf6f97ff2f0e36af3db795bcdf15ec14f4d08be2e275166a15161d4c2568a3c332dbca58af7053ca38dede659dbf3e8f17378ddbe4aef22a0806740e765955ac5be9ad04ac479009dd5f528cc479f6edf3b73e25bcbc747eea1bfe1462ef29bd836f8db6ecd4f1fc5477cd53177a379df0ed6bf0a0b79e6ee686c3b5d6e4a8fde2e7d412967f06c5bb4c59b2cdccd39f78d3bc33bbcd67779a02b216d586d9693c3f8f04a42ddc3e4b3f8fcc7e6f9b5063d94ea49c7c5cf147f3c7e2cf1f8a57e713f8fcc37281fedb81ae0de6fb7817dbc0bdf3c7ce395a8d49e154a328e66d20ff73b6f69fbf3dafcf6bdf9c036154bc7ced7b3ef67b3c12d5f416a3a8a6dcdeb797bcf1e70f6dd1f73c961ec17478ab9290f4654c1db8c1e5d51bb3720efb36decfbd9daf00754a55e7decfbd57ea51bbdb3bdb4c12dad5182e96afa8ddf3ef5b6825c273530613edde345c17d8378050ae2b1e1edbfd56a35f7f555a8cea296fea550741cc2d7b9f85e61b3dfcbcdfd4aa0e3f9ed0bcfc2f3ec16154de57d214a35aede617f3bfe4b7ff7a6f2990825f26f2990825b92d85b2f92fc97fc6d093b6420975e65f32814ef3e90a184bdb627edc6749947b2a5569becf9dff1b5ff97f9b5fe6d7cad81edc2f2d7d06de65f2c5e6d8⟩
private def x52 : Box := ⟨(75,⟨[127,991,8191,26863],[3,1],576483598426731777,60,26864⟩),unpack2331 161 0xb5a87240b219665b5234da80d24f0efb6f8deb09aab6361b40e9e6a200c138d0e7bb76206d32ff0e81f21c2a96b9a6ce5cf484433d3b4c306cd36cedc3bbf67b58321bc6dbced0c47b490cc62f81260667b145b28ecf7880c7b767dbe6d969aae9ac43b1c46343e4d317e36d41a516af03f90f094a3e4d912416a23f2c8f94b7d2a9665bb1265a483eb01b2e037bed99776d284d90de4a1bd02debbde2ebfff31e70f56075b4fab8bbc1fc737c2aef8ce6c1f278d2a4fe3e73f3635c17ce7d8ade4bf19f20d22ed3543e7d7995a3fae5de1e3c832cff18a9f7473cb72eaf18af71f7831c777bfe29f9bda78ee8f3f745bee8cf2e41de40b36cad81f5c6cbe78cfc730ea684ec8684d50fdd0b3dc106e3bbb87904c27876996868fdb97717ebb8bc67f1cf80f9d9ab8c19f939f1cf80009f4e317b7f2377353ff2e7735701a71b74d6dc9a065c8236300934fadacab1795825e1697857dc4e383615d13a6a9e5a9edc32ff3ce8ded94f9363b936179580bcaad4bf241f90f90f⟩
private def x53 : Box := ⟨(75,⟨[23,127,991,8191,15767],[1],288234248425230957,59,15768⟩),unpack2331 139 0x651aa2c960ca99e7e060d3faeafac0cbbbcff27e638f3c5dcfdde1771f3bb7157a369e1362e7629bcafa819759db11b817f31cd40f745fa7c735b01bb803c711c87fc8e3ffa7dbf2efc47fbe19fff4702538d9304c6834ed813b5a013ed904e300009d8b524538e24d14dd3498099f4ddc56b8f6ddc8a038f1017734071c0cfb768abcbc19f21bcd3a7dd0535f4fb6847f037e536c84b6bb1b7f3b19f8f453ec1292f1ad917535e3477bf71fde763f19f1f17d3cdb16ef3fb1b48906d6f36d568473d8ba3eeded46a996709b56717e3889f6cfac8c7fadc1a6a684a8925a42e473b79b61b951273ed00c7b78f9e5690f9da800495b1b296c973ebcfd670f3ca16c40c4542a63a825bb9936aeacda594ec5cd80b9b42bf9b41b506d24cdb8cfc66dc04c9a2f7053419365d8265ed81ed92db96d830e5f4154ed6cf16cf1ced⟩
private def x54 : Box := ⟨(76,⟨[23,73,127,991,8191],[3,1],36031566160089441,56,8192⟩),unpack2331 265 0x1f555a08a4f9029d059dfd55108d33ea4c8469009daa0c8829f0c8fec98c3154aa0cad69c7069ebda471dbfc7b7ffece0f6c842506c5f694e37a189ccaa9b56126eeec13ba1c6b3166dcecec61fe7979dd3f881db95de2338d7de343ca7fe39ede6f6cfbba3e09b94bd92ed127e3b9f16f36cedcb9f1cf80fcc7cf569b94e4f0e17b40dbcb7da165b04eac618a3454769f1c31672d8275da5bf2d8498d52b04eef691f98fe06de53b703f68ee569d4ac103da07f81f21268dc83061360f3062f81faad0496d9550125b281d49b085b72817f9b42ab4d2976cdb6e5a033b8624c22632dbc25126113210fc553208b84f6509523bc1a3fe81bab4d51354a12e65096dc825c227ab86f29aa902b8273095b2847684a5039db4d4a46944ea6b23982746a35bbf62dbbf600e3222e8f52873ba37673b7378a6b8a2e3a48a670f9c3ee8f62b09dcd228ef94b59eefec38efec7b747b7fe3d9ff9d8fdb9b6f3814d7dfe1a45379d1fae5d1f7ffc374031dd7f684bb876bb77ec01c5d0213de245f8659b57becd6341a5ee855d48ac29eeea16eb8fff0e7c3977f45d40e3b742787453dc50ee048b34146b9efd759beeb8a7ef89b8561c41fa375ff1f08276970cb79f6ea2e065364fa9a16b2bf768b14dfe5f158bb7a80a2af45ce582ae787abbecf4d75cd22a5ebacd22c7da065ed02b4fa7f46f3a7e2eb15ffecf62ff766bedd8bdfb83f4779d1b6812f9ec56e3758affee7b17f7735fbb1ffcf2b3cb1447acfcb2ac6a1ca0fa92d27caa4dd5e0cee1687f0a8e8aeb3f602ff524dcbd41369da9305f67260bc272b5f9cac0f7e701a15a94a233b03d2feaa09bdbcbde525ff10c94bf81fedf21f3ea093b627d0a54dcbe4bf85f2c5db039bca696ba824edb92f9947da9f52eb960779b616c5ed5503699bbc6e2fcc7e55d6e0e7f6d51de13215534659556db25f687db0b069b5da58feaa681fe81a07930497fa93075fd046bbfa08c5da954c5fd40d10e56df2ddb98⟩
private def x55 : Box := ⟨(76,⟨[23,73,991,6857],[1],8796560179083,44,6858⟩),unpack2331 176 0x3e81a212278623906c3304c78934135403214c30d59b9e9100d38f089d9fd4c10b4beaa8cdde3dfb145c53ca0d23ed030969a12f3db81b1793f04ac86890b508d3387f36309a81cdc6502d5424e38b6f1c5b6d3917f1e2cfc87f21e1cd4a499b663c6f5cd239f8ffedeb9d68fb77bfb1fdd8deff90adf8c21954621c242fac633485a70e5a5f89f2ad5566734f3b64e01ed31fed09af6e6b81bae2dcd6efff3d71473f25594d26f29985328c1f57ce211a1cfb403240c1e7b73db96cbceb46eb7efa7ae038dc04d3bdb3575dbdd4d5ccd80d55175e7837251d2433e69f3a73b56f8d6e9ff2c6ea234b5c03aff790d034effd3ed81c2d241c684b6b7e87408ca503ead2470eb9f2df58d552ab21692aad1b8f15fb1efd8f89e3e07b2143532605a5c06cb9f800db13cb1f3407876de34e4f47ed893eca438b09990a5a5c2d7448809c4e7d720b0710a4b36b72db43c55e2a06cfd609faa8d4414da18be358c6ea2ade6b6ecb6c5d145bf3829152c3380d12344e80f74780ee3db71157623c58039ac0fc0dee8d5beea6bfe7bfe3f9d6371a2fe3118363ed29e8ae34bbdd63ff3dff9b71e1add40d2264d31f269d60d10a3db03⟩
private def x56 : Box := ⟨(76,⟨[23,73,127,7927],[3,1],35186933278647,46,7928⟩),unpack2331 147 0x1fa8086c9e504f2d216954f33dc0f21f3dfd85c8072df5bc8b756f1822fc9f832ab30fcb2a934a3e33b0cc6c3fcb19dad463baded54d683f5259b5b9ed0c0c873b1892423510b36c354d8c8ed0b23caa443603236088d94c5e41a39f686d13d5760fcca206d1785914136d5788f426aa2302702d2d5caab4c5f9b1cc3ed28a09699911b0fcec790fb4aa6987c24d0b4ac11bbc5b3f8db386363f96f21f255345f0191f9060f80b7ea50d5b4daed21c1a65da065f3ce031dd7f72d1fc01cf4feaa29044258290dcc76cf5cad3aed5411226d49bb641a5c8377b7ea411e6d6e13f4c7ecaa088d9044b601f0c453fb285a241b5504f8ab923902717cf17987e710216354ad91e2c7e5ab8d788cd1f3de2383904f28ffdadad4b1f2411b75481d9b716c3fc947cb3af8a80277c8bfd8f807e43e198266c6acf65f63c1554d923bf23f281f31285f511813564fdca2a⟩
private def x57 : Box := ⟨(76,⟨[31,73,127,1103,8191],[3],18017627366763747,55,8192⟩),unpack2331 181 0x641944f3934148d218d52348736134e785f9f83d94c6f2b02e8498169be1278ecaba3d20f5fb707c62ffff1a77df2ce8f1477a99a826bd4df0cdfeeec4be7e874faf73fe3def4d9543f4e6692a9577dc07c319db71df8933403f21fe5ffcaffb1cfc16f4a1eb8dd37d433571e19efb6788665e37bc3861729c2fcd835a7becff3eb9f8cfc7e3cd0cf2b2d2c38bfd10b8fe0c7f1207e1cfe26fd64436cbaddbbe76e68023e78b42776df0a31fdde86edeb231f732d973c26194d26714b47cf9fa0276ed9e5cf2fdbaf6ea0d94ba0d9d76fa93ca8597833e63c2d7405516e61b3d9e7b76d2379ef0ebf0d69f2ebc6f0ebfbb0a3b76b3427f57faec671f725e7724436f7e609f6167f4bcca1ac8951797edd679eab79e979eef4b3985cc172c5bd40d0e768f1ba63fab48c760dabd1fab65714fe5f3a61cdde34be65422dbce2adbfb0db683736da68fc6dd306da8a8dd72f34f7d87eea51a6a0b657f9365647f5d0e1ee8d3e0267fa21100da7bfedd3fb701dbb8fef62eff0f1dbbfbf377c79c7cd21940a60ecaba154abd7f0ccf50ebd7d97c57bfb10935f6ee778d7d779db9d58bdf6e8ce850719c05438de117d957c0f840c3ba1ced03e345fc3db5607f2df9687685⟩
private def x58 : Box := ⟨(74,⟨[1471,3967,6143,18541],[3],4611958916383043649,63,18542⟩),unpack2331 264 0x3808639961b565b6bb4353721aefb8bf43bdbe62372c73b1e557313ede898098c1d2d71781d4c6d882496e544b33d7ae0f7a2760d1add0738dbb3ca0e6931eddd359fbb35ff3dbf554b059f9b584f3da0c479f9dbb4c3f37bda6bfc5124cd6e5914e6aefefc399add1b8497edda5aad379386554876c25ff62f6d3f60fc823b835dab06eb9040f9065f8cc787af26d6f34fe4bc7db9c7eb7e58af54b5fe2eff90f5db3aa70a48566524da694291b906460f36681b5651ce5e3234fe5f3a3b97479f9db2e7d5cfbc1fc6784b17f97e3652e5b2f1b2e60dd6706bf26aa79613dbb60afe5958007092d18496af3b43b86d3483d637abbd87b328e7dd13e7e11e7c62efff987378dd3f1dd9eab4d9b7290dbb413eb47081e1292b7d482413e75c67bae33872c5f2c5c325c833eb6fc746f02bbf0a8de5067d283cb4bc0b17f053b1efb63bef88417a38370a6df0f3e3f1a3e78d412c6495a6ab3ed364194b2ef8d727396ec8e3f839a01f2547fbffb61f977e39f21eaf34794fdb340329faf3c78df204a6af2f6bbe5d06e6bd82ae1f3dbe7b8079e03692f2d47451fe5ff38da7a39b43836428fce35495ad7996d9b9d8ac67ee8bc606ddb1bbb8df5816f56aa65d5b91639b04f4d920f2fd745e36c0f5b4cbb70bf554b19d9063161d75914954a722892f067e47c856c2dcd7c8ff13ba7b5ae3ad62b0ecfe361bc06ad1dc05bc8fe35b8ca6a608fea583adb81f1a247603942735e35647c56ac277e898ec1ead9208e4d801daa948de02b5aa169cb7aea46b9e730a7de7abb877eff8ac5dfe616eb6cc21cb39df67b3ee922ced95481d76378db55a82524e3dbb83bfd94847e3538fe69fc2351ed2acb971a1b5ecf383dddbc8a368a7e701b495d9e84696341cebd3d09e185939173fd3960de8388f⟩
private def x59 : Box := ⟨(72,⟨[73,127,1471,3967,6911,131071,1048447],[1],39614102368358075396722636059,96,1048448⟩),unpack2331 249 0x26f2825be9c973504bb530969aa409da1b618d0edebdbd6d94204fff01f68b272c1f424dcabb7850694d56b1b077397f3196a9699c953ef3a3fe61f740a0c2502f09e3fe1d37b8d0233b76910f690fc08436a423ceded9c83cdb3794d8149fe61be6d6b156504990d26f2aafead47344f3e36f2b804ad360e000000f873e2dc3384dd05d9a9fe6cef81f2d064ff02f0f0b0de53797735ff1ffb78f9d3da7a3e363db37fbbacc7f36d156194576e75fcc6d81c516e85dd61c8d15dff3d6e083710aa939aa7e521fc7e8d5b4d560ce55497e6bb0d7ce3f10bcd1fc87da5660cf81d13cbf35ec6bf174df88413f84296bf4ccc29fc77e3f8fb7f4d6e733f5b27ff19bf7528a7d9cdf21bb828377ba2c333db1f9f35bbdfe3f9f2b038f9cb0f3ebe13081d525733ccdb47bafe04bbfe3b04e12d724cc9f8efeba340afcec69457474db21e73dba9fcdf3ef78477fe8cf5709bfc257ed5403bf9bdf8ce469f692bd0bdaaa504beaae0d31feee33fda05fed363ff1efcdf7e6aff3a3a373763d743f957bbf402fe5f7f8ff56af0be90819f7f9787f2ffb5f7e56aff9bc3b40e3eea7ea6be6126b91a61c6e5cc0b3c0b0f1afb767b9b7c957db9bff2f066d187b63d9b06d8f9f3602e6c12dff8f07e6d9b36dd8197976e1f377c736d097e713e566d2e6a14d1be9aeeced50b85095d0a7937f729559931c5fbdf35763bf7c707e4bf9b70c85b0c766de8396750f1d28559a318b84d9c29bca932cfa6bbb30ced5e372076361a33b633daff169dde04fd5c057c330ec865648176a34b6c3857758fdda23d3fea80590cae34a9bb0b80646ec0c8e89defe76443459e33fe14b5af3fd4692b69b520d1fea34abb7850256b706d5245⟩
private def x60 : Box := ⟨(73,⟨[73,127,1471,3967,6911,262111],[1],75558264256695263241477,77,262112⟩),unpack2331 85 0x369b316d4d2ab299092856fa9b91e6a9dab57ff6158fe19f836ff4aa53a05be300bd8cfef01f9b7c8f75fe3ba5d8ddcf9f68324ff14875ee7dae076afc7df45bd25a3f6088fb9659bb729efcffcdf6fbfff59d7f9663ffcbff3ce960763fd3726885f4e689abc25f5ad79bf6cc61e3efe623dd0a1e688f77ff873c5a76f034708821bf1a5b7e15f9850a91be017e302cfc6f23ed48f77ff8ffccbda7d5a7604db20eb79cb1dbd871b7fe39f4aab4e1213a1277ae8f3b0648b60ce212cd57871b8db25bdd9edfb6812e11bbc36a65c23bf8f7fc5d0fdde3f863f3a966c6f3afa6d2a5beb281f9da4baed256e6df3c79de⟩
private def x61 : Box := ⟨(74,⟨[73,127,1471,3967,6911,8191],[1],2361204766402748840037,72,8192⟩),unpack2331 258 0x37955658d128568872be9921326624cfc01e2e03c54278263f5c35f9ebf13fc6ee0f8ba7d4d925f0379dbe6d85a75c777ffdc7bdd80a17c24ff0b1d17e2ebd4771f9cda684651ccdb6cb608856bb4b5d641a5ca7875f859ed8f9c619d91f96f6cebb40eab4224cb69b71b9cf8ceed85c85b47e9a13ae41a1f96fcb6ec7d6f2690f6428932be9c9136a5e327fe750ac1af2d73b9efffed1ffff19e4422effb7375d8d775079bef3af1477e3dcf6cde54842125853d8531ac3aff7175de72df2ac5d7d25cc1643db7bdfbb816ebe22893ff3a02f8b3d927f77e15dd93eff1f92af7ba2c331e7ff8a47e33b3df3e7c2b583dd701ff8af9735ddf8664387b6ef3d1cf6d2e1c53a519cab02ee8571f66013b3d743dfe75c2ef1d8691fc420f9bcdf21ce0ee3021524cab4e149dcb3047be7632106a9f4d84f8bc42a6cb45fec6f209c9a11d83617f419699f6dc02db9c43955abe7ae0bc67b75e29f2ac8512657d5c9ca062d10a15499d5532fa81d5c7fef07e758ee8eeef0bb3fc830eef4fbf21fc2efdd1099f8fd854386e07932c8bbffcc3abb8cff3bc72eff40fcfd7d7780b256087b639b0cebc1a5f4eab027b4c2e69285d6909656b563790cb9bcfde0c95bab5fa60c7604b7812560de3a40dc2d53b06fcf7a53602f71e0fed84b5cf8ff1e74cfe5f07f1e9e0de47ff0aac85367f9970ee659ed944260fa642ce42cc479dd8b7f5d93ffd8b9cb4bf1a3f1b7cc3e6db372416aec73f39432d275a72e7e2dcb6dcb61c9612dd656aa70acf0e375f36fcb7e01438d6f69d701bdb1d86bbac38fedfcdbe33bcf197e3f8fb700bf3a965e379d087e3b1aef6eb12fcf8fe2bdb81bf75e3ce3f1bafe291f9ef417d0da61dfe7d1c847dcfa29463ee7f1d813fc4ffe5c9fcaed9cabaf1efba63ebaad2f6e8e9773f07e6d6bf13f3b791f753f9e7057a3695036033ad38520c2ca751cde74a2cf6920ab5ed2a096279ed⟩
private def x62 : Box := ⟨(71,⟨[127,1471,8191,126127,126943,131071],[1],2475888793406030945780659347,92,131072⟩),unpack2331 234 0x1f4d9b3ed4ab6b91e6f5f309dc97c5f6f70f839f8769e13e239f85f2defbbf6f3f0e51fcc7177e05fcdfc5d9378c1ef1bb04b2f8cff1bc67cb27a21f8b8aef5ebee0f254706717f7185fe36f66b77969abbee1fc15df9fc33fc07f8fce508842d95391e79371c8d2d682214b9654d0db9cbcd8b9f86e04ae479f8ddfe503ecfe299e0cf7ecefc843ef47c3794206aafa1aa30200672ff2af3d3f37f8f7f817ffcfeee09974281bc2ae357c4995260b4e859f2aa72ffa177c239be58fba9f81f67ee0ff6c7ce8f3defdbcfe6ffe0afe36f1f79d4d9fd50ab43951a49fbdc3a2b3dee2e7904fcb3df0a305ae3f08cefc77ee441dcf79f9e773b6a92d0de77fc6df875e05d37e3ec1709627ce4db5fd77ee27caadebab1afb6a6daaff9285a55671fc696d9297cef79e25763791c9a6fed09f8fa6463bc14df3e7f05c07f45c15f760d43f2f4edabcff54f705fa6b6117fe6cedb909ad17ff71ec2f1f86a3dd0bf31fc78f7ba17e63f8f79085dbdfd8ee7677b679eec0dfd55d7a38fef7d8991a1d5f177ecf9b6a82bd45d369408325b613157467b607972dd91877862dfa4f3facfdb6e75fcbf3cae76afc7f79a01f253be21239f7813bbd13ee729b99714e8f4762a3d31c5e9e6ba7e5e8d864af1b86f243951bead03b026a8d0cabc336afb0497694bb609ea126cbeedcab096a0bec65cd37ee84ee8de9918efdde8173e7782de4b5660c1ddb3d16ce1e36ecf2a1d2ed8390761b60e71b4680316c68337db2ffe3d96ddc5b9b80dc7cd1fcdc1f3bf151ba41762a3cd032db7c0ed5fcf1926b550726e6ffc79dcfaa4adbf25b6fcf2a2eb09f3daac5d7f73a9b03b6304bf69bea07a⟩
private def x63 : Box := ⟨(72,⟨[127,1471,3967,8191,126127,131071],[1],77372134292097435556997043,87,131072⟩),unpack2331 219 0x7e82ac8b78df264d81b7d730b864547b8d73d93ff8f4d7ba1be2e8a29bf97a3750fef7f1e6fff5c153de2c78535f091009affff2e4d81b5bcdbcb162aee460b4b89ff2d7c53b1e9f1e9d8bd30b1ee85622aa6f82aebf77223daeef6432b006b8bb9ac1708a0a3bac66987f622ef16d14b7d94728e3ba70cfb40dfdb3ddcecfb7705d8c5f0f9af0bf3019afa7b4bce8a8f182d495bab24d56c8ca5ad777db1d3e5462f9ff0146f3afa33fc9df0c431f3b7dd9e573ef8c5fa66bc200f31cfa66aed6bc76f3d7577f15d9e9c8b38e854543acc6a865d6a569f50f3b7cdbf594b4d7344db0cdf163e918bf4cd3b4467f3cff7ef6432b0019b30e1073fcab3f4f6febf1fd033fe07d1f0518bfdfcd78700cd7e2fe42dd158e0a1bcae121035a743c9edc15acb0e6fc32ab40aee27ed552c723cfcd93f3bd36f787e75c1a3b2aa30023439b43a8b9c25a52cfe300aee9b47f719fcdffc15bd1bb97bb9ebcf8daea90457941a6fb834faaffb4ebf97e1685fe3d42d5208fbdaaa58fadc2438a3ff8c5ff855da5afee7e2de23f3e39f18af1814836976048676707e35f6e5d24d8426aef0b8f3f8e7829eba54fb7b8904f5089dc385455d47834588f6e28fc95f9aee3d51474c453af4f88f6679fc9fef1ff81556a18849fbd9e773b412c6abe378c9830bf38f2d2bfb402f681bfb4b6a6b508b729d093742a22aa6ba151102cb3490aa9b57dc26fa94ab5fda13afab0495f6d842da132bd0a4adab7ed98f1b8c2377fead48de5404d526c492d412d43bc515d4a6c515d5ea8b506fd457db3afaaad035fb617e71f37aada9365f642dbf216944d0b549a6bb215a9282bb4b037da581bd⟩
private def x64 : Box := ⟨(74,⟨[127,1471,3967,7883,8191],[1],36894482636481585057,66,8192⟩),unpack2331 207 0x13c948f38ddb3c0adf2de365e797d51923e0cb8a6a2e0adb453e5021fb75e33eec457b1b2d0db665e3602ef3f1fb1b7f0effdd8ffe3ff075e9459cd075a24f1bdde7b6f9edb6e523362fc775fddcf7fc76fe7695f1f7f3d3f3b604fa78df59f73a3e70cb525d67b3fceb3dfee3d8428ddffe3fffc61c87909428c7db845dd68ea2cf69875c28dc0fcc837be2f1d26bdd53f8f47810da91e69cad9879b3a7e1476d53ae14fa8299670c5234804ef9b666c7ba3b8fc29fc7c67fc420f3ebf1f847eb5bcdc3b5afd8767fec3bffe771fee8fef8ff83bccedc2b66d4ddc70be5b3b79237719fe4aee804ba196eedbea1bca5524c2a9eef98e3c0f3b7cf6f96ced85d1fe9f781f284876a154f77771fe3f0b9f1cdb177187fcc4f6a7ba3e37f9abf8bd37695757c0fe06fc0fe07da7aed3d5b96d528497e701f9881c2b24ca661cddccf773eccc1396df4d3841879db9edf36f9e3964bfd034930fd34b263b4f8eee72e35c01306f2cf2e7b5e1a9a5b56e70033bc952360c7db5bcd38ee827c7b76a5f568fe06e55647212b6d9b719b77b655421cfc660dde1ceaf347e747b431c7abbec8dbbc209ebec3ba7c7a771a5d151e9c62f4f9f9ba6b1b751679b07975979b436f2687d678f8bac33c5d7f4ad56fa55953857204cbb2bcb7bf2dc1e85ab72f2c19dfcfafedcfd4396a997476cb9c3⟩
private def x65 : Box := ⟨(68,⟨[73,127,1471,63463,1048447,1048573,4194271],[3,1],83076775906249161725879654793860211,117,4194272⟩),unpack2331 292 0xc7b2bf52b51cd530963527f857ca3f94f5e59afb736f3280360ceb2aad124edda7d1e16cdad78cf67e5367283ff3c2355f709f679b9e325602e04aa6d1c08723d95521346604eab4132733ccdbde8fec819a00887f14fe55fdabffc4ffe0c0ff0183f9bff827b07309e581bf76f407f1cfe3fc0de51eca8dfa0742481bcadacb99e79b6c1f85fcd8032b77234f36b276f1c10cdaffe42eb72833237950a39fe55fe3de7612fe3dfe05ff9b1ff1a07e39e13db0994201b52b6a7604dbeb97424f2d7f4932a1093fb8d04023fce7ff3781958b3edbb4e10c7b9c43f71a0dfcd137b06ae3fca3fc95cdb5c3c6f9f3f7827ef760e241dbaf3f85fe4502fc62ce5aafd5ac87ae72fe47f22a5bf8c45796834fe0d770697954dee1cfacbc27efe057fc6be12cdabefe2b87cafedf04e2ef3c3f2d7177cdfcdfe196b8f766fc2f865f3b77f9b4d7d0da96affc7a7ef78dd50fe3df4d684e1bc26d7dfa37952088729d81201caa09afc2b59363b1a5a7ebe795b7db68a78edc7fc7ae9b8dbbc76f0dff140b79bf95eae97e17b067e78f87f19677c72da9bcc27dd0cd796027f9e3dd7a06fde450e33e5de69ddc19653fa60ec0f65490b19e53a927c6f2fc546786793d83cfc46f91bbc5bcadf098665c28324f9b6fe0d827db56077e4d0926193dff3b31fdd1a8f2f297c31fbdb85098ffe72920cfdefd0d36199ede48333dddc5f8caf8537952d6ad7e5b4832cff8f7fc7a01fc7bc42b5aa5f2d7fe3a77c775923cf8f8e98675f6ee9b6ecfdfcadb4b1a6f2a5369d833778cab653577b73bdb214abc2c1924d6572bd62289bcb4d42b9398625c2dddb84ef6f97a1cad37d60de6f7c0efe5c453c82616a859c7e17b14fdc7611bb9c7ede7ae377c5f3bdf95afdb6a0b3ec5dde3396f2ae849f2a5fd47514e5985f0b72fda7abe77bf8f7c08d7763fcdafa85284be805a6d52cf1aae4138fed2c9cb65ea5609a78637af0c6efc25697b66b9da55905adf32836fe77b3ca6cee465b202dbca57fa9c2c81b8e12ed34afdbcab6cca0aed90979f1e7e7bf6aa11f64c1cef08df7f3dfb5f5068af8196d7e90e50347de7c4a706de1362e60c5⟩
private def x66 : Box := ⟨(69,⟨[73,127,1471,63463,131071,1048447,1048573],[3,1],2596149866045370906308336355349011,112,1048574⟩),unpack2331 255 0x6d038569cd53c2069c9c9926f2993e54f65047254f6b518cf3f386f8dcf684f2f9c67bf3b0e7c4fb5d8fd5dc6ecfc77ee5bd1bcae54d6bf310f1abffdc38cf1b8147f78728092b7bbab98c7218d009b6de2b1310f81fc96d30ddd132dd1c6aa036360d36caa1c649366efe3d0cb791be753edfe3c1e6df36c1a4a93cf1e780da4a1096f2e365beed00bda75ed71bd79b6d50653f69e36e5e0ca2dcaa9990b3b7360f2df27f16ad291b9427abe5a1dd13e168e000ed03c3eb29c7fcc05ae5695fe5a1e27afa986d6bf0af6caf7af57467de3f4fb5384ddbaa05df0aa81bfb5384dbfc26c0f9f09b02fd9bca64f958113fd36516e53a9a78166c83ee37219676196af9605af8ddbdfe3cc7c6f02976fc28f3deab320861b07b6a93bf2f985f69bc8b79004cdf8b61e2f7c67e5b737f967edf38fcdf9e5736df296d5ddfdad7e43fc7be594721f820221fda443747c1f18d0668072c91f123f5910f21b7e3ff5f21d427d5be60024d2d7aad091bccbed84ad968619e9800e43cdbe78cecedb893f1083f8f76cb5f3bfb71f651b54a84db1c0b365b606de37c9fc2885b9276dc957cb8d6aff92fc6c7e627697f40d3846f29d4b3ed0a9d4176762f8495f7cde64f95e1559f6668034e1d5dfe359860d324f06e4a1e67eff96aad576b2fb5946fa42de1692ebc6917d52d32bf3de769fe52acafa8db93504f0a4ea29ed37dc5cf79f9935edd536b7b4dcd579bcafa68872a17804ef80ce6f98f090e5349027934476e10bf98f2688edc217f31cb528613a2c74ddb0bf8cf4da50578eef9e4139ed787c67b96a50c27458e9bb617f19e9b4a0af1ddf3c8273daf0f8cf79635fdb0bf68f373ead06f9d81e⟩
private def x67 : Box := ⟨(70,⟨[73,1471,8191,63463,131071,524287,877823],[1],2596151860633350446385506468030499,112,877824⟩),unpack2331 191 0x154da5fde4b6c2373f99fddd8dec17f309326a83fdb1bcab5284ea5905dee06f82fb00bfdc4dc1bbfda59f2858de54a5d873996d7cfb3d9ecf726845601216ffb1bf1b4c13be40d54efb926839966587ea0761b594df7f1eff057f97fc97e71f37bbb8dfdddd36ee3cd0b096affeb6e077e77adf37be77bc25a97ce179f7b3ef42d9aa13f64e7ca8777bff06827747ff9f81da61f74414c983576cffde483af3877f3dee7bc19549835f3cad0cb2fe3b99a8e8ae0ff77585967b5e8c7dc0bdd629e7b9a345ba9dd714f3f88ffbe79595b5ae589f20abe9ad4fb20d9df78ba9f6940efe049b79780d7260d5495c819b7560cf7d82a92bf2d7082a659cd8b54e17d49099f5b9737b4d972bf56d309e68f875ebd4cf692c21f3db9d1fccafe3de77b6f0f995f37a70825559d8b3360cbfb8d57f5fd0e7599e571fae1bf1f74f977e39f25c21da59703be61942d956fad2af7b67df6f8f72c60dc26d95584b48261973d11bf1ab1a17c0a9a53d94ea29e06ce479f3267234847bb9807e63f8f66807ff110edcfecff9f9fdff8cf73f13fe2b3795b5d0a5aff90b0f0b69eca9d60115e39bcdb7f9b09f81b09dbe3d6e42a84d7cfd826cd35db9f2b3602e7970e327c68b752f7e75c2cad30d7e7d58c399ff7954a8fe059b810571f026fd54858b1ad65c4fba28b3e42ab2ce5a50d5c6f32de2136aabc252c5⟩
private def x68 : Box := ⟨(70,⟨[73,127,1471,8191,63463,131071,524287,786431],[3],2658459153347360645212418074114633029,122,786432⟩),unpack2331 186 0xa17d5aca608d3dd7847ff954f7ef1b845b83c77587f9f9fcbfe7bff1ee116ec7f9505a0d1285db1d4736a72f09f4f02ed0287291a6557ab177fe46a89d7c7208deefc58ff9abab9b4905d0d3ed3b9af7483fcbfda55cdbd53ddd74f9f93faae845f376cd5f751a7ddd446f906ba927ed2fdfcdf4fdf7f35ff3bd5f0dc1bca2be7809867def3575cf9a44ecd90cac58fa0bf96a7fcebf9a773f3df88a77ff8ffed38c23413694f2f8773f1ae0f8dbf208d660ced81bf6cefbbfae6550977e5bbfb650b55bad84ae9ef9b9cbce5879f375cf02878d5fdd71bf9f6a47bfa76fbbbfa0a37fb3db07f95767ef87599f3d9bc3bfa59ce545cae02dca68724fdf06d29d1e29ff04bdeb77d288ffddfe0b7a29eec7c101fe3de16d7f9eb42ffcabed73bbdf6307f94a3f79c11ff629f8fca3dbaf8fb83ffe3df6e791f28410649fe2bf6ef35fec17e584bfc2e656bb09fcf5a5b179ecaff15a21fc7bf3a5fcbdfcb3df096b07f1bcfe57fb489dee1dfca3c7715f6a4d90a19f069721ecacab841683449ecaab2d69d473905b15eeaf4f41064dc7dcb96aec1cebf75e37f1b85ab59efedc676e78efcd73f6e3ffcd7cf8fcf3fbf1f2bbd7abac0df75c53cf7379d84e85935ac8324bba2e023cf6d0bf9f7f973bfbf79b5dc6ee61fe528dd82b51c29fe2bfe06ffc137e39ae82e06f1f74b6d5b2cc7f96115f6e550fe3dcb2da5f9bdf9b3ded5aa95ef6ec7e2bf9613fd605abee3def13785fab5943794fd⟩
private def x69 : Box := ⟨(71,⟨[73,127,1471,8191,63463,131071,524287],[3,1],10141229758290405560865802876977,104,524288⟩),unpack2331 267 0x10e5370bf411c9728413933a8e6c8584be9676be58df41f193f8b1cf54f0a0c9fcd8bce5cf7e7b8f73e40d9b41a7c9b03db8b1cfc58de3cf8941b3ada92b6fa1b5268e859ef422ba6e508ce4698febae6fe3cfba7be5960deff1bb3f74f53de74f3e3db95ff29bef9f7fef706c0efc686132f2af5035a97534e2e7bee7f9bfe3e82f8fa0bf02fde4d03e07e6acfef9fd5c7f72ff3abf9bdf9eeee0a2f8b79eee35fa670f8de1df1dd9a56b96afed29ff3dcfee3d9fceff69bf0b65f76cab6f9bfdb2ff9dfdb37f847b2a419dc13f37be8280aba6f1bb3e49a09fe037cfcbdf378de535408524e669c1b97d0aa0969b091fceb0ffce3dacbbcec46f747ecdee3da7cf777fa3376e2cf36dfcf7fea4daa71fa9a415b79dfed37f9efed3bfb40d25bfcdef3bdf61587678719f684d504d1426905a95f9daae2de8fe9806740a75ad4e493256acc859ed253729286370c775ff6cdaed95b3f7718be167e2e35fdf6cbc58c68335e7fb163fe3ec5dc78f0b8fd8cdcf11bd92d3ed01b54b6e419c12d906c01692a83a609f6e3171b3ca6c940b8c5e706aa4ba01b3ebebb93ddf0563996b64819b591c5e2167e26bff0e2f10b3f19afff3ebc5e1771f62f1a37f2b4eeb487ac62f3dbc2b65cead2e6884d8a06f2b84856a27ca7334804ee0d25b7d4a11990931faea35fe3ba7bdf8fdcff5bb8fc3534c99308de5f369df11bccab738ee3d9e2b71ecfa82d3a6b5920749aac0d128c85a838f6da3d9413ec81b5fa3d94e4a96867bb0ff43bebb68653c00023fef7f8d10ffd063be3ff3d5fe6f9d8af832a9a1b567dbcbf0e0dd6f87f62fd8bfcaff60bdbe5ff181daeb877f6756d0709a71fe4be6d5ed0c2f3dfd3483369b7b661785aaa526f29c8d3c826d7f646f293e504d4ec39b5ac0ead2e057b785ed00bf97bf3084154a21cae13a12616922ea80d6bad4c192af930617069c6481ad16c1c95f60e63fab529dfebb5288579eca642faaa21ca59da701c242da86f283bda41cd6b205aa70b064fe7b9ea9769be7b3dcb526d09329beb544259e78e7c64de6fcfbf3b5e⟩
private def x70 : Box := ⟨(71,⟨[73,127,1471,8191,131071,380777],[3],38685693619605564216767403,86,380778⟩),unpack2331 128 0x33537bbbd0efe9da5ca9c7a9f5c0bf8ddaefe83d3a09e3f4f580eeb0ddf81e7b9fdaa8221321660b763216520c669f96f3d742fdbfe3564190932fa37952ad9f182fae47fd3c256a56f34fe317fc6d95bd83db2e9e0ec7fa7c5cf67fcd196356db03d509eb1a50623c85a9cbbbc95ab45aa42ca359012d6948d28f81ede071e07b40f1dce3a3dbcb55d7e22bd8433eaf8039fa3685af1fcb6fbe302000078d56c1fc7830cb56bb046184faebee9fcbea0872a2ce556aced29a36b80c9f746fb17f4fe187c5c9edd21553e8f65032927290edbb34e4adc28436859ed884a5af20fcc07e627f1c824ba2c3bf1ed04ebc6e5dfba8856e797d9dff39779ca8ffbffadb30f9951ff7f978d8fc3a03f23dd3d31e35a0d1c6872c5dfa7ea9676852dd7362ca13524b605b0b49750b40f69b6d3bbe315f96bee0a17716e554c6f2941⟩
private def x71 : Box := ⟨(72,⟨[73,127,1471,8191,63463,131071],[3,1],19342897608161952443729871,85,131072⟩),unpack2331 246 0x973e818973286f29b840c48969f52b40ca9985519c8451da23dde00e78c30c968806c103d5269dd92b649b99796cbf9685b03c0b47e6df91ec13af3139a221bc8f3d3b48072846ad0b40ed2ab216e6d9431a925beb2b603d9f3b1ced9c8bb0639b995b35b60d54961c85b6f9c79e2d2c02e7a6128d52479a72d0a616b594e90a7d48199092d284a4b42790634bcadcedf19f6c917ccbcb5de65a9a4130e501aef32da509d7681a24da7acbb4748397641c2dad4d021d59342ed21d56a41ba94aa0ce84b0769200ed021da482b7cb612a68fe5bcb18bb607ed30d2885f410e6c18f9c004edb0c7234aacada3794872b1a14d3da7cfe76becf7767cfaf6b3eb67d60ab385af2db9823cfc667f7a36d550c1a2784fa92dca8424fab810469fe5efdb04e7dafc5f8c535fcc7ff963a21e1d524853f6da9241900fcbdf74540796dc27fbfecac3f9579f7b3fab1be4b1d1f786f960a7fb7e4feae7ef439935aaa0c9201f2d4b41cfd7cf809e7ef403e713ab32b44b3ef5bf02c3c2c6860cb2dcf74cfde1e305f3abdb02ffeb29a84be7b512d0b385509fcef43bac661e75ed28657871ba5f9bdc5de695bcc11a7bae33cadf52ea390f19f9caf2c5db54abfcdf56d96ab86dcafe7bedf2fcad6a8504fb72fa1cac90a32cf92f3dae7c736957cf6eca879f56afbf0ac7ce1e124ca96aa7514ca760fb33b16de3b9b1607a9b7c6e1785a6e2155e073940676076498d843cf70b79c8b11bb6171bcbce7b87fe894ca702f36bc237285b3bad302c6e1a11b8ed992cb630e74e7c73edc69056e0347c062fdb974b541762eb9ec8592f1f9f561969796cb0376ce1e462ff8831c5fea66bba9fc51bf37dbfce7bdce545eba839cdbcfc5d7cf9f5536fa8325e81b21c6a1076c6c3c6e5⟩
private def x72 : Box := ⟨(72,⟨[127,1471,8191,63463,149503],[3,1],302233059412956083322711,79,149504⟩),unpack2331 227 0x71aa4a9c323147f6fc01fdbe346fc8fd954131f3fe375d821271f6fc54ef16c329512cf9100032c12e768f6c8f900fc68fe5b3edf28a25909932a0e43368d96eb73eb6e4b96ed09f6cfb7326aa2c16cad0ebdb00e58394f687f1dfe3e33a7b167f0c12fa8aa09f03c27265234ef719eafac25ab5d52549fe750da75db3c9ce3f1507e15d1825f0cda40be11b01b729f39208fced1096b2692c7021c253e10bf9c3fcea97cfafef973fa0d2e6d9f8cfc7f2f970c5796ad2fa732cf2ab6fef9bbe5afff714f9defda79fc85f6f7807f2f0fd6d3b8072e6e1d5c29075248546f2a34b93cfc37e5f2c38afb4d5cfe0001a797f37a31ece7f2ac7bb34ed767ea1e165a6334c6f2b3f0eee61df3406e92035ac81205549956994d3fac887dd3e6ced99e9da61a2dfadb32fc3fcbf62866da39d1c39f0103b3b2adbad59672f09e4da11206596da76c3b67a85b1c13f8f3c6d4a10bc30a0fe38925a1e73c03b5a825f5af1aa76248379a003f3cf9f6f3f9bf3eafc67878d7f9dee50957db0bdb97faa1370094fac19832d296a0f67e982d404e7867e18fb8873c31be18bbe3be3ffb615f18af1ffb4fa60971db70b1986570be81947320a15a949fca760c8e2eedb4e1b6656dbf30012ea6893e5b6900fc9a1702c1da773672ca85955a06e65ddc32bb95dea8dd7fa8d2e4fe4be43⟩
private def x73 : Box := ⟨(71,⟨[73,127,7933,8191,131071,282427],[3],154742879666594950844951619,88,282428⟩),unpack2331 184 0x660cc279e753799ef14507fcc7b6793fddbfd3679611a5a3795f507624c31a926d6a66244f5367fbfcee1e413da4be78ed37a787f11ada78da6dc85b6f94fb4b4320d18664d18004b8df56b85f5d4db71fd1be50afeb94bed0974fe2f58a3fd2f6f97f147ff35dccfd4ade50e57d5a0cf337955366fe413784a9ad6cfba28b0adcc3ce547fdffd62e7b3db348d56059020d3492aa6093f1ded95f1fe8d0fad9cde05973f25b868b70b59dad67bba6872450c0b75dd1b9c60bbc60c329edc51e784a55ead3f5747fb3b40f45a7f52af2f8f6d1de65649f96bef871c7ede9f8623f7589e30aba7ed85468ae9ed0c2fc346bddfb7c2ced1b8343fdade497edcf6da052316776672fda61b1f3b5ab6649e7ac19e30b4e38aba33f2aa590a1e3656471aa426244fb54ca3909e1f9ebdfff0849e1a003da65424823cc3f74ffb758f44e33e9e3b9ce5924887c3f446a7f356fc0976aacc5faafdbe047fb6755baa6bba7cf186acb366937956b49fc544f3d8b9e3fdbfacb3a429d4da3877e9f876df907790eb54833d9c6c6e132da65973b289267873ed433f5cd00cec56f2d06e6b71716fc87096769432a7306522ea2b16db031db21c2583⟩
private def x74 : Box := ⟨(72,⟨[73,127,7933,8191,70607,131071],[3],38685856892645779951313079,86,131072⟩),unpack2331 262 0x4ad3eef306eeed368188f309d895338b8d7e6d2d87f8e0e6c544329d6f347f32be6f7cefd832b91e7cd1e7da1e7d4fe3e07dd89f93070be769ee1d4d0df94faf3b43c0fdb3ae132c2364a58f650495b2431ced317e35b9be58a28f2ab3db9089ed183a8fe320b4552b721e7b8bfe72b6859813ba8dbe374fcd4cee64dd67262ed2d41cd13eae392a7b43bb0e59f4dfd8ddbc7cad40afb7c064f1fa05be6fbbc02b7817f84dfc2daa08ec190e1989a213edc2d7221cb62f8487ed3cfcc7fb1ffbaf419f98a172b554833cf2c195f6c2bdb2fed97da417d3db1f8dcff6cabf6c7bfc67beafa06aede12ffc2fc24c25e58352f6efe16dff9030937817f6bdb848bf8efdbe65b07564bafcc7cb7f5cb4d5ff54bf08dc2049ec92ddbbf36fc3cf1f21d0ea3de733a83a0da17e5b72bffa7bc54e7dfe7b8a9cfab876afdd47ff374fe3174f5f02e6ab4d7d9eca09627dee23b29d37842f1dcf209f1b9e413e6a6dfc6e7904cb3a9af09ebd61ae7b8a37c2d6375039e9c7ff6d97f9d3c513bfbcf50b52aa5df4154a21179260c0276157a63dcbeebe07cefa7af72b6c8381dc6ef122935f0a76ffe8a37ff8a35137c2fb5f814adf824df0f33db7e3dc55d8f1b9af8a702ff7744d4d7dd0700fcf2a6ff53c7054772ee21467cf620ff97f95cf577e91ca80be7beca653136de5309845dc1fe943af4b82f1e050f7b9ee20586fb7b48af0ebc1f8bc7c6bf4d773e0e73f7e7b5ffc4bffe8337aeefa9bf8eedcaf9aee301d15e2f5318bfd4fe35b8cfe0c6fcbe2575807c0f5eb2cbdd47f1dd7de7951dd79c70da1fc2bdb2fe49a0ae2b8ede31c6bc6a3bb387dcbbf0ed1ce3d68a23602f3a04e046abe5c3aff8faf02757af7e113bdfcf4ec22dce7f3f2cb79f84aa957c60dae387993278ae1d7b3c570e9e1ccaff2c17f962dac253eafcad4fa6df94daf4b72057cb50657e499dd823a5da75cb506bf2d02dbeb94af95a7a85a75⟩
private def x75 : Box := ⟨(71,⟨[1471,7933,8191,74167,131071,524287],[3,1],10141252820427868192978208355339,104,524288⟩),unpack2331 292 0x49b8c6796094d90d369d08b71d51f3afbf347f3ce9c7e79cc597d172e845d64efe3dd2efc7b1be3e7599fce3d99f3dff35ef3a11635f5e8bac2dd1450be7bfff1e2eb83f2579e37422ffe7bfedc2fe8bac2e1c158d77e3dff87056796307aa0656eefcd84b357d34202636549e7d72d6bae6de7bb8f9f96de124856e5dd3d3eaa49beb0c332f8d2f8d2fc6773e3c602eefc7a1774577e2ebfed0d1e1c8bf06920fab2c126424bb9ecf3db645de79c9ece9edb5bcc4fe3c39119fe303bc3acfc60ba76ba6beb82a7c1326ed8ac5e74f684bb6092f01a5d825193b8f5c0e376f0ebc61c6d1c6cbb04f52b423b96e206d49ba7bff875fc36cecdcf6b665b725e7c4a054dd1c5d5e39460e80c697a9a61eaed3cbc6e1135f9da194996d24ec1b7c966be7f3c067a3e5bc67e0336ecde76cfc67e0026d7061d459e56a306184a35de65846974046970f1beb6e6d3686de5b6f977995f98f2c5c903746dceb6f2f83f4c6f290e547614db6a42fbc2a97d54b6885c7e584be77f67b3fe5fb797fe5efcde1f5ea9e670657cfbf5496de64c1cded41b95fc2a95f77e3da7172299fc7b354adbd5995afb661bee9ef39b60afcd95fcf744d7f9f9b5f906df76f2bedc481f484d8f65b81e4f20893ead649990b3cc1271dc67b6de3f39e3fa6f3867d1f3dc8c777367ef97b3b2ea6eb946c5b37e4b1fe753c24d54db8d0480d2fd5fc2887e27d8d2d5b781dbca0560078196e10695af53f800c6c9d9db1f3d76947f9e73609c7c62fc229fe37931ddf870c7216419a396317e7a97090db81b6dcea5b0765b2f904eb767977c3beff15e1d8efcc28821ca6b5f50198136c815ba7af19b436f2c8fc7ceb1baa58b8126f5b4dceaa609b4902a8d2b5d4d25f415754a42a6b3fdc7bda3866d73958325532046e4c9c5c63717872d9077397c697e31641b4dadc96dc97cf1da03bc933a5fd46d16a07d34b93b555a03b2cb16d241516d2c0f271f5d4f285519dda4bda7181f4d2ebea5182a2854d369d694095da4ba9827a6094fd72946ab6b6834976f0eb3cad025e340b8c155dcb4b206e68⟩
private def x76 : Box := ⟨(71,⟨[1471,7933,8191,74167,131071,442367],[1],316914038700051460994624240337,99,442368⟩),unpack2331 188 0x41a6a6334cb60c91f42b7522ea2e9c5d74f9f9f979b90db96edc5d5c8dd44e67671eb1b468dd43df3d6f7e58adb2ee777ee441a13a9d4d30cd95da4255916d14cf2e91537e79d4bf6fbbbfdbd8fb439bc5a8b9a19db1fe28b76ffbae37ff8cf7cf3acabb8a20acb72d8097e6f5dc516a3879d76e7a59db784b36bebbe90cac35c5fbc3d1279c2bf9d3f9ef3373bd35fa04d5dccf8b987585fa8efd10a998eeb4f9ee777de5317e8ef079abbe6ffbdf37bc7a3b78f79b3d967f2bdb573c8ac774bcd5dc3f9eff1e8efc7bcc1563641ded0c7234f6b1b5c3b4a511f3abc7759b721fef16387fcbd9afa7f1ee2e30f9afbe3f9e9e08c7f79b3b55b7e3279b42fbd821df93552fbcb4b8ff9e9bf37ff2f7c2558007cf7fc657e355fe6fcb68334bc296d04fa13fb5f7f8f4fdeedcdc392b2b8dfbdbf2f06cb97b64a1af1bc3c694e1bda4b07dda19e6ea20a98fe3e85302da1295f32aadc70f2ce3f17c07cdbbf35f4cedbedf2bf9a77c7f3fc463779ad862c6f9e7fe779fd5aaf2361de0de6fc42b69b8855a6baf4f433b6617b55819077c259ccb36f97f80d4fd41f59e3fcdefb8e667b6ffcabfcabf71a05dd3d9a1cb5ede597d9edbc7168a0b3db78fb1615059ed5638bf3edcbfb72fc32de6d0cddb9878e8ae39825cb2bf367da825884cec09f36bdb03979e6d7ed81d6d90f1b9eac7dbac816d3779951f6ea53cad374aad2b4ec6eaf1⟩
private def x77 : Box := ⟨(71,⟨[1471,7933,8191,131071,445001],[3],38685796257386168112971097,86,445002⟩),unpack2331 162 0x1839ddc6c22d1f5e75fbb4e51abbffba3fdb395ad643ab9541194721e62df973933a7cb6e51c1b30c7e17e4a1c69328e6d37019873e2e3d86dceaf36c983aaef6e8f377f86e650837396d32f3959f8c26a0edc2e4169cbb63a5b668f97062b873c6076b5b721e6d0f9976092e5e3015b81543771f3c7a83360db1265a09359fe2c5cc251926c19e4c23610941b1d9f80ec10ae0d0bc82375b4d545604ed4a81bab725b72eb725e4d90f9e2efa7bff875feecf5ccaa5675a4292b75e59b2e41892755bbb0cb593270c6cbe33fdbbe0f995f1e7c31ded0f3f37fa832ff1cfc0cb9b5b2376dfede4b1f801fe63036e9a055e8cedd6ac6f77cf8b4e90259f57fc9a21fe8f3778d76199427f1f85d5209dbe7aab20968bf25f2c50db21b725d8279071bd71830a31f8dd52d0a1ca429070a330667b7938b8cf96f6e5a60870c62aae51bacb40b9958baad4b179b23ed3779e39b17875ced03977422ad7f45e74ba29e35a9aeeb780d224c317f42d7c5ba00efa02b3f8d86c0b4a5dd7a115bda69ed00384686d038ed025f⟩
private def x78 : Box := ⟨(72,⟨[1471,7933,8191,74167,131071],[3,1],19342941595782211256388597,85,131072⟩),unpack2331 209 0x2412ca4c9001ce7b71ba728d0ebced09b4bda523660d1b9c3cf1fcb736ad6e472f3a86d81f3eb1b092d4191bc067232c08fcdb541a377cf6dc325252c6f7737e5a1ceb3bfd7666d5bf30ee36c1bcb83556ab6d876e1f9eb61e6d98356cfd5b2aa496049a4b98784697b64bdb2300c2375cf6ea0b53ae1d73f699292a7504b72fc2b65c767951c5e7aa4192f365134876eefcbff25fcadf98e85f519813f0fd83cb1911d17e44443c3fe5b9b7569cbae4ac1834c836d3b60d31c1a54aa09aa52d1b2c1575b4846cb09dd0b725f9a7f25697d4d6ed8fcd3f92cd7bf708184b063cf6d5296eb55a94b59f2b40a3c0d4d2a4fc6f52b6072000f3c634a1d52e122c16c26df16e40fdb18ae36796194a477c392da06d9e5f9687c6bba7f085e5a59b076bb1cf960975cd8b9071c16ab21cfc5412e3b504b0bc6f761d0acfe7b66d91bb4d36f54eaf8739fa61f7467ed3404da3a9a7d7e5bcb47fb701a41f98d135f6f28d2ff2d4fc87cd91f9066c1b551985398324e72e535372db9b3b3544e6d0856e43ae7c67e385905a8ce09f32f30dcaa092ea84a73508d292da43909356ed23ed3ae5504eb6c8618d0db725ee9e9f9036076c00e569ea033a013a053a1269eed8303b0661bd722c5d05f0531e32b669cb4c15479260eb0c60e19674a06f2a32830968e508dd6d482375⟩
private def x79 : Box := ⟨(69,⟨[73,127,8191,131071,317731,524287,1015423],[1],1298076157480934442333719402102031,111,1015424⟩),unpack2331 127 0x54d36a5fde6d7134e9329a4be9ccb30ccae4c9eae45be31bb6d4733484fe1be21e3dd3ff067f2bb1bcae55d7c85e001f85fb3a7d3c774fb74977878fc3f06d121f9221f97e88d19f6734e1fcd38ef3538732e56f1fc3fda7b2a132b5f97fbdfe3fc7e23f2c62f8477e17e1193f85aa371ff59b391a427daf8fe20532f0e7976fdc03f95fc9a75f9e7c6afc237952f99bca9354aff9563f8b3ab9bca81be5e557fe33e954ac5e77e1b9c24dfd9afeb83ff2ff7629f1f69fcabce1bfee4438b8fd4fe28df97ff56089e1fd46d7e4dfa09afda65056d98495800034d596e16e59bb661dc25e37786ac6af54c24d5f0e05faf67c3bf5ecf92b4c17f57d5a6138f9dff3b3bf11f863bde7625ddef446e1caedcb03fb35fb7521e52be7b6ffc503f2fed09c7cd5d9f35f9cf1972dde1cb57cdb8c5eddf67c6c2bf57d5a5f6cf7d8325⟩
private def x80 : Box := ⟨(71,⟨[73,127,7933,8191,131071,317731],[1],19342898007212436144528723,85,317732⟩),unpack2331 295 0x541e311e6541d9c91212e17540ef3ea5ababf4ff1e6fcebf98e304976b768837f5f87fb78ffcf9433e90a50fd4d5698ba9bcf27daab8d7aef747f867286ebfce6e3dcf530729bd528d0e4ea0b52d0c1a65b6757aa2f3bf67904d9f6154d83be3edc4182b9160cfe9eb965fcabfba5d10f1766e3d9afcd07db97f8cf76786ade5fcaf32be2ecf60e73ff79a0fcfd721f9eeaeee9e8d5bceb6e140039000e305c6bbbff747dbb8dc85a9da0c93c5e77f45fe8dc1bcf603efda647ff9d1c19fe6f6fc7efe41297f34bf8025fcab9f9b238be6ff009df17b77d1229ffea75ff39ffe0f7e7fcf1c011e1cf3e7120f699b3f195c2753096d7a14ebe7ab86653dbb9fe7c70047f8aff8a7f35bfe5af76f04ffc15e037b9aeee9f1d000275a41e61396ac1847f94872a4d54ba927e69c6730a7fe55fe39ff12bf8efe57f0aa81e4ff0a9dae0fc28d24f0f2952bf9ecd26fea07969cbf9be5c6b5c2f3e5af9864dfdf28cc995509b0037cd9a704706995508034f281be381ad65344d7edcf2099afdb9e4139c1af6c31b29ede7576f47b79d5d9edd9eada50b8719ec38cf3427d4acfed29d5f19fba3ff8757100dd1f76e024e61bfea1ba7a2bdc7e28cee7a29c0ed36b703906d347f8f6304b4aa04b607ab725e7c304e5bee5b4de7f54f62ef679304eade411aab5b605bd4234aa2c60b593b2de3aa6d5ea69050a3eb07aa5f3661b04cadb65bc67e03ccb6983aa579406da6604da0fea591ce5653dffb490327997f0651e043b8f7f8fc509be75f857d9d3edfae3c3b2af39bae069d9efce720ce5dd61e33d8a71aeb5f32dbedfd3db03dd7835767bbd3753713fbd11d94ece7daab8d7aefe3fa37505f9742a6e3a307d4aae5ca98127069d5e1655646f0aa96334fc678f8810d037c79edc78b0b3cb0e3ce0be8ccaf4ecd4fce4d2ff6e64dd7210f0ca6df34e4be17e2e4d7ebce8d35dd3d5834506f32a54c0ce19e52c5f8d80c6aa4eb4c0a129b6cd030dc684b6e04967b5a7b424d02184a7e9bada7d6dcdbcca8fb759dda2c4fb78adb9eac7dbae6768b89aa904fa96c0ac9343⟩
private def x81 : Box := ⟨(72,⟨[73,127,7933,8191,79433,131071],[1],4835739721358335951696089,83,131072⟩),unpack2331 225 0xb5269b12a79b6d9ecf4ba154dbac6e8eefd1de33147fd345d7dcff8691cfcec70f14e8f783c7ff09af74bfe6b3f9d015c2c6eb083cf7ffc2e3d778a875ae84a36a86ef98517b838b8da453f8f6ef353cd777ff85dcf7d685fc79cbe19e1d67ff5d9f85a650bafe8b7f055e8f7fbb8fdcde3bbe66b3f1b5e357ff8afff4537a1744afea08277be6a92db01183d6c3bfecf5b3ef5d85d69e0adc6bff47f1dc2d1f66bc53a9fc50602ef4d6298f3bfdffe8bae26b77ee3bb3e41284c8699d83681c991f80ca839d52c961dd9dfc8ff13806d258364a5834ca580003669806d23b6698660c560e06cf5db76e5b81b7772e1dfe0762b9b6df88f9f8b611d9b61fd60463f3e12dcb171fbdb8d7b730c78168f8edf8ba1f171fc638d7cf36e1b7368d7fdcf6e9b6a048131bbefcd7f9cbad3903b3b15c8315b812f9edb06c975e6c59606ce489a9dc7da629479079db8ff8fa6fe73f3ef5be6f8f753f72208c7f9ddc61daa9c13dc6befefccb35eea77712eef9a331ff023d77feebd144e3c79eee3f5edf6cf50075c6bf447f70dcd7c53a2ff140697f2967ea9ebceee1ebbf74fd8bb4d35f993e15e37097f70efdbd435ff3a9b9e4ae31537f6eaee3ed3163fd49afbbce9823216a9796caa41bf3206deada92067dc6c257cf60fefe373cd7c53b3778fff9869e40ae36acb954d320e5c7ff3f0d2c25a092b5ab5ce59ec5e7cf6abcecf4f6db3a99d9ebb3e762e760bd839249ba7ae73ceb98dca846c8b0cdabf036afc6f1a2047b3e8811ef3009d96833d94ce859b91679dc157a9fa9b96307e3b8457b9dc157a9fd1c1996307eb702c22bda8fa95372f1be8253f2a96983f380ddec129d4afe98272f35460bbc696c1292f9e32b4d25cad34ef⟩
private def x82 : Box := ⟨(72,⟨[127,1471,7933,8191,131071,149503],[3,1],4951826692047230534360440371,93,149504⟩),unpack2331 319 0x13795f4d0194f21934b1227cca8eeae79f923baccf14f7330730fe163edd5c7688f7dc774f59da12c859cb7d4de2f4ff38f90be656aa6e58dd79766126778d56c1da9572f9c5bc28065b5399a5be2f53e79c1fe711c56ea4edabfe6ff6c13c7c4bb8eeb9e3ba7a2b996a6fecbe05fc6ed3f1f4d39054c9fe5bfde596c24fb2c21952f352f0af74ba3e77bcd714cef35159cdb75536f5f8d784de56a96afbf2f5be5f0db2f0fe3d2c1aa8b2a6c87d2b0fe3d96a5f5535ffc64fe6f4c82ab6f35f8b3fe3df3bfe71ee8f4fee8f66696a9ba126ed14cd768a4c0cdbe3af63440aed14c3066ddadd7b1a2cb55032f7969832f920aa5bbd41296d7f9c70685e0d37f0b5046651cf6928b7cb73fe7cff9e9e3dd7b38f77bff9ece3eebd17f1f45fe5affc06fc7178ecafa2f4b7966c825b4b99642372b4ee599366099af3c27879ae7e28fa471799cfaa885a70af69c3c8e2fa735ba9fcde3bdbb3816e4ec19da61e73b6e1cdabd8390f362db84bf3d9eb6137c77573e363e71f2ce2498fbbacc12f1b7b708b27eae6be673de9afd03ab24dbfe6ffcbd3b71f38f9d577452f544c2dbef9d854e76c24abb70956f6c2557f503464e15508cc849f747803eea2c327dabffdefef3b8a2f7e7ed0839ff0bff0bff04fe7710aa8cad8c92a9a1c28ea3908de5fddd8de4138a7799b4a0752cc0b65e769efda42bc236d4abdb3df6f97c7ebafff3dfff86cb01d77e9e9d0b852b67d917bf5d4d7f3c67f7b1dd66642cb0159bcada6d52be1b4c83bb661fdf171cf9f563c5f3db357e06af940aab1dcd609bcdf7534a75f69aa907db79bedf2f81b7be0556bee12d2e3fcb5ff697b61cded8657baf7e9ecf0cb6fdb35ddd11e9f834eeee8a641826ab656b75e8dea8aa26b5aca42bff3b0a9a02f9d7a854c7e616dda5c26f695a84b925a98224fd0a740a37032b6fbe75eb08f73bb9ebc827ea064d6abfce3fa95a8c859f260ba127846876dc330659c775f4ae3ba844d97814b17ba268e0ccdbfaf9f7b8eebf4c70d5e365033fb4c90e67f6930cffc277c7ba96fdd2f4e826a9d82252abc6e15af773d9dbe3d2f2da5f97be6f7b4dfed20f6795b0649ced07b77447a56ee88f69dda6e194aab5da44c3f2f7534a5913aac84e46969cbfedd1a2e6612be761479f1fcec28f1e4a8f04ca361dc2536df86f2a0d52ce6dbf30b781ed37870bead1f70de542d5583bb447a56af692a59796366de5ee61ef2cc37f0a2aca799553213b0243934133f16c2178342f08c59bcac9823b025bb50384e65906ea9e3da61bff3b0a3d9fe76147a5556531ecac823b026dca03ed8f656502d42866ab6124276e5378726ec1f98e0d0bfd552de0769a65a0db09bd872697b0e4d351d92a1035a81dd52fd036bfb72f641b4be1b4a5f0da4afcb681aa90c09⟩
private def x83 : Box := ⟨(73,⟨[73,127,1471,8191,63463],[3,1],147575723143654602801,68,63464⟩),unpack2331 288 0xfd40a9aa5bc5234d4dcee85a55355c96d81694cb3f25ceabf6f1dbcb4a58000661fcb53ca583877ee77bcea207e5b25b7bbde8c1c828dd982d4b384c859db9dd8790d1fcc239d8adf369f612cedc493687e40be40bc79f326a9c0019ed972cef2c5dc7b6e56cb0966de59019b69617e7db2c3d9569a93c7fff980976a72b72ae53dba00fc7073f52cb568403ce8f36c234bfb64ac1567ab758b9b4876092fd832a2ed9284b885c9b3eb54dad720b4c384fae6d2dd9232bb3ec669847694780ce804ecada99a67db1f6f386803b3fec7c2c3bf9e39d8b25c1933e1763bcbb9ff1d8f786e3077034ee069cbe43da637cf776ce2d54d3e583daa947e0d3bbfc77e63f1df98cad5a3212781649e68ff97e4bf989f2c7ff0b4b8927b3910e72801be68865baa3ff837cd1b65c00df0bf98b64344b61f9ba436f9250b77c7eb5e1b9dbb340f0bbe8f3b7975a5f510b4558d92bbf71a0709aab263de38dcb8d87da95334ca12a849cdbb70ee7e2ee9fd8deced25723ca584d37a2efd1983295158394f8c6bf861fab52885cbe5207c67fc7342aad967cb76fe2365366caae10442c5be7aeec7fe3f38feb22160e3403cebb055d78bae42d647fb5df13ed03eba9fc7e16ec6e6d7d4a4aec77ee61f21e84d92d9eec7ff1b0878dcbb87433e1ddbcd4d773f4d3dbed4d27f3d53b784877b96f2f43cc9e879b5bfe6027da1f97a763d95c2751cba3e7cedaf9db139f6f298c62aca3d94df56434c6f497477a35d1ef0269e59e1a0e8e7f20c1fcbbaa53d7c0df0636e7c6d3fe6a86794270dbe3cf6b71579b7e104f41499554b2125a7ed69fab4faed3c769879b4b9426953f9f7f39439ebe07da946c97e6bdc66940b564bb378d8265b048786766e437c0dc96dcefb7217be6d942d4f5482dc306c9641681db025ca154d7⟩
private def x84 : Box := ⟨(73,⟨[73,127,7933,8191,79433],[1],36894047663925169959,66,79434⟩),unpack2331 221 0x856982a679009dc81aa689da65cedd6376e37719f698dc7bf47d76351f3baef747ff3da0fcec7f0faf5d262d09929f684b7b3bee3ff3677e63ce147e6a7da548d33d4492d3db9edcfc46c23ce1f38c5b9ed9f8f3ebcdbdc7bf1ee3d7a7c1c86dce2d8dd731bbeddfb8731bb31dfb8cc136ed1bf6e6da39b3b9cb9f80e7d07681f692ed318c0feeda7f77cf8e7c73de8c1c9d9e58c1f6c6c36e6d8e7c046e05940f6a3ffed3c607049f47c2361db30f997176e4b076bcf181f5f762f609fc33e343cf96dff9bff2f960eb3cef67a3c0936938d0eaf92d98de55ac0a4c3f0ad3861c6875c6875e650694ddcf8e7c406e58d2ee681dc11b979f77cf5f35a7d3cf1ed21f9c33e567bbcb15833d7c87d8f5b85a541684faad092fed8f4ffb798f66b4d09ebcdbda5bb72e3f6f2f0663dba08dde2796e3fa2dc6c1b2fba8d7104eab829fec7f7f4380eec4fdefec0d63edd0b770e3f6d1dd8ffc7f87ec5d3f298e20af5dedbc9577e8bd1a20eab5fb63df78ee85c7fe3ebbe4982182bb067bbe3fbaf57b067edc724dc7f40275cfb51b1bf58d551cedf75b6a6c84993796471e7fc429b40b873afe03cdb0bf0f2bb04ee8c1aa5d37c29a076e796ecf67bb3de7ce343c87e650f36b73eab66c9ce5dd3d9f74f79e796dcf56e75f6e5879b76a36b3653499f8b6a92db54ef0d4ded9f8b738d51b2e506d241a69369970692e0d3af6cf10b497546f5⟩
private def x85 : Box := ⟨(73,⟨[1471,7933,8191,74167],[3,1],147576058745124484107,68,74168⟩),unpack2331 173 0x95a68829981a19a5a345e3db69a3ad935634d04e345e7139552d4324804f170c60f0e620661e013b80c8479f224fb5b98b69e308344334bb3c9829e55790ed2724fb64fb71e7f386008e3c463893418d1330f960a91a4110747cef0ef3bc788c8258cdd8012431e7f8e7fcdb8ddb9ed6c0d6000f81f8a82d223becff61dad5dc40e1d81f21b5412e45b9d7f6c79cfd63d6f24d8da1291d4df4115c13e07f681ed0c8f0d59bf2dfc283c8bed81b6ca4b0f81e7b670ff92dd1e7f0cebdbd5b81183703da6d616917da5811834b3ac25472612ddfdba95d96cc71761eddc43ff347f1cf1dd9f8d8d9b7d59e5bb9ee7767b3c9b9734b95143e4ad84b26796de057b703a95a45e11a2fb646fd1756b770b5ba30218d2f85ab4ad6c08f6cebb675da07c0da5dd9ebf4a05baf098248a3990b46212deeda61fe767a7dd3d7eb412cae09cd83cece0cdbacda30cb75b520dd658d170f96f81e18d26eea0c65614f3b60dceb36b6dc02da84550aa65ca0deb2c06ed6e710da6fb52064604d4d20b449e5018376cb70b4c5b02d⟩
private def x86 : Box := ⟨(73,⟨[73,1471,7933,8191,48767],[3],2361200358416881080537,72,48768⟩),unpack2331 164 0xa9a4aa469f81ade470ef6ffab53ae361ada5cad71eb8702d925234f10685f88ff9d47ba7f81da9902a0e619b63792f1c085dc01c7021c068d9719bbc83473ed6f0bf6e75f81f8c91f236f0bf0c907e6d5b8ab08abe4689ee8baad4833216612ca927d8dd0b1ff85de217e631ff8780d67cbaa3591f98e14d82d4fe2d0c6cbf11be3383f313f877c4f6c275e2e9fe3027ca72f69e4fb3a7d3e7c43c2cf95df0e7e39df13fb4737c2f09810e549330679b161c9246e11d1f7739c8324e76cf198ed92ff6807e63aa49a1e508e6f9d4a195b960dcf6db31d827ac381bf5d93fc6097e439da3cdbadbc773947b76630da15dfb1fcee2b5cda3e2e98f3a76cdbb4d11dc9a5ada8fddc1fe8bb2d2ee02cd7f39ffcaf1f76781b4bceecfa9e6de3bc7e1b75ebf6a833c418d7f0bf69e7e36f3e8f3e5877c686d3abe8bdba15d1f7fc5e77effbb185c0b72e5cb5ce3fb1997ba27f2cef872ebbedec7f877d97bf0e03f004256ced256abb649aac3c7cecf8169726c95a19572c6d52db8d28fc62ff1a05b7d042fc369a25534f5⟩
private def x87 : Box := ⟨(73,⟨[73,127,7933,8191,70607],[3],295151916843892088649,69,70608⟩),unpack2331 158 0x1aa4d523ccfb5b50191d9c3c2d2dddd78f66213c6ba3c57b7478a8df5e8c0f1b76760c1d7a398bbecdc70effbaf63ff1f3abde0f8767009dc1a391e3777cf1f03432d28d0f96cc6e9c2323fe5b3b07cb07f9e40e5a5d41f19b2fa8d37940c903cbce1e70ff6c3de65fb7f6cfe025b75b9184f6ea7b75f036fc2a7b167b63cb1509b256ad7c5c6e7ad865bbb9e8e8fe1ce3c4e5bc6ca37c3cee763cf69cb963e771b3ddcd8b69f66cb293ef353e7b6d085fdd1bc73ddce50766ec96e9ed1cef9a402360ca760c0fb4c330e9ee8fd21df77a09d1dee66e43903b9f6c1356177d28dc09d9d3e5606c5e4d6ef098df3db9eff8fba9fc51346f65f29d4dcdbd5f8457778bd3e3f817a17d34e12b8a7da3096640bf6031c77f42e3742fc8786751eefff1f8796b51eefff1ffe62d8fdee7c6f1f6639edc703cedc5d031f6ebf07292b69049c5df4fc5d6f9b15e58bcad1da81a2a827b4b7c872d2164cca39bb3d9eecf5b94aad2e28b8d84c6dcf6b73d5b81e4121b83ae34b840d3c9c2d34f58365⟩
private def x88 : Box := ⟨(74,⟨[73,127,1471,7933,8191],[3,1],18447256065717220491,65,8192⟩),unpack2331 231 0x4b52faa9b240a74167406740e7412776828967f554b45a15f302b8ed347dd47d9ef5ba8fa676cf1d1fc7cf4590ed1db70bef6340ca7d7e1ce6d2b1f537f7b1df0f3afe1dcde6d2b1f02ff386f3deef133fb3ce7f0cede5f9034eda271ec2dd465feee4778b8db073f97ec59aff7fe86e041336edf96918fb9c5d576370b5cda1fcb5f3d3ee370bb8458d82751907fd7056213163dec93fb57fdaf9af99febcd7e6faec0543dd1a29aff16231fcdc6e810dbbec614673b27e6ffbffee887f167e7b1f76117476345331dd4c463f9b60e57f171fc6b1f719177bd367fc462ef04dc0cbc77dc0566742be9d2f4e857d3ea6bcc2f9d6e6a9342cfc825ba8326cb9967144ef3ba15f1eb437742be3c0a4dfa684c95d5f5680872967ba878e5b42d56986fda4be78c1a4b834caf9a836fee41b2beee7af209ba15f1ecaf0a30caa8195653b027cf1da701a9a657d6e6f43269be1549a6f729f5e22cffedda11fe9a1d66f2a4d5588f2013bd51b16edbbb76bcca6f3bfeb5036d709db54261bdfa7ad9bfba80fed95fe7b153e6b37b66fe7b8a9f37aec514eedea147b34b6cbe376caa6d236ab53becdbbedca6bdb94dfa1f380dafa6d3f3ef5b94df2c1b576e6f43697ba983b76983cb1fcfc6b826f2aa94f8d30efedefe40ddbb40de58b091737697350aa92f926ea9afc1bbfa982eedefa4ca935504ed08af42681592d0810e54d820de6fcfc2eaf852debb797b092bbea872a1bca6d7ed4a8413e73de906d0b3d95f41933ed081a4a469fada60723b63fd6463f3f06adeeb3bf91c7ff9b6507687e34bd58d58355af667e2de14355bb67e2de639304bec1259c3aa1580bfdb2f548123834bc68b3f06ebc9823ed97069497683bb43ac1a45fed340b812b77cc3e07afedc9552fe552f5da0943⟩
private def x89 : Box := ⟨(72,⟨[1471,3967,8191,9343,27431,131071],[1],1237943372306880584103169611,91,131072⟩),unpack2331 245 0x16c9459be51c4b26f2a12b4fb1b9dc493642806f2ad7d9f68e26994f5757cb7ef0e73f0ecf29d45fcd83dbaa13fab9db7adc25c9a3ce5f2b283fb47bd52c09fe58ce679f96feff2f6fcbe7f573f7b0f2cf7fda7dd8f824403b64e659cf6e3e2c78dff8253fd2cfc2f54be3f5b3ebdbc64096fd73f7771f3b7df41befa0dfafda1fefced3f8fcd7fdaf6feffcbeddbf2fe5ff7ffbf84a9abc7ba647dd2fff708d906d5f769a64ac3ab19d4538ee87e3fd2eec5782fe296fefc6dde36fb6c2a9727cb5f3da4b1be77bbc46ed46420d57f8deeee7bee6de06fd8329ed81d5e41a5cbf2878c5438dd3b3df79f994de0680b4b3e5b329bc02e0dcc27e5ef9b279460bb9460e93e570aab502fb6aafa3d9503b8792df306ab5f85a4a9ed0992127e42d57f5e59d45377ccb4eef147ced55e35c81f356de4afcb483e4bc6ef6f2f79eafc6de12e134aab2d90efb7d40d7c1a59e05a7de16926604ca0d5657c83cde2aef04188abbe76aa5cdcf58fb7105c7ac7d82b4d57295eeb9e00f837376e7de22b779867659f3ac2e198bf19b9aee8dcd6eccfc4f35bba7e17122cf4a167b66a24f8d2c689d71f9dbfc06d37775014e3cf5119f8363b17d8ffe3453de34eb0fc1b5672ba02bf7eebd145f78faebefcb5a9fe8f4e8fefdd151ffc62fff35fe00d6a5526409d9b206f3ab2c1646f2d979e74f99036db749da51f3b593fe29fc7bf8f7f1e0fcbf943326eadf5540660cf6977934d1f18b8bafff1bd7995e34bf9dcff163c28c5ede29ff019ee0069f6dd1aedd8a8ffc717ff9afff98609dd6096aa5060d2ce98394db60c87171ff18bfdfe6251aa0b3066076daec6f1c0d8b0cb75504c98b269543930659b6d08e8ae1d5dc45777fe2e3fe7b48e7c3c7829460dcd2c0bad281ea1926284ab267702c5934c1d549a43a⟩
private def x90 : Box := ⟨(70,⟨[127,1471,3967,8191,9343,27647,131071,1048573],[1],166153518774857174782513024852586697,118,1048574⟩),unpack2331 262 0x160950b8520cf3b04d4850459e72b91e7fa960732c9aff39fc7f193b55780d04a9fa6d2b741e89b69a100761fc622bfcbf69943ed01fbf697ff216de1217f9783f69b1dbc2570f50731f6fca09b7f1e837e3df666148221369b0fb3147c3807f15fb78114c2d57d6097fc26c03872ff54dbafc9b9d73f85f69a009f0351f69b007ca748ff1e3d6ee26f32ebcfaf7451457aef70e8d14e7da0493c774dcfe7f8f9f8ee2bcf6a5fbb063ff1b2419ff0579c2c4dde05bb80fe3704ff36dff97f9da97f8f427b2b8d5421256e534ecaaa1290c69f1fe1f46f7ba6bf1da20f1ec6387f7bd1bfe37006fe281e3b826c33fe22ff1eede2beee26eef0a3da65e455f21e44285facf2396e25e5a16bfe58ecf2d84a0247657edeb7478667aba0b1167aba0b13c09db572976faa90e564a02703d9485fac3b2197227bde3f15b52fd701fb5b946f2ad32b5fe6f7f37bf307bbbf1e0537d642d5683b5b6484bab81bf0963ee1cdeed1bca9692cc3cbff30baacacac12d7ed95e6f29a18fbfaf51bcea1b75ecf62f0ef15ef0e8226da85b503af9aa56a5c23d959aa4cfd4994d4284942867684df9eca68852b5d7daca9af7b485ee11b6afa128d6714dac6f904dad97844997019036e3bf9787ba1e3c2d2bd5c33fbab900eff8f61ca6ff84130fe3d30b4967b66eeb86017bb19f0b609fd74f67a825ad17f5d7ef6c95dd3dcf60c87c9a68a4ca609553e215ae4cec69e4d9c206d2d4e659ed65b086bfa0768389f2d41cbe0009fdfc2d9045995aa83c823480004fe1613fbd9fc2c03d52c573f7a7ef4fdef9dade5ae7bd6f2fbdbd11f3dff37e9ebfd19a16ad93ee13ab8fddb8fcbbf1cffd170f5fd1e7c24b84f7f092fd6d4ad1ccb3c5e76364136b84ff467c1a56a1e0d2d12c24bef3b19f2092f092e50977092f26e5f8bb9ff556113f099793668f3c726c779e28728de54b55e7ab1b70a8f65635ad7cf3bef3e305adf4777d0fe7b07f0a217bc3a65dfa3a71774fc0f3f8aff9e07f827e348bcf3bee7f62f795963077f3de⟩
private def x91 : Box := ⟨(71,⟨[127,1471,3967,8191,9343,27647,131071,524287],[1],83076838615826979709757361920331843,117,524288⟩),unpack2331 280 0x55f29c2824cd5609216419a6dc2094abea0cb2932b8554b8ec4944270aa6c1d872ef19f8798fb7cdebbc705fdb9b01bcebcdbabf9c49df1c56f3367cf37ca3f56826513fa3779ffb805f74228bdee7835b9cd9b7213b1bfae0411673c268550679dacbb0960bf7135fb53db8c78fcdf106d39b28ae97b96ddf03e0ed2989f8ec18305f780dede49067cf7718f1eec34fef7f210469c147f83ff60bb89b2ffa06822cc10be90e55a690a49e42de78fd728e42debf1fae983bb7a8288b7af7bf44d8a7fbba0367b7ae7f12071efe5bbdbb1f4d0a7bb8cb7771453e09e6acad2429f240da41e64c27e3dd3209b785f6f0bd87eb6ac270fd76984fed05b1ffb6ffb6f7f559eff7bfc2ffb3dddcf5e5157c8791a8de550a403bb7bdb61bdfef7f85ff60bf969097f7bfc2ffbdfe17fb8bac5bb9ec5dd7a9ebc0bda9f2beb02c1fee1d4a9ecaceab75a11eca8729d7faf08f61cb5a134994ddac013e5a68484bf1af7cb4c127efb40bd8651aaf24c1b57dfacdb09caa0c732cf6c15878dd400da53fde596fef0dacc7c2a9362160cb3f9e9bf3d51f9bdfe5eff326e706ed7f960bd520f31f000fbc3b8ff296f1de3cdbcefeefb1bbdddf46e1f5694b427849b527f77dbd3760f5b07bfb077e3dd4e1cf3b759f2efc73b5ab2cbed52b4195fff71986d2970f2fe1cbf6b5737c3cbff8f769057dab4f9fc7839260d7a8de507d46bec251ad70469e7abf92be4be1dcafc3af184a9affd8289afdbc920cff679aa3e3ffce3e2ebd06f7acf4e0de19bfc31fbb04955e612a1c151bed02fbcf3be6165ad4235542850cc161c1595f1a5bde79df73fb8bdcaf9de009dfa1d7e6c1c23795cb50669e3edd1f79e7738eefbff1f717e05efc7dc5f81a5fdbaff95fbb8c5e07ebf8fa378fbba3ebb1f7968634bbeec7da5e90ca8f9d97c516e35b7efb9f7f3e25bf7c5dea3cf666dfbcdbf9f3bf5d7a8f81751875efe8f8d777dffd7b4b5f6be4a4c33e75425013f8e7e1d7da7c6efb703cfbe34de76f9f9bfec3af5eb26cbb5b4832cf163ebd97cd5df66cdb57cb07c9fae130213b066d753442e3c1429d133e3d47be8a71be2307ef87457cb658627fddd60cc7e8dfef77ee37b7255fdd17904b214e1048de55c9010e52acaabead0a29d4c932a56b2c16ca15663f69eca091bca960cb9a77c0832d2f0baff1af65e303eca41aae97e617c84add7e582f0aa65b09421bca9556b5f960bfcb6f86ab58c1d95aab5c0ef8ddf0c95afe7bd506d7d635af9ef6307bf183df047bba44dfaf1eed9cf7ba4a208f7749470a5c22175f3de⟩
private def x92 : Box := ⟨(73,⟨[127,1471,3967,8191,9343,27647],[1],1208938642297968289697859,81,27648⟩),unpack2331 289 0x5a60ab26344e6d531227f0bf68ac1df937c07ede521effe9f4f36e8877ffcfabbee2deab4b4c479d525664c8235491de33fe17e71c6fc9b4c9781fd145cf3c7ce033b45a5825575785565193edb4f6b58f7026f5604f690b3955cbe999026d1c25ab68b7941b861b43e150a58a0fc629fc60c7c6c07035b8da6dc8613f877865f01183e530f8c5773c65bd4f3b3e979f4e87250c687bbaa47b2b885f66f7dc73fde39ef7dc73476e3b0ebdf5c7e1d0bc5d3fe3a0dc77f3b89bf357fb8d3747d1d959c96d74d5ebbff1be415ba2631ddffe01656b1a930eedcaae76c338f9c7e6002dda8e489009dbae7829c96d5f9b06afdd10e0bbdc4df1753da1bfe36ff2d7ae8d179e4c1cf3747cc2e775cf7d8b3ddd2089b4aaf41f87657e306f978cb3ef74107175e9e7be9986dde3faed3db2f5d1fc0b5184bcc7fc696aeb77fd78d0fb1dd7abd0bfc304bee309511e09fc30ec9f93097ee8dffdd831ffc0bfb814478271fbce4ec3cac9f6c315f1dcddc5e040bdde67e3dc0b7ef7e010434fa7e7f59eda587c7b6fc12e7659e3b946ded64a026f63b86ef4ed225274af8d47827c60df36955f5ba3457b9e2459ebda4d3a309557d7f14fdf1783828baf666f71f65f12a9575ea6feab5f8a3e1dbe421db0ddc7fc7ffb4816317fb2ff9de3ff53eac4ff8b8387e33efc160afe003cb03abdec7d87fc2ddc050ecaa5ef0ea283e3e1dbe0ac23786d9f7dd1fc0b1f7753bbc06f21bf7f75a72b69efc775e427ed7d1f71813e567effb4f3f9a5f967adf056d3dd747e78f7538fbb89a1f21bbef8ef3b62f5d7d9f17f70d42bc229e317f74cd6e1a879d7e27a9b3e80f653a1670ebfeecf7fe3e75cf6a536e171e5579f57dde3d766ef1ebb9da0973ebcf3c6596d7cb2dbea9da6df7369570cd8bcda57f3695fcf8b785fa08d91bcab933d9ef1bb438c592ec1e7d00b7529bedd6f39940b59f0a9a6cf6c36a391e61e36ffcab3b7bba3f9eaf1bd7fc0a5f7bc0a24dc5cf7da4d774a9f7c69f46ee96f3bf0c657576cafdb9e7ee35dbb30651f9bdfcdffc15972d6bfadf345a9785190a88fcbdfc783f0b9b077fe3dfc7be71f379b9e2a85a689f29d4939d82be760bf71bade413f5694d5bfe63e71f379aa4292871edc0df6e06f64d81dfe78⟩
private def x93 : Box := ⟨(73,⟨[1471,3967,8191,9343,48767],[3],151119697434246308352933,78,48768⟩),unpack2331 145 0x422154e44c0296c73f2d9b486e3fa7e2efef7f98dd835fd7473da71dd1db76f7d8e7c6f2515d3cd229e3c2f8753ced2ba8a39afe1d4d3d83cfc6abff74420dc49f5d47cdf96059f8dbc7ef35f3d5f9deb61f7c5dccdb3bdfacb4167cb6fbb8e6feebd4dfe77ff2907dc7783e3dc1c033f6e3cfc7cdcc3e66803bebc7b99877c140a0a89d9e71fc7bfbdc7b9dd0afa79c8fba20fd0c2bd5ebace5528243b7a8b3bc75ac7f5d7fdd3dfdd8e37241ddfa42aa0cc84985b36e376be4a9d81df8543be166fe63f8f06786df0eeb99f1457748d15da78dd7fa9a64fbed3bcf260f3f9561dfb87fcb8927ed2ffc657f697fed1efe36ffb47bfc67bc5dd215c7d330dab3f357db227aa19d5f3e7ed9d5bd9efb68a1c9b29455dc717c7abb8a88d15d915d15d271db257757a029da7e4775d3f3b821caaad065ac3364e345769cf3b0fda77ed09dfc5df53f0ecf094d5bf6097ded9bf954d8add1f7904f2a9b2fca16d7e0d2c15ecfc670979e5ce1ff8e4a093d81d1615ea272215ad41cb386fcc25f60dfe43⟩
private def x94 : Box := ⟨(73,⟨[1471,3967,16381,18541],[3,1],36894920564514392649,66,18542⟩),unpack2331 170 0x16c391a75777386f0eb3fc3054fcbea5aa819093816f54fe75b473f2efdc1dd1f7e3fff0afe5fdd1ffced7d9c8876948de7abcc9c1daefcbe7b2201e4b84a746424cee580bc9a6d79bbc73cdb2b36943694490fa69404da0593c6b24edd0de61cfd5e7eec1fded3f9e01f6da7c9c13e567eff68c9f1b6bdf11bf1fb07a83f88ff9d7e534397e338f7ba378debc6bbd51ba816951f2c177aa343f0d3e05a45ec10bf25342525c9035938baffe7af38fe5da6924aa686d2fa863292637edc0e49f3f7d9fbd3f88de93f0a0e7ab763f3e07bda796d90493f8e61be05d1bb9e7dbcfab3f7bf0e6dc2b6e6254d976fe8fdee8e7c859403794cc19ef422b8efe8cf2c1a6df28f684bbf0f16e10bc1a7569065addf0549f71f5a7e60e0e58ab611d906b9d8fe9ed34d5d6658bf08bcaa834942d25ed92af5f9d028552a5f8fcebc1fdd7d1403d7747d2f8ae24ea6f35f5da6fbb19ed947c5e4567326092c36979023f863daa825d65b17f22f84b2e4a192c0b568d15bfeeb3fe7be77ff878ccaddbea4909b0f08adcf216dfec1b7896d5798dbca3b601ed317e4a3f819eca3794dc285f⟩
private def x95 : Box := ⟨(74,⟨[127,1471,3967,8191,9343],[3,1],1180646845663006612719,71,9344⟩),unpack2331 183 0xa9bf51493218d52a1a6ac24bf96f90fc6aad07caabf1b583c97e9b926524c6fdad302e76c0476fec1c2b1a41b4ee3fdd1ffe3ffc2d31b532649e1127e63e549003f0bf25c7cfe10af9c672670373d7c87260ab18e343ba0d573963eddfc6effdd1ffcb48b745efdfbb1fbef1bbffc7dfe633db7fc696d4777ff8fff98c578f43fb60891e2b229f31f7a3f8e70da5812c24ad2e305aaa8a7877fa3dbbf3a80637d2b067f43b7eb425ade53db2d009dcb69c5e75459ed031b68152a8a5b092b3e196357fb72f687955d1fbd2f3a3f7362e78214d768411ddf7f8f7cf89aecbbbbc5dde747dfb778c2c3bc2f3d1e7d61dfff32b721b04ec8e0de6df9dc9e0dceade624daa03302652d07482ac677e639694324d498baa2e67a8ba459e580d2f2dc04a35485c9d8325bc0a740675a536a5e05aaa4bc902492e0c9f649c22f3708b7368256eb03ebe7950aab52416bedbfedbc36aab5b251f3976ab2d836b55436caa50f30dfb559143ea6a8db5a926efb52a9bab2c85a90cb0bb45fbc06e18eeba65681dfc22769fbc3a60967d7aa4db4dac9b9784d83f56909b5fb6acabe5bbf96ef73ef5ad5f413407b55c36adf39ef67defd70aa932833954ceab84a6fa90a128fbb675e61a1ca6b5385204db2aeb9cb6c86cf2aa6fa8aa29c2556993da9287f0bc255d769545fe9a75ca6d7d6dfd370a7584d45db03⟩
private def x96 : Box := ⟨(74,⟨[73,127,1471,3967,16381],[3,1],18448455237237092619,65,16382⟩),unpack2331 162 0xb556a2926402776c523ca2f035c3aeb5965836b04a545f8c57d27957a38cf06febf0d649f96ced747774865355fed87cf0dfef96ad0befe7701fedb73ede6df1a579958f9c3cc3cb79775f6278bbfaf67e1aa7da84f1689dffa113b7aec8bafec147c1574f9c3ab6a2d596a08f6c3f540c3bbfa4dc48de6e23559c6c387abea5abbc2576f1abea5a0fe1ff4d6a750da37e1b06e3da65405513ad5341b294f5c7d3f85bae583319a516140adc298450ac6b9ca8bd5d1b4afa0832d96f453d757b15d414f7d0d7a7a552aea833a3f6f63ec5f18f83fc28ff1bfdac2d0a19fb652faad92809f96d60fb703bf1ba2ff02ff1b8c7ff963f87297c38766345753dd629e7ba7cf7fbc6f02f9d1bd0526dbdc8aebbd057ae3f705df10aef1ef8fb99440aeca9b853bf435f81d94e97f8a35979e3cd7f13717f626bed20afcf7aec2b131eb8fc356e449c716ddf249bafbbde0b8f7bc7f1a31f9f9afffb3bf0a8bd45ba9b9c61cfa77c348a6e8ae3fe317a79accdbf7f3d593703a58fe75e2a941f82defd896ba2bc6616e5c06e5e035210b69a6d6d670fe5da69bb699616f5096d395832adb8daa4ae858d92cf9dfe7bf60cd160e55bcf653070b1f70b4770b4afdb2c2ac97fb43f09aa8912e075b50cebf553447d56a4803⟩
private def x97 : Box := ⟨(75,⟨[73,1471,3967,6857],[1],2252092689551667,52,6858⟩),unpack2331 277 0x2035486699ce4f104b393304c9a02ab6046d98be2c7119c4077d84d406aae02d21265234c3b4d5b36c369d4b0437b4eecb702fe9ec61da6b3426cabe756f2b22196dad094489b1abcb10f11d9ec5a68eca302a9e9c824332f5686a48996d48f39e347da6de07fc951dd5bc0e5e748e623608a09e51f9d8a288730dd5328c270fcf17cd8c745e5b1864914139aafada4a2d75c5bc1a58d13e78f03b7c5bf025f8021cabaed650939f5827db33b19d54391fddd5b077f46104b7caee3ffddeff1f85d19966d771db68712460f0921b3638db19c3f2d94d900c1bea4bf3e9b4d576c2d85c08d2d509a56b1b0fe5bcb5b3c0f5da4be115813f030e35ad986b721b1dcddee89ff8b79b46ec42dfd1b6179f93c5397053f0dd00f8a16bf8a1cc4f5fa3bf8b71ee6a24fe3f0fe2818f6f1edfdce3f90ff1361ddd9f636ee6b506797c76f8f3b07256b8fce851ee1afc2bc73efee27ded2d7c7f4420d2b9018d97987db80e8f70d7e1cfc4f6818d9b552649b693fce9ffb6c0efec63bf8dbfc83efcacdf1e7b5c68be65fcece76308d3b4a1aad701dab80a0c7c44eab9e6b8d092b243b818bbb7fb3cd33db2fb1fe8d9e15ffc42fcc7f1efbf01f1fcdff82a018ff7c031ef7f7b1fdef3c612d0941c693adce1b8ab1b8d96ad5499873f46ebfa1ddbbe43fb179c06efd17ec6e8347415e3c133b602b8fb8d7f89bf8ce552b0c2b537fc07db9579dd3df87377ceff769ddba3e71f9e372ec12ab52c3534905cd28495834e31aa94a18cab8d95a5a0f95e74a2b774a2f3cc3f3323354a1c83ae7ad86cb57963ba780e7ac8f38ddf76678f8ee6538b95b970ccb90b7c98bac33c514594e153648a0d565afa871befca55eaea345da4a272ab90f⟩
private def x98 : Box := ⟨(75,⟨[73,127,1471,3967,8191],[3,1],9224790723900190809,64,8192⟩),unpack2331 278 0x7b2ad34a94912033b9484620c858a6590db2f1b5f9d470ffe3ddbfbbf67f15877ef8b8b68a7f0a1d568c50bb515092ef2fc8fc958bcec6bcddf037e47f89f7e17c7191f92b9f6f36bb8d75be24c0d4da31ddce5f5cb5d4b6ceefe3ddbf74057eff1a2ba17758841cf6e7758ffcdc8fdbab6655e8aa53a9efa65ad4b9c7c5c7cdfdd44d35ed639f3c00710280a954ac7f175e3176f7e20fd176f3c6d995ba9efb4fc051bcebe88d774e462fd335e1023fb1bdef3b6dc6efff8b038eecc25cd5fdc22dd4b3c22dd5e95b41c9216fb70bb731f38f9bdda1ed87b61cc325f8d18fce1daef92a2f22369574552b1f699497d927e5fcbf97f6da7d650ff83d0ffb6eb0671b0bece3624edbb52908e5090e5090c027768245f0635798d6c831bced91ee6914e28aef7f2570b15d1867e5a9c5eda63e056f1a9fc8c03695020275cc909705781cd3bf4bcdfc6f1d1f193a6fb7b62a94fe19cb615ff1323fa67e17e1b0eef199edd7c3e7e231fe5bc378fe2e0fe5da02438dcb8c3ddbddce579efddc7b6ff29af8d9eee3f3b7851ebbb9c22dd48eeb20e3f3abdc7ef1edc0b2c6a8254fe1d057d33eea28df89edfef9fabcf706e41cbdf9df0371bafd2a73c14e0a7a286a6fee79d78d71eea5be2bcff3f9f7b177cdb7c8604ddf01dd8f7d14cfdeffe221f47e96fefbbc6f722615e8fa29f6959b70f39db7f1dca39e44ee73dba066154b13f934d671fd7a5ff195fe1d9ff0e2b9e44ee9fb3ce85e6933403fb4887f0a21c6dd25b61c5ebabb6cc9dcb06d9eb83fed9b4d82e9addf7ff0e73cca8fe7579c767a13dd0ff65b1bb10aa37296958521b4a4cb2dcb79d7d88c1f56a596b8bc7f9afff69c66c0e74f60e422dba45e916d519cd815e7b7019db8acd7f9f96ef77ee26767b09b06d6f21be69fde1bfc7e75763b49cab94e80da25b2c726c0fea0c8ee132cf5840171ea1fec0b47c455a70b71c2dea084d925928060ead711b534947e6d6fa0da89324d972a6c8bf4d6830ba9a43⟩
private def x99 : Box := ⟨(75,⟨[73,127,1471,3967,6143],[3],2306103830094773619,62,6144⟩),unpack2331 262 0x326c5234da5318f1b2778757b4f8407fc002fbde8d336da8f77bf1cfb1ba7c3abdff71efae3f0218ffe1c0d5d5f70ebfdd9efbdf36b4ee38d8b9167e07d556bc6e8f1a50c6dbc6db177fcd0ca4a5c60dd67bebdee8bc42bb8bdedbd5395d828f7f1fa8177c679ee7c02750a4b840a669dedc35fc376c1c93ae10d239e7773dffe40b3db43198359316b77b40fc26310c5f7da7bcf26c630c5991e71f90f02d87b63bede9d8bbcb06eefa5b68656877e81fb1701bb803c6043891057fe360933db42cb4b6a6b7579c88a853bef96d27cfd78a7bf87c53dfa318be70ca5b93a28b85f2efc2ba345f78dd5c401bc745dd77f41e9d614f83926749b08e70ecafb7a398647fec4f050552bf370e7f0d4499abaad5be6dbac7f077dbd91ac12c13c60e4e3ddf84d3afbffef1a4fa29cecefcda1584578f9a3f7513fdd4f7ff30b7dcd3dd747e77780b276382cbf97dee8f77be3ddb85addfe3ef10cac19f25fe291dd9dd1fef7f885f25f9c63da91eefff1ff99577b96fdaee7d7b366bee66bfaec66f95ab4f3ec15d19eec7e9b76320dd058bc65af5596658679dec30a3b8314bd154ab80f25463f8dcbbcf7ceffcad2d7c39778dd7ff9ef706fa23e75ebbd2f17417e0fbabdf61f473ef7e8cfba3f191f766c17bbe05ed843e2f69f1a49ff873f0ebc57b4c3f8fff2f8bd719cf3bf1aed9ebfb8bd02cd5d9e4d0d5f2ea53df4ccf6e953ef8bd4c5115e1d859abbdfcebc7f8f859e573ebb07dac6f0f0ee0a3162b78119cd5df07f8bf419e6ba7e5f1587501bca93ef46bfea6c25e2b617ef065d7e0aff5ef056d3dacd7f7dbb48e7effe0aae0a63f6ddee0ced1e76871bb5d6783fdb8e35f9dc15c22e7db4c2ada4a0bbe215d7b8f7c7dccb720af21957b0e31b9871e6bff06ccb816c3e787455eb1bc09d44552b17b2d75e617136d918fe90991c533ed7389ed1b82b8a9fce1f91108de56d456048777f5b91edc4fcfaed91f955df2a2f6c2fea062c35447cad4875e61f201b7ee27⟩
private def x100 : Box := ⟨(75,⟨[127,1471,3967,7883],[1],4504270862712927,53,7884⟩),unpack2331 169 0x12a06452487108f33cea2e7b490cfd1b7e3e1a9174702e8f7604f630ef6e76979c3cec5b66a09f4ed3556cc2b67bb7f3ad3413686d52096523ce6d4ddfb2da29f8d8c5d67eea7800fcef3fc51fe859fcbe708f83330a7f13fb4ea6bbbfff61c8d8291a6d4a5ac689096e93ff19bafecf4d1080ddff6c7ff9d910773d72ea2cf76f2d4f077bade19f8b9fb7b0532a9bf8de3be6a99c0b6e4bbb96d2aa4f1dd3fcb619bbfb1f7f857ca021aeeb7f8d786556642cf1633f9ed9cedf91b606371eec9f1e3e76cfadb368552caa09e2c70b35dc8e2fe71fcc5b2c040ed123072a64f9f27f89ec506c8499027f001ed3485bcb8241b4ea5816b5e438dc81d2aa419d948368c3bbf730de1c8a7f80c1e3ebcd8d6fab525d7cb096436b25d59c3ce1a8fdbb0cd00fab025c88d7f8e7951c5c54f9e5471715386036b06d92ed92c9b25fde3d767e5a5e5addd1e0b7ba3df67ca5837c0fe5ade43e5416d9f8d816e453d9ee453de709363ad7d0343d94a0879b7cf18d358454c04e5ac5a5211b9edb66db678b612fe1ed87e1e013b359110688f⟩
private def x101 : Box := ⟨(73,⟨[73,1471,7873,8191,24571],[3],1180680606301356172161,71,24572⟩),unpack2331 252 0x6f2ad632b0e60837358e6ace5d5c5955e710535cbe597b04bef8cff81bff137b8206ffd8707bcec6e7c86fbb8cd936167a2e2c55593985e3ebc3efe30947ee8bcef7f9b3e757f37ba2f0e8b24f3ddc1bf80f73dee8bed8f7baf01ffe3eeebe03ffcaee80aff83628bba2eebc45cf7707ffe8695cb482ae3edcda7b3a6bd76375ff1dd7ff9d03b2a7bf35ea6f122f01fc47bf9f453fb5f8bf19e69d778cf3ab6fcbddcd736ac069781da4b78eec83f41eb7029bc532f7cd601eef10fc7e6c003ebbc0dfdd25ff9f60004235504cd43ff8dd6315dd4f8aa57145597ba6814af54df8d0a28f8839c56a738edc75ebc51299cd434fc74fc33f08552b609f06cd49fca4193cd6ebee9c5e2f1a87e5f717beb5cf2d0ec1f7473e37ae9b3f0ef8bd4dbbf067e101bb5815697763307b4de22bbb4fa0f58270dc5162f5068dd072dff2906d04d775f71717c5e0896de791771e68b8ee8aeb8e6debb9a8b7516331fed032419fc5b36290ed6599414e7b72419fbb131ddf1cc1bbf131f8ddd3bfda64c328ff3b1f7b77349dbbf81628fced8096377f45f9c9bc777f183da1258feef17837da1d68ff2d63fc6c4bfbc391fff8a6bcdfe3dfe05ff94bf35a77fc6277fb126bba2de8501f694a22bdd8be83d704e26d59641baf20d569a75f771890cfc7a8eca76f504d8545771906f3788545769ca216dd18aee779b035fd36c1c871bbecfb26eb0bfd011dd701fb8f79ed3efe658d1776fe3f3ae5fcdafeebc45b8f7c5e767b9ec1d9c5d72fa6bae250f9c19f414f70715722f38b1bc293b08baa57b82418fcedfce7e7f7763e6fe57463d9cf9dbe19c8fb52df2fd8387ba5f38f9ba3c3487697d584d642b704cdb957bae340e7612c6ebf43ffe2277ef826f6f294f6e9462ffaa1da2e24a1d0e3fc5e6f4d509ace4c1f9c1aa92ced3dddd14656169ddda7ba12394d19d90ca68eca86d2b1df06da215c57b985813145c5ffba9aa6d0cf26deacd6ee9bb18dc745c54f75354f3d632436bceb0a7a072d6a697cf651bca4269b5f24ef942e84d3aca17196d8785a758348d960eb7da1f0685⟩
private def x102 : Box := ⟨(65,⟨[127,1471,9343,16381,49141,4194271,8126431,16777183],[3],5575186653326681161955231212922297732189787,143,16777184⟩),unpack2331 232 0x64195360cf3e2fe9089079895b42caad785618df053095f9b04deebf4e6c33c13afd017fd8b8054db8d7bd4da83e71e317c82153577ea51717533dba1ee9ef373dce552a2af41606e11b56d5af3577e20a2f175026da7dc7bc15bcf8efdc46e38bfb8a7bbe7d14fe1c1c3ecaedf067f88a3ddfa2747fb35be79cf26ebf3b1b3fc4411f753f79d4da21f8d23fa61d964b550d7da425832ca17d4acf2b6a42125beb1265483850ca90f9c27e6ffcbd9fbe00cc837d00fd4d92689fc6d44dfe3763ff26cff04ff90bfc2097f8f7f8cf7f6c931cff212419fcd7e9c04e3f8a9dff2d2419ff24dfe7b1ff9d8ff0c45f99b3f97b81a134a18d3fb47ade1226de1227fe49b0fe42ff68272f5063f43db1efe18767f2fb64255ff6b2d7f95c1f47f90bd4de531fc26cafb4bbda555f84fd309e136df84d9ef5353e5650ecd526c3ce40d2f359386f9afd3811365f1a256cb2a4fddc69ce0af69ef29957a8ff63e35a97579ca832dff59343ced04b6fed04b09c3cdeb721f2d9afb9d59069608d377c539fbdb87ce7d5f36bf6ef8fa2e785287b56b5edcb3afcc2d2619ff322198fda60d41cb7c896a6c3fbc6197cdfcbded97b0cdafb6cedda5ab542e4aa760cff1eedf52d5c984e15bced690b3ac303795385613864c850ec1257609f55e129b55c25367bbcee38b7a3fd4feee33b737f770560d9abb49755f72d0657de3f83cb0e27f17c678abd75c28fdc67f3785bc7ef85a9a09fdacb2bf856a5a88ff520c0eff8f7e0d7beacb297f8f74294b6fd0a52c2742c0cabe3e77ced25d57ed25ab7ed32bf20e35ec3c657b4b39781dbf5281e557d305a945b9d84d3f38f9bd3f169fc063e367e33cb3f800855926c27ceff9dede77fcef42d5651667def3c79e3cf1b4126dae4d2ee12aeff37bf5940ea54d2e1e502ec24d77f40dd185ac6afbdc5fa65a4b06ef92b40df4fb9aff679af79d2db641225b484d08fbf697b83652f⟩
private def x103 : Box := ⟨(66,⟨[127,1471,9343,16381,49141,524287,4194271,8126431],[3],174224593301073588239338052575893861986043,138,8126432⟩),unpack2331 193 0x12adbea5824cf17c2fd11c1977e256d390608d33f6120fab1bf7bdb03e8c56ea13e69d9f6cd7f8b1ef9ae2f618d0f4a2efb7b5117b7ab7e0d690d5f1774fc738fcedee7fb6490e7681cd91fcebd95c1b2cc9066377ef3429eef131fe3706ff02fe2ee6853eef13429fee8307fcd8fff639b0cffc182e954a984a860c1fe4e9aeaf840eff1edefb44d86774f5f62847fc0bfab5f1ac1fe1c1a485ed5a1413fd8d885f554b3794c26df5e43410fb598fdd29959623473f9bfe2b7b13a09fcef6c86fcfd5e7689fefb584ef2af0123794856a5499560ee1ea8df954ae2e012882ce0e9d14cad0e75dd8ff458deee8bfc7bb43c920cbbfbe4e067cf6920cfcf9404fead0794bb55378592619f6e17aa68507ee5af6a5cf6139660d683b534b429446ee500adf2f79db7f36afced7b972a03d950c6942fb4d208b3ef52e25b2feb15e1e15acb07e418fded9044fc32ffd5e6527cad51a587321cbbe7defabc26faa87290b29280969e5ff02e5ed3d71eee2fc04ffc7c67edbff379ebf0a1df17811bcab6110a147354af3293e54242927f2c4b7b6d0419a7f2c9fc22b6fcabdb9bff1eff02dbe6ffe42fd0e55aca499a7e12fa5ed37b439be5b0df9f7cfb791beb03fc7effe9b24892efe67812efccc1ff3a20484bed92809bde1c277f8728c13fe3de6a0b5f6737cc7f09a01dfe42dbe617fe05ff81769d557cf2fa0ef0ec24dfc0b6fe0587da3dda72af6967952f0ad4a0e769cb7da72afb4a1ca96a960c87fcb1ff8cff895ab834c1926ef89aef8bca21e36fce8fcfb6c1edaa37b41a7b0060d2d5806ab6584e5f32feee951fc7bf7415009d0c46bbd4b2d81d4dc7ed67268779afecf9afe95e70bf9c2f736b528779c2fcd7b8ae7decf933d⟩
private def x104 : Box := ⟨(65,⟨[127,9343,16381,131071,524287,6290047,8126431,12050431],[3],5708991453048549441236579032714603372272301041,153,12050432⟩),unpack2331 276 0x19837d60d13b648304799fb0907f1bf7af5e2e08c7ddd511f70576fdd1f9dd1fe33f357f8cffe268737bf3b895c1bcc8867c7fb34290fc6937fe6c774aa57bd626c338fde57fba6babf6a07420b94cadea27412887e6f9df8dffe7e5b7bf3f7465bfd7cf85dbf7d5871f7f2d02399fb0765fb428661f88b9f74e8a5b9ef7cfc88663fe7413fe75ff707d10f564291bcafaab2f09a1433cbd84fdae33dabc06fad06de79f2dfe78e66687ce17b6597c6fcb1ffbf8dfbd3bf08f8628bdd34296f3bde2ebe741394dac04b877bca39ab07b8df213b7cbdf36573f57f52acb588569a50f9a8274fc2375683f3bdf9defcf26fcef655975c3cb5794de54837d42867f66ae95f36bdcd7bcedffe1d107ed4a1f825c0e57ec7ee26f9b55d73f0a50afc1367b2b8d242852cd5c1a5a8324cfd934432adacb4803f94c7fe14de521caca4b0a7fe1d9ff09bff1eff8f7f8956fc909cfb8147865d15f00a5bab8cfbf8da4c85fae49fbf80fb85a4b0479f06928234e365fa08324eafc12deb82c28954a617bd60c1c7fe2bc86d3097e15b549214fed84dfed84dfdb1ef90da6920cfed84dc983faa7f846c2478aba6fcbded95fdb2ffe3dfef681fea50459c3f52c842cda0f84d90479ca6d215a18b21fa6f1fb3f9b21dc20a7fc88661de19696855afe7df7386b864dfa9aa10b201ce56f22df94aef7b12d1f7ee9c04ff9e447ee2a011fb8a8007f94bfceb0ff92419ff926190c9bfacc7fe8fb4b7d1fb4e02613b56a52d877cfdffe05ffc26c3fe13bf0e09f8704ffb83e8876bca791c36bee0d2cc7c00003e1553795092639ff84dffc26fc83558ecff1eff8f6d03ab7da0216a7eda053e57ea52809bd66b70296fb35ba572da74b955697be6dc7fec5f18ac2e552b019df1cdd15f17b7ffc0e87ca65713a09c62fbd16a9aff06c3e02039796b8fdc1bfc13f54bc920cdee0b9a31ffef063bbe32b1e2fea8f20d7d9b7bfe5e0d56ad165df137cb5fdb021d0f69a4efc4ab7eb85c0ebcd5c294de5442abea027ed021dfc6dda16beb2b87b4d2b7cbded81b8796beadb02267b2aada5a43950a4996e1d079add4ffba2129ed6a1432efc62e7809745e09bc7fd1e090e6da517b8bfa576e02bab29b2c85bf96cfbed9decbe3573794841c970a1433f8da4c1f2f7eb85c696d7f815e5c5c5eaa39b4b7f30bf9b5513⟩
private def x105 : Box := ⟨(66,⟨[127,1471,9343,16381,131071,524287,6290047,8126431],[3],696898428565286687925021748775888726354481,140,8126432⟩),unpack2331 286 0x976a1bca6c1a2715c38aa5617e76e3eefc4af35b813bf1f4529f0b5c3ed4b6f88bb7c9214fcfb1e3fb8c1f75fa26bfe5ffcbde2aeb7a23473cd6ecf9add2be7ae86b7cbc027720df5c2c1a2735deba2e6bf72de34ad21ca853c9bcae6d34a1113fe37ff37b3ecf1bcab5e52bf8792f23fc15c1bceb00ff84dff2fdae583bfe6ffe25b96daa1093fc5896e1b6d7f3dc3b615c3db1f79735ffca5ff0eca17323d94d2a599961576f2fb90faf6f0eceae42d4a0a7878261cbc013ff963b55cbade17da104ff5cd4cfd9eefa19c7af1c5fc5e0dfe583ff09d9afcff1a55f6fcbe0cf77fde7ef5bf04ff8cfe3071ffe33fe255be02109f9ebb3f3d762fe6eefc02f812af83495ac122678bf5e3c951a29aa5e32175fef8bd45b0bc5808fbb057bafec183f0ecacd3b0d8f77d35cfda10738057ae6129d3a09cd69f88fb992abe1813fe09221ff0ecf01a5fdaa1e27c876c27e3984fef00ff7f9ab86eafd5a079f8e7f1b7f6812c1927cd5c37e6ae044db5ea8d126da0ea90469ff20493faa15b2832cf8f469fa3caa9e3f60ffbfc7bfc0b0000ed7d1bca90d05b9556b84ee19cfde00d97ef9f7836f817fe058784d57250869e503683bf96fe85bcba8a5b3ebf3ef67ef076ccbc8f9defcf8fcfe161f9bd9dbbdf9f63f6e3ef0b779db7b8753411a66f2b6e5250d3b73c796f7a377cfcf0bff84efab9b4a0e5b9fb1e6df26c30fc3b03fc3b3ff28813ed499fd7b619fc4fe3fc13f6c04827f0bff02ffc0bfea1d4d2459e16df66dd7ab0b564edbd3f7bcbe1d9e56c24c53f3ec79dbec7ff963ffcb1e6a6961cfc72f8f7b4d2e3f78ff89b993415f24d059e12dd7fe3de7d49a0fdb5a0ea9d7e530693148724d7dff963d92655a0ea928096979fa136f0b81575e7b697355af7e23dfa9fcaaefbe26f88f7eefff22577c66efbe0128f96dddf8a63f4b7efed02a897c60ddb52160570ed25a56f37bda06a878d2beada05abd97162f5a8e5a557e43bf9afd9f985fcb556a1de6aeb9f357595e5b2bf3545b8ae2b0ebd61be3c5f9a84fc83ea60c93da55f5832cb73df61f879dff1a7f2bfc692bfc6bff8f7c0943bf3ce9be79d96f96bfdd7e82a1e4b13f609bfda5fe15489e41beb822ccb8b1caed0aa2cf21dfe42fe5aac4bcb4aff2d289f2ddfc86a6139373bd872d357⟩
private def x106 : Box := ⟨(67,⟨[127,1471,9343,16381,49141,253951,524287,4194271],[3],5444519210635140913270307443661408328603,133,4194272⟩),unpack2331 240 0x32c6f2a58544dbcb8966d07689fbaf19ede5f03d95c1bcf398567f2afdb1e849bc5971ef35f697bfab8ff986ff957f68f7537015ede6fdb95ea86d167ebae33e76ab2b797e5e35f0e4b824ccbd5426120a11eca4395f590859cdae11bcaaad2c69978dab41bb8fe510ed21d0b737ef3e17f385fb04a65473fcc9bfe6d44196ff1ab0c87db2767ca192809fcb84dff817faa194609cede787f2176caab410eff2161fe05ff817fb567eff2ac7ff9213f94184bf2b09ff67bfc93de41a58324ffbffb3d42abfa8cb3f1cff37b3db12879d28f76a1a5e74a3eeed46192b58324f960877fdffd84e5da07c8ffba21fdbaffca5ff250136f9bea6f2bdbcdeff1efdd0579b702390f8d12c7e6c7fe51fc7bf90bf81544bf8f7ee82a1fb47bc5e203eb7e3d87b4c7f6f36bf3d7e3fa6a21ff74436f3d7ddc4bc7e6a8fed1effbfebbc62bb1c3c3bbdbe8a51fe5effdd1fcc2f9fe7fdd1fe42f35ed161da52fb7718aee30f8f87443ff81cf5888004ee2b177178b8bd0dcd7f383ffc85dbcb58324f36a90a149387258324cfb550a09f20df21bc2a8f657d6683fe8355a4893f8613bfc30ecf93541920cb7f363fed963fc31efc31eb52657d1bcaca41967fa6ab90879a1cab5cda4cb2dc38f7aa7fa69214f681bd6f0c7bc838aff95c3ed084dff3b1cf5e6e08cedbf3f5638bf3f0e037ca584ffa08dd83fcc9bfe5ff97be1c3b3f2f5a6f2a5f595499a50beae4a027f570ece5a98324852df9d8ffe742090f872c7fe5ca204fd5c7bf571ee7ea55404ff9bff2ffe5ef9b69552c03d956d06daa7d65e47fa0b555a48b3fbc184eff20c3b3ea69064853fe6c76f84d8fff2c7ff963fc831efc831eedf529544f20499484c6f2b24c53fcb09bfe584dff8172b5e37aedf2f6cd7f4367b693b15e0128e192897cb693757d6484eaa1703e9fbe617ee76aba0b4d7e2b4d7f49b872512f369b3f90bfc0bde70898716395db96b0a09b73841851487147295e6484db5f9b4d7e83672bd⟩
private def x107 : Box := ⟨(67,⟨[9343,16381,49141,131071,253951,524287,5978143],[3],5444519597982289814278222746320581505637,133,5978144⟩),unpack2331 166 0x302ab78fed2e4696d59200ee5fa96ba9276fb902797fb983565b993eeab5a90ee1ca53fec7e7b737c7eddcf6f2160859535d4539fbfc277fcdf9fabcfbd84ab944ea6f971d1b7e05c395bfb8fe7b6d05521073f80de4478add2df6e1361fe05cfd9effcb1e1cad3793f783fdffefb50d4d38e13f8409ffeb73df960efbcf5fc6955f9eea3cf7fce17092fe6d0f4821255713e7a7e6879e16d287a233fbf1bc4f3e49f2c78dcf873f3c37f0da97542567ee65c1ef3ef904f6abf75c6612b72b872b4afdda2c538bae99072b306fbcc1bdf183b5168677a13431f721b5ff1a584dd789bea1a9a71d8396d61250e78f6cc3e47f217fc8587f9b1c03fabfcbd3dbbe3eeea8b61a9d4528fe617cb21c7ed0cf238dd95ed0c851487f3b1c3f9d8f9b77e195b70ff7846fab08d96d09f75c661b72bb42b3df53616e79cf7a23fe05f55a02bed9456c1ffef6e5f9fe7fe5ee7deffbda07ef681efd0ed8fb2eac6b939702bfc3be33f8f7c695f372c0f330b78d9613cbba2897fca7ff7dffbbbf05ed46979e11b76f097fe05e1ab1a4fbed2aae1cb37d8ac5c0a5ff1a7fde7f573b6f7865af3b52d24f986dbb70cde3ec2ae9a859483edb8419f544065b557e1dfaf209⟩
private def x108 : Box := ⟨(68,⟨[127,1471,9343,16381,49141,131071,253951,524287],[3],170141265897496502882921124302207571003,128,524288⟩),unpack2331 200 0x34a413e57d611137ac3be2a95c68a73da41dfe79ff7fcd5fe1d2cefc62c7fe0dfe22fdd84eff5d6f623073c6ef7ff89bf8bc1bffa37fe08aa5627033fba0a9afcfc6ee7c6ee2fe483bf76037f2af7719ff2825f69bfee82bfb5943b00a740677609ab0479e1c15f63e35dd6f77fcd70de2caa57063f35f68c7f9b3f78af67bea3fbbc4afc2275e85f6f949dc787ffc4bf90b47fc937fd9ebb7fbbc15eef0577bba8f91ffecf5d2de113af437f4f5ddfeee3e2bdb80fd009de1df5ee2f0efb8be1c0a1bd145ea3ffc7bb04e160c93f1beb0659f877bffba37ffb09ff67bf8fb17f34bf805e12d1bca8524a178d2c21667daa850cbbf18bfb52f8652fc325013f01b0459b5aa60ea29e0dcc7c0001a85f5b590849ff297fc183ed55684a927fe13bfe58767c82d930ccffb1c3fc26ffc7bfe3dfb4576da9fd9cd52e107200000df95db2e62577c5e516cad67d09ff2f7f1bc0e5aae1fa96f5807e36937e5efe0570f8bd0d9ed12f178cdbf34a3ef70251ed2ad83f8dbff2ffeb8169fbf80fbe12d74197870230951e09f69543bf8dbff1efc0bdfc0af2f0ecafc6fac28271bbee2e2ef81417f8de3ff1beb60cbc38154784b5b5fe0579787657e37d44fc6042dae5e35513e301bca961473c3bee57c6e10614532e1dcafaa2136d7f24cfb2e377bc3bef1209d821ecaaafdbbe616f6068b985fb68344561575e823dd63bfdb94eb443fa7b706ffa48ff9b1fc57a458041ff15e3dfc11f1f7dbe418504ffbdede52877e11876f5a3fe6c7e61f5fe702296f9bdedce5013f502c9f2aac21270efb7b2b2a858f65741fd0ede309505fb6625db10b6be196a1d0f1cafe057ed88513e4d86f2bd7c9b0de561413877ee576ccb4b6c3d95289e3065bd9095b12ba3f1209c095b13⟩
private def x109 : Box := ⟨(68,⟨[127,1471,9343,16381,49141,131071,507901],[3],649037381850478819522800499024719,110,507902⟩),unpack2331 158 0x5a09f2a1eca7434deba82c3e8a71bb3e3761ff28aff1dfc67fca09fc3bffcea72e135a733c8769caebc4f6f3ac834909d0b2887f37f690b8fdfcdbe2e7e17dd89bb4087e4a1ed15dde34e3c2fdc1f97e778d2e8e358fe0871e371700af4d972a0fec39260efee8a47bb4fcb5f95f857e35fcdaae5aad06399e7f0b69a41167e6a613f0c64ff19ad613bef3df97357fa972a59e77b9ef6d6135f834bdf3595f84856a6f7b554ad04dbf2ac4567abb3b4253f64ec1f1d1e2a0a760f8e8f1505f6913bdc319fddb19fc30576ce394b75ed2c9dbc2fdd19c3685e6d869aef7c0b6f2afda5ff2417b4f20bf3fa6957e5b0f8d2ea86a6949b7cacf9fc76cdbfada796b966b8221394397859d853c7e7ed9b8679775c4fbae1e3f986cb03af805da65c2c24b6814ffd9eba9bbc4dcf5da6ee39e2ef8aa55e81769c2fae3f696a4e659ffd14fe6ffe0af0926732cfdd01dd15e21ff9bff82b9afec23dda7e5afdc1f1a1e5a8f1f167fcbdf1aadb2e5af321bb0935dabe81aa0f56375f03a97069bc3b4bc3c02bc0be0283f24d7e376f67c27d549e1e37b3f805ea9c26fae3f9285e1ce57f962f9deb50b551f7db1e⟩
private def x110 : Box := ⟨(69,⟨[127,1471,9343,16381,49141,131071,253951],[3],324519329866078126833053507529669,109,253952⟩),unpack2331 306 0xb4d3fa0724ce1df8aa55a847e1d7b7fdb15fcbbe6b9ff160aa17b59552cbe1628a808e42c9fe3e2413f9aadf25e231f767b4d7d6f029d14f9bc06129d3e2997fad08fc6f089670689e1bf173da97f86c8fbaa3f93645ef6bd4b5ae64e82fdd7f445927f895fe44bfdffda97d5cb5f9b4a94f2544f867e2b1623473fe0affa6a0a3c13f34e9bf97ff34a3ed7e0ffda0094fb5f954ac8e53a02f60ca43b8ac5d55e8932197401af073e8a73eae72c2bcf68518fced3f7ce805ef4d90fa8db50b5ce56a92843aa2f7e5de2f10ffcbe47e4afc6bc11edbbccaf80d7e6bb8c0e05b6f7510a7be7d15e9d419f0432a1572ec5df5ec3c570ef378add61ec93eaca57e72f3f7f159acfcf740c55d7084cd75de6d56ef8bd9c705763f9ef44790bbe51fe5df8cddb37f876371bbebda7c3a1fdd61099bf257e6ff6cdfeec15047c24de7c3b4fe26f4519709687d7c747edecc013a033b69a52af8e3b2af43bee87a8aba8287a2ccd62ef0d7e3833e567ebc54d6e5db4c21dff15b7e6f6f7ac4b7f00a2a6b75e86f35bb9fd35bb4bbc69c7d320ede6d3d7fcf367f94bfc13f3ee8c7f9e2b11edebe0e735bb9e6b743e7bb75fcde1946df2f877de33f8aff9e7f82be5e09f88d7efe3f0a7cacfdfff5c53dfa1ff3cff1713bb15c73e6ce762b8ff1c5ff0cd7df2d777633714f7ed39b3bede3573981969f158bb66bee898d7dd9bf6b6af35fed23eea7e514f357022bc5fe8a5bcef747722efaf748ddf184acbcd51413909f1574d9afefff7078a7be99f9df3c3cb0bdd2ffcdffc1595521ef255307e3a0f40bef3a80f37232a60cb15caa8c1f5afc456ed9a81d95147aba1f8a358b7a24ef66bf66ffee8f3e17bbc53ee3996fd7faef065e763cbdbfe73f70f14d4166fc535f83cfd5e37d5877df9e6cb7bdcf85bbf1409fdf0ebf3c11ae2bcb2db3af15bb8a7171d213fce37df84e5d7fba037f2277a82358b7a9a7afaee0caa29d8cccb1477f0cf1befc27a5f1e20fc93f7c53587e6b8af0777e1653fdf36e26dfef9fabcb77be6aea34fbdcd62dea7ecd5d469f7be29ad305358af53e69c41bd14ec665c6bc3800e5b9ebf9deed3bde07a23b7f110f145634cd62ef19e6bf51df8a4a70f9fbdd4ddde25c23147a7641f145474cd62f4f81f2f735f46e3f20ba076511cafaf73fadbd99e4782ed36e34095b29f60cba2a6b17ff35fbf74f7851dd9f1fe719ecec7bb38c1fe3a228f5e6c9d1af9e53a9af⟩
private def x111 : Box := ⟨(74,⟨[31,127,1471,6143,8191,9343],[3],18892036027236647196027,75,9344⟩),unpack2331 272 0xdab645bcca2d69082afa916b52b058cd2e35f3d412dc2ba1e48e569b2af244a8fa599afffda3bb66ab7973839a726bba6b1cee0ccffd24da1d4db1f9acfa7d3cda5f87ff56a399678dab6f891cb07f2b23e43fb4dff53a0afc9a1da2c14a2f467cd5d18499fc2ffc4b7f01c23c5629fefe228dfaeef8fff1443ff137c6d747f301e51d8af28cfec5f823d37fd0bbcd6e9acb3f2b3bf62df70637dbabfe8fe3e2fa163cffcd7e0dc2753b47f989f4f3f1f8fc87e1397d9d1bd6db980edd4111cafec5318bb6013b69e414b746bfb31f3d2dd3094639dcac2f58954a9c0c94ca2f95de5a951053c19e28ae32bcfab1458b7a792942aca9371093e541927e80ac5ea308b177a5708b16f6561397d696d3deb67bdcf7adeee747e07d4832d6b2d92f70cb7bc562e3a4d47656f3a5f358a773d418d67e22be6c4577326840490dbeb8e12debe5bdf96c2fe7c370a520849e12defcb7bedfbede5cad40a99093f5ddc658182370cbff316ad2c07524db3eeea2c154ac9b0b7909c2dcab855b652c1069677b69642d75f3e17b72edf7b4bcb5281eb23fbd2540dd3f089de8ed1470c6d2a2eb7afc8ff1fd74486777bd1bffddd01ff1fe51f5ef7407f8ff837f6b5ff94bff5c9404fd16829dd46afa695aabc3cbdb8557d495a5990f7b0f0bf949e577ac2efab64ff0d4b23fa4bdaadae8bc5e959f6df182d9478551eca884a0f54ca2d350dcf2c7f6bea16b5f2eb595597d96b2c2bf6b0dabff357cb3557c36ccb1fba9afec59e85d083d7f700834d7bd7440b16f7ec063d7d7632bb7818fcf8363f35eece6b7bf5ca2317fe2a8c775cd36e1d6e8feef28b7210eef6d884455d77b0119dbe55cdafa7514f6ca9ff257e5e9f763f9fb4b9edd86878dbf2b55e3b0bbaf5e9f853f856e815efa31f1be1e7bdc2ca0bbfb7975bf004b3f5602b17f86e37c3add115f7945e82db17a9b14c56ebbd89b14e7b5aebbd79fd1a29ffb70443b6e4697c597057c28fb6fe7b77361987c6a5ffce8a24f1ef3b7f0e4b7eec7c6709b41dea2e954a26fdb31ffe55dbe3d77e29845f8bcf7feec277c36aed873cbbf0541bf252629b4fd2f147f83511af72888a77ef18eec547de31f18bff18fcd7f9d3619fee8305c15c560298385b2f3b434479b6f1f17e2a940bd5973138c3632d6ab2164286754b3f5cd5287d6e8b08f5d472b7bba0a18dfeaa86f2a50f5035c1da5f292ff8e5c2b6af2f⟩
private def x112 : Box := ⟨(75,⟨[73,1471,6143,7873],[3],36037378161835443,56,7874⟩),unpack2331 300 0x1e825935d243368a50a415e8a6067f6bc51490c865a3c51c0cd7b706c3ce27c474f54c04fd4b04636ca291a6757d37565824c8dfac064e2f1fe6b77ff98cec930e793684e55370da52d42cc5997977e7560965d4b3f97bf81b6fcaedf35ff913f92fe17f316da875e58be59d30dd0daa77c02b9702ff085cd56b5cb4af9c7212e6d0343cc99981386315b2c086daa0689eddf4f3dfcd3c394755c2179f3b3bfbba237f4115093f3b7fa19cbdfe86338653fdd8cfda77dbcf3f9b8790df0d6fe1bfeefa4e85b4d15853f8d9214b84c119833f18b6e0621b4c6554215de2dfc048ef8ff1bbfeee27f80ef69a3f0bb02fa4bb6fd2326c429072779d9fa780e35b43968a2d90d7b474577433e1d7807ca60caf722c4c8eeb0fdb3e7256d7ed3f309ebe8b8752375e9c25bcfcb26de4bd14154a82a44ad14154a9362eb8530da2bcf769a2817747c63ef3fb75b9c6c2e5ec6fa9bca06542c84ad52a1a5de00e2edbf9de7e59066334e5e6dc321fdd8be7ff0baa0d218add179c78b1039bf8d1cfc47ff66867e28a3ba91453094e90247f2c8344bc9a403a6bf74d7ba3f7ff9cffe6ff1f9d16ecd417f8f7f8aff957fc7bfe0aff80cec7dd08362ef9bbb0be8bc5777f4a457174ce2fdc3f0a7e778438df41dfd015dd4b8122c4ce1d5efa6772289f6e6fbba8453ba800437b7d5a9f3cb15f18bda6ceb08bbb3b79df6e178dcf186d1db70b8d07211b6522d30f9dcee3e73d927cec73e75343ce5cf2f3b6efeb76e05fc477e59d7bbd403a5f04e8fcb2fd1ba7eec2235ef78a6ff38f9a01fc19fe3dff0a36c95f7859222954a874b2ee2195bd1f416ffe2e87dfc3a2fe31eefc7dbeee3d33f18f99fda0ff2962f1cac585faebdbfc2ae8fa6beebfa217fe1d6ffe40c27f7e78363f0d35fcfcf6ea6bfda52fda049067f7406fe42ffb3df3d77c1bfc28eebfa37fdd708fff94a3f7a723e1eebf402f855d8f83fa2c6f391feebc07ffca53f5075ffdd10f977e1a9fe874831feba9f7453bdba31fdb1d1febb3f0b6ff9ab145dd251b484d15072dca24309bbd11be1f565de5681dfe03b4c5ff86013ad5477a7cb45f6a342d3e5fe5fc376e5bacd64e73a71e2ca7db95c7aed7e3f8ddbdcff91393446ea9b30c1a51f1bb1c6ed⟩
private def x113 : Box := ⟨(75,⟨[31,73,1471,6143,6857],[],36036700037760911,56,6858⟩),unpack2331 256 0x1d3f9bb6a3bce1a85ac6e5e2e3f9703f21da4b36e77eeb808a19aa4d6bdd0afd0362fc77e6bf0c135fc41c570d9ea2395fa06a13f570dc2f8c59ec15ffcf3f9aade47dd4fde8a6792af58763fdeb3e1b92ec0b3f1b7f7b8cf60f7d0c6978ed9fcfcd5b792879e4457ba91158be99adda76cdf69ec0cb438adb21a7ced92cfb171951178c17163f4c9aee99f9aeec2b936eb1f565c6c81f7c6c82d7f2dbc7fcd4fd95ff1587f850dfd0ea2e5e86c5d7f628eebf62f3d762f6e408e7e79d9c7ba676996ff08afe19cd008f457456a0ab8335db3bedd6021f9b03edecf6df1583ac4b40563d85e96883ae58b2b4869796ad2eb8aeecbd1462ffd140ecac5ef5f07f35ef383ffc7dbffba228b21ed2cb5f2d5f519fbfc628c1cfdd896ffec4e0243f8c5bfffb353819f0d51a50331ddc370cb09fd1402ff188c7fd144b7b4ca90431bddd45ce2cb61eb7628b2a880afde6fe80bc18fe95ae0c3749b853f1b97c3391f6a5be5f6e5d16e14866a67d76f4e340f58685aa37caac8275f85a77db665c7e7b69b0f15cfb2b08c5f9a3f20ba345ccdcbc0ee28ffdbe118bf0c8fedebfe42e1d857f44ec68b8b1dd717cf65745c534eea6b2df82bd3d6085fcf6ca0f5f9d61607f14563e34539afc4e9abde4de7fadb3ef60d9703b15747eff163e17cd7e5a6bf519afa874563e2c62fc5cd7c411f9d0ae2fb7442b15d8d162e76dafc6ea4dde9eb4031eaeb0b91628afc0466bf13a6bee0a3c13cf8779a773367deba158a9b52d1c57a616fcf9d58d171552bc8261767a357369839e7546fcfa4f288e54c5058dc04d777f65b49079581bca1934fb5d1ae4e40f3720f60f2fb163807fe8289af80e5f85b9347ed2fab16bee5f2ea77070ca43c3280535ddf1af30abc2d37ff15faa41167fe680df697fab208fdfc3b38b9170f360abc7f1fb9f7b7a872cb1d95115bf8a7b419c328fe5efb7268ff1eb58fd3d3e8a61bae3b65ddb19b2ee71c38ee1c4df1bbbbe34c7f5c67ff1108dc8ba79e77c1f9855fc6dff7ae97f0cdfff5e851f8753f1ce43cb77442a0b35412d6de1eaefb948ddc83f41e87653b9bf4fb65⟩
private def x114 : Box := ⟨(75,⟨[31,73,127,1471,6143,6911],[],4612702860294974231,63,6912⟩),unpack2331 152 0x16e3e8ee708f1fdfdeefef803b775d4d6bb751788435f6a23f95f97175f37fc7a3bae5c3cfb862eb0a477599e7b9ad7b4e3e552b702cb8713fdaef7a3e6a06d94fe2e3e87eeb8cf35f4467eb1bff33fba3f967b07afeb817fdc28fc755e595e1db95a483cad641bc782fae82d94671b828d70f2ffe27f6e5f82caa5463ffce8b35fb16a13f8f6ec7ff16ff6e5dd9499e61e47dc67f1eef5d17a33772f2cbc73f8fea77bc19e7e7f9e396422785a567ba34fcab0fc6f3f95400720019d8ae7ceff834ba3f9cc273698aa502e14fb57891afd078dc78eca6f06b8355e5f860e157c7514f122f14dfceedc24bcbbfd12bc5f0679de7057c3308bb8c8dd7a7ceaff57fcbe3eea7fec28f347f024efbe18c77d0ae537877993db5ffcbc11f15eab3ab28856a872a18330ac53154a0547f6caa025ba9a05f54154add4d02fb3619e1c694a0e5bf812439458bf08fa31bbc37dc786bb45e3c33cfd2f1eea701318bffa68539afb8c18e2ffd3619e1f2503336f949067e387f343fe58fc57af9f4f827db9d6ef4589677f3e31f3b612619763fdbc60ea6e435653f92ac83eab23e82b159985aab4b3e756345c40ad1594ca0f0d2d041dc6779af5f467fe38d7b9c⟩
private def x115 : Box := ⟨(76,⟨[73,127,1471,3347],[1],35192437193217,46,3348⟩),unpack2331 269 0x6a826d5f2376d8c27ab585347d85f5d4d50ae3df650bcfc9e37af92823ba09f80af9869bcf2e13d7178f735ddec3b4edcf3bff3959a8ede5e11d139cba7b25dc5d7a1f9eb8f9bfc56e8e3e2c7fe6bff9cb452eabfdd62bb767a1fe60d69be3bec5de86784b8e404f1fc7a3d7ae3583e6b7b0e98d8313875031f6914e4d8009b9160621c3affc31bafc47de813a450cfc5e2a38d9cac0da16f8ecf2a38bcff82b89dde0cad214a994cf32b7d47239681bbe1c0bfbc3b3bf81d616a47e1fe2aba6917692c5ee348b0695520b4523c85b8c29d4f02b8823ddd783c3bef249cdf9ebf28b3fbba036d3de6be2fcfc290f35d27ef7014e8a71eea6a173e36cc3f6ea7a7cec7d78765698bbe3d69e1d1533bae337f351bcf664f85ede6b118bbcff8f883bbc3344328f5877cbbf11caba01414f6eedc5e5b8e79134c83fda0ddd29ebd3b1adee462ebf79fe9c7cfe192ede3f34e3f5d6fa2c4e84d92532ccf6ef365a1d63f3b7e1cf2b82a94efc1f3ced13d127c5d46f8ba91f7531f3ef9a7a28ff1e9feffcdffc28e79d7382a94efd8ffc68e795c249ddd8fd1f1329568639cf6a463c0f9a7f23fc71f6e7b160aa50bed9c6e3b398dadcb74fe5a128df7518bac279f4e1c8b9460934da64c6e15f1b941a7773e03d56640a839abb4b3ede7572d2dac42b5584b709b9eaefe937ee0a2f443b2bf4c255e82a952d27b2aa06b5c7b5c9a215f5bcc438c56dcc4369bc33602db205e6dbf9f1cecf5b0f5f942d79f33f1ed25f0fe1fc3fd4c8396d55b72fcbf97f2ed4847fb62ac2baecc844cd514fda6c60d3d60d969d83675694d52dc5f98e641ace8614a65f484d4514b72169a90258a43534e6af3a8291ab4a11933df5a7eebe8f7cf3b39eaefd0e4f7e77deebe8b91826067cdaf81f6e479b538bb329ac00c70037a8ad9dfca7fceb3fdc7bf7bf0ebe73989d535be185aa47c265f955c0f290ead6b54e6aeab16f1a5170e556416⟩
private def x116 : Box := ⟨(76,⟨[73,127,1471,3967],[3,1],1126210563288999,51,3968⟩),unpack2331 271 0xc8190972073a0b3b934b4a6699f56a91a7e5647cfd355818512e8fdfe684d6c3b03e630c7cee7ff4a2136502e966d0bbec663d82428c6ecffbdf603fdba320fd784f33b507dff3b299a11f9fea037b3482709099093ba36f69b78db76996d9b6d425b6ff45b42a9a7ae509d7256b5a6a83258795652804ed5e775b9a777e3d2ff1743f77cff36c31ffff306b451ad1747dfdff45e8d7b8f39bbf1e71b0977c432af62c64543bc3cd7bacdfe63d8257f8dab1ffa936bb27f7bc19c0dafc7dc55d158ffc62fff34efff38cb6976926507090e5404cf2ad4a5560dff6f61a87abbee53158774762b8d31c5e9e6ba7f1e9564856bec6fbf1b941eb40f2bfe1e5b5677b4bb4c59e9698096f03e76814eb04b48679019d94b4c848908ddaa7ac8b8d2fbb875dfae453d25dc3ad6b8a875b726818c251aa2fe61f6c861296523cfcb7ecf34c41a5ceef3b16ecf67bb3de714e9ee7b40c91eab5182e00b4c19e83cdbe78e76db4124c336a0e74e37427dc098099f41648c7bf768ba2bce9e5e0cc6c3d40b44fa2f5d5b42b5241258583f697c3e05568e4e01a9bcee84da9838f731cf29b03efba3e79e9c5d5eccf8df5284210ebcfda2ff0fd57c3ab26daaa0b54cb38ddb20cc63009d665206cf7728736c3bcf50371d69db74f73dd3df3ba7bff0362b15e8fb7235ac3973dced9c9d9f8e7c5b36ce61f394d5d76f9dbcf89f4e1c8af71a54d95263065c60f7b4097d07c4774c04cc9a2e0da3a1b65c2dadcedcf6f87f025ddb5f593497c36f0f56056fcb6b0251dbcbe562e54113c3f6907cf63b5528f69aa917dbea522f968252f987c807987c2d5525f68247fb76ede32a8491ab0ea2ed0dac82d11baa6eabb58b7558c661990c2cde2edc96a8c5a486659048f68fe538d15a78dd8e361c54d358d289caa6ab6a776d3eb69975b6a91d56c0edc0f1aa812772686a6ced730f69c3f03c3269d424991f806609aa52abc0f⟩
private def x117 : Box := ⟨(76,⟨[31,73,127,1471,6911],[1],2252662962865851,52,6912⟩),unpack2331 196 0x285504541cb736b6a42a8daa7eecb72e6b06ee797c7dbb3b4eaec73eec7858bbe863ed3af92ba3f7ef1fffc95dcffcd82199581d8633b6e3bcdd1dd9ec1a89242376cad3642a7634fe617860d158f76fcd777bff8c9bfc7a317f166b7717e6f7f7860f705781cd3bf9bfe33e7d7e773b1e3708b7523f5d74ee3dcc7abbca62b1ba91c5f4c717c7c3c6723ce06d7334ff2fea06cdc329dabebbc4ede75e1f529e157e1d7e99fcbfcec9b50ad4903a8a786559bcada426aa33ca8614ce0dbd00e0d2afb06584f6c64ed0754b420e67b6f67b616013f7bfdfe3055b61dd813f18227fefff7fa81a57f2ddff9bf058b7a9b47f37b7241be6defb175e9e5bbfe779ff98f8db73f3f8baf3b64837e6d0af8d0ebff0561a5f171c3cd77738c5fa66b769e12fbf86a4ff9f34efce317f3fe0ac318dce9fc5c72e0e8ae39a56c271f157726c53bca6d21f23c5e98f17e7c6169aa947ddbcbff786cff1b098570c6361c4f9addd3da7518bf9fe1a81f8b38be0c097b4be87cbef47a82c30dc3e5ffc7b2f1abe5360bf3b05f9db562ebfa59c6f2a3122deaa7a8234bea1b4d8153b96e1b0f58372ed2596d81f931dc19e28f29e58c168a0d09690ad676de128dbadcef350dbbe7e4ced8cec57e3dbcefee0afd0e38bc7df76278d6b9078e845ef673eb076ac8c7edd3e53c3f965c06ec2b1cc7d8386d18762fc261e41521cada09559ffa846e5b775bdcea6b7bee76b926e5f9d648581d63b9ccfd50e56a692660cf681f2685f⟩
private def x118 : Box := ⟨(72,⟨[3967,6091,8191,131071,429823],[3],77371475186358721126844649,87,429824⟩),unpack2331 213 0x30653bb9ebb0a375fff25db2e9f77e16acb6cf37950884cca396f2c259dad4190b3db0bf2cfef3dbb30da6a4fccadcbbb1fb73b59c3f9c5b9577fcdfe1cebff057c3370f3eaf1fb77e3dce0039a82d3d7cdef9c78d87e39be75f0efe73955a1f36af9b4bab8babbf6984ed3f3e03be7a7fdd117f1f45fc4ded40bb8a43f8cc3f97f256e5f9b78dc0b8617c6ecf9835fb65ddd99b0b745a5cfabf5729d7e16de309a410b6fa642ce1b777f98f94eab785fceaab584e5fc661fcbfb6a81dff370fe57abc271ffc280fe33ff1ef683263ff0f2db7e238007967063ba7db8efe3dab69757b42f4280c93795c26c42fb39ef7e5fcc7b4eac833168fcee7da04be3028f744ff745e3b4ef00221b6061f095f6fd4a077f6984a4ca94b21ca7434c7f6ea7ceff01babc73fce1bceff268e0ff472b84f5c2584e27fe75fe5efc707f1307e104c3f97e1b4d6b6d51dfcbfe36df1a1fe55fe6e1f8d5f885e33edcb4edb96abef7eb47a7cb085fcc30785fcc30553b3fcd84b33b7979efe1f36820d92481c83383962f20db072ce8df80f1fe1e656124da369e27db2fb163f771affa288605bb72c16bb04d9aae5d9e50ed2576805cb41dc6907580d91423652e342ee365c832e9433d5c8a7bfb9eff79b71832ed630246ac6adc82472c275c60f5⟩
private def x119 : Box := ⟨(72,⟨[23,73,3967,6091,8191,131071,524287],[3],158456847604525894725361301799,98,524288⟩),unpack2331 176 0xb6a90c264d96b5fc2654f77f45ed0d7ba1ff197cda56ef9f873deb8a909db31e65f7b80479eff8c3ced2e681ef74e79643f7b1376f47e32f1f767bb08a1af699f887f8f38fcfcc3bbb8fda1af769dee32ff77cf849fb7b9f6fe03379a01fc57fe05a21fe52443f8510fc3a9fc39464d09ca379d7d6d14cadc2b61290c546effc5e3fe7722ef7a17796bbecf5d1a709a5871f81b5f4d84e8213db13fe7b4e13bfbd75f5037c39bfc604f8ffb8f74ffcaaeec2f8f63dbc86f9ecaddf80f29d813f3d1fe3248570e33ff95775e2680aee5df066614fb47b3e33bf31f8dbff1ef68efba4d6f957c5e09ac7bb9bfc3a9f75137f0e8bf750a23eea7f146fcbffe6054dfb4eff749361df3ff3705de8da5228f8fd60d35fb6d40b99a66d7e9b840f8d7769bf9e7f0e55f1ba9f98cf255d7a1fc33f8ef0c7dd4852b529fc9307fa1e7d371f3c9af8dc37db9682bfc692b0009fde85a98253f846de006bbbfcfdbf0ab72a77e0680118f739b5faaa77cde55aaa6beea289ef5d8fb9f3677962cf65370a06e4e6dbea972d778370b8367caaab29b2fa1175e979a08f7da5a192567abbf402a7171f908efc198fe79aee35fe3c19aeea7e512fed4196795a79fb4283dfaf10ca702990bc2816de85c280daf6d521e05d6f1ecc16ca6f⟩
private def x120 : Box := ⟨(73,⟨[23,73,3967,6091,8191,131071],[3],302233028102024072169177,79,131072⟩),unpack2331 161 0x129f409329998f33eaa4f94d643cf3dfb83e69ddc7d39eca69f41634c846daeefc48e8bcf7e9f8f02df1e7a7cfd72ab1bb5ddfc0d71f6ddfd5f0ca219ebaf38fdeeffe778fee8fecb83a7a0af63adfd9a7c374782cf773ebfd636a86190f960f960edcb606d767bfa3b8eeaec1bfb63ffe3b4cd3dd747e7f673be17777fa2692166d7778d89c3a45e361d827ad8243b04c8b260c960d15079b43092b65509976c89fb58351c13e1f0994be43f6c0f69636ad11dc827ae412d76b50955d0c6ebb400f960e2a7b74e872bea47b2a5dfa0b503c0d923781cdd01aed9b79efffe3bab50badc83b3b6cef8859b76cdf96fc0dcde1858f9ffc2dbc2bdbb47ff0f977e6bc3bdbfc75ee8a19f6ad347b52aa7d5d06c0edcb406768a0274552afe199643571fe8ac297a8c1cddfe80fbbfa3167add422e1b50171ba1f06ceb26e7cfd8b1bd8f984af0e048fba0bfd03ec5dc3fc5d7947cc3f38cb61e7177f4b5d05c7d9c04fe3f44eff1ede51a2d852f535fc7565e137fc25eef62612ae8e14fddde34739fbee70400e6d59fcbde3e573eaf9fe073e2777e22ddc79c04f882fa9b442f029efd7a82e013b08de8849375⟩
private def x121 : Box := ⟨(74,⟨[23,73,3967,6091,8191],[3],2305872604176546087,62,8192⟩),unpack2331 218 0x49ad415533b4c6cf6daf4769f2856eb9ef8ca5b2480e69e6d2f8efdcb75690cbbaf8f40f3a71e07e070ed17ffb175ff0ebee170e0afb1d8ffff850e361c7738866ca469b0647b4048e2e6ebbc5bed2309d0493b647c73f565ab5a06fa849eec5f82d3d71b13c47e36c71811f08dc216cde86aceac7ffb4cae3e7783f1731c0c6f7ce98c42095b96c19b76816bc5d09dfd89fda43f98e37d61ed0368fecf6f0a9fc730f954013b9068c7e5b33947da5b9e9830703da63109661caacf473d9f6e7adf2d747f9d4c8fb761c1a1cee1ed126375fddcf7fc7ff3e56c276b426d363ff79b1fa7c0ee79e3e4d3ae343b4b3bbb64633d8b482af32f2d1b4f94c6f2a58cf27b2ad6552633c834fbb96845be5df030f96fcb7e719edcc3f3f10989eabe2dfddd44f8487e58a1c29bcab53166e4a3b4d92eb96cb94bc07541d9d06e5e61db81c3252f955ba9ebf40dbd7e215dc5bbb4513cdb2fcb1f156591df25778d6872b503463ee24d04b67b3e1cb24cf4ff4715d97668ca0dcdbcb3bf109d6304e37b8fd0aeffd1ba995ef985bb83bb85dff382b00a3e7e41b2b36b5be9e8f5cf03f8db5fd8ebfbeb8f53c359b7af3c5b81b2dcbe61adc08f36a7cb07c686124d575b703e36e9dbf3e8dd734c2db5d88ad86d8e854d9a3256ee8631abe06ed91fdc3bfe3e1023f62c7edd4f08cb56c125f71e03e33fa98217e06d1e3757ec5e45aef0a4adcd4d416e596facd836e590e5b2d40d2450ce4d0eb6865⟩
private def x122 : Box := ⟨(75,⟨[23,73,1523,7933],[3],140761841968179,48,7934⟩),unpack2331 314 0x9d04b20856a99a76a09273670f8e9aaad015073683eb15093f28ff7391ff7f1f9da3f85092b5696965e5812ef4d3b3fe00734eefd02a95b94f09a5699324281524daa089243f5063dc85b1a16ccbed968fe60390b83cd3f92e3e7e51b0803b8ff6f30fe72fb8e37f137d6d460b59423172e06cde6d04ed0e795c773ebb503af8d5dcf90b15b39774f67ed81d68ac7bee2ebc3bbe9ef9c7d740b7a5ff3cffeee336f37eef0561df7a9c0f6f347f2cef3de7f2d7f1f6f2ec976049439b42d89369924ee3df7bf7513f1a1b780cec5e3e7039262f681d63ebacf0a9b3a8371db4f0d6a5cb5816adc9f0eb9f608be28a65b023b8343c839646d2a827c629de16a6b74ca3ee35747bc0a5f0efebd9c7d83fe35577fa3f357b763736c5a75757bd11a8ddf7d878fae31e07cf5cf77a17c5e3f7a3ecdb3970ef1a8dc21e6d6bf21fc2edd1fdffe3ffcc7cecbd318f74384dad563af47e2a951bfa3bb34ad3ff67bdefa6867571e2ebfff30bbc7f9f2b3dafbacaa545e8c8f781383c5775e80ff2369e9dd1f6e7fb0ecdfe1c63f3fbb06bf78de1bfc73eee290e7e6ec5cc5d6ddeaeb30950552a6b8fb82bd3b7e2bdd7a07df8e69e55a07af35fd7617f9a81fbfc4bc7dd37dd10ffdf17a0bf177a3ec59aeea7f14fe554430ea2bce7e013b7e2bdd7a37fe3cfe5c1965de3fe0df93da65769d7bdc7e750f5a2874ce2fe85dfb63dfe1c8bc3de8722e67ebd0eb0e1f3e3be346e7e7db30df8f745c3cb585b983dc3bd9af08aea7bafa0cfceff7c414571b883c5fe8a66b769fcddbf376ff7cfd5e7dec5c8bd3875e9cf6ea760cdfbb008cfdd4dfe79fef12df30ac7b2a94a306aa5c9f9ede035a9e0d7bbbc78171ee8567a35b85109c8da235f924dbced9d8b1be5e3a117a86fe06e6803be38c2e5d38fb5db72b5ce54b986fd17140e71be6386d7513bb8da72b751e984dbc6fcddc6bf4c7e936f7f0976f60db96a604f3f3fcf5670da962fe22cfed68fff584775cae1c75a428653cdab4279f3bf0db5e70bb03ebff52a5604f3a7e65e6cef2d55d42eff6d28904f2b60a85db725ed2f5e4b7792b45b70fc357e37f6c463f3fb247745b0f6ebe1b1a2dd8eb9efee3dff67ed2c871e28b9e1c5fc26b0aaf1546823f187e6caacdad⟩
private def x123 : Box := ⟨(75,⟨[23,73,3967,6091],[3],281512953751257,49,6092⟩),unpack2331 165 0x1e209e76ed58d16ec5167bf73fcd8f3d0335ed84b219e63f5173263794ddea8d533cf68a469f55e43e316df8a9b90c390fcad4c639edbbfb435408bea688a099c3f2806f295073b4c73f4840918f3fcf26b167b6fc6dcbaa5867c5aa3e223a6bec3b3fe58f8ab94d3f21f9b71ad220a6418d51b93033387db2c5b88eb1a9e025b2abcdb31715af685ff09229e7161157509a863245e45874fed10c733b46e3dfb2d517da6a825b638b92433e42c8f87bb84d5a9f408a4998fd2dd973b29990a633a04867b9ff2a259c687b04a523e00b796c332e119107391f83c26833574fa3c622218258aa09e198241a190a79b18f5ab4b023cd923e0084fb5bbe3c8bc6aab5597c190b39ab4c3009d099aad2a90c73d90c931bd3b4e3ef63fbe27e4da30a51cd785f98f2d845a13d7e1faa96c0ddfcb66dc74b07df166bd26bb91193da9ffd584fb6f8fb8ade3deec7ed91bb147bff1c48bc1e69d5c436e3b26e688762fb07c089ec1da5545fb046e555a4b45ba36df5fcbf0f69a48eda5aa3e4823f69639108cde722dad05503⟩
private def x124 : Box := ⟨(76,⟨[23,73,1523,3967],[3],70389792901521,47,3968⟩),unpack2331 292 0xca508f28e3f622190b784b0cfe3c06c90771e02dcd68ff6776e47bb89f4589f009ddec7cba29616eae8a7c57053ce9fe027d8bf88cebfef71bd3fa7aeff7715dc56377f35ff87c01dbbad81745d7f02a6ddf78bd43d43bfd2fc5f01c3c5e31ede592de06b9f979f9f9b7cfdd8faf522b1baf526bdc1ff89bfec51bceffb762f028a2a3dd7b7e6bee1f7f851eee03ff683f7ff6226f993dc54775e05dc8b9caf60c39bf388feb814d565a96b2156048b2fb73cfdd7e3dcfbafc7b173d77e8a3a2dd17dd603fcf85db8fbe774676fbed0fc46375fb2b6f19a7daca68639fdae1d524331edd09f4db90d84e45997c5fd18331f10ebfcbc19f94cd78109e267ebf11d0aa68336ec278db802ab8296f85e365f0ebfd1ee9e3bafbf3dfff0b60e5b7cf24a0757fb9e77f4dc0daf810b9b5e6ed17be6c578dd67e252a94661697da77fbba20b032b2b04552b17ae9f664fcf27c0dcf6e7e3f0af8c17f1ecdf94f9b63f31f857f1eed3def4da53a31b75e3df41399e545d5e057211769f26d239d3771cf6096eb09c8bf7946dceb0a1160a18ff3a0432abe19cb6b30af516cfbe9473e033a8553481c884fbb306512cb5aca2a8e71b96bc6dd77132e5adc6c3bb8b6d6baa321671bae40afb7063ee8f710afef7e59de7aecc2dc77145e617dfca3fe43fb9dd1633bcf7f9f69dd15c71bacf3df0b96c3f2e443cd3f81ca5ad504fc7af6e3c2275bb490472da691e568ac09baf13f6875b61ce40d0e5bc6dd93cd2792d261da088c5de7cdced86ce17fc6b276f013f79d7eb0a035b90d2bd7628b2d175fe31d9efea779d7e897ddc66b79579edbc876f0d7f4fe5ed9e1d70e857fa235f747dbd71fca3ef562a941fcdf3c07f8f5c15e22a8ec177b61f92a3dd66f9843dbe67f9f9fab9efaebd8bf746fb7cc4aef8a6f47f3a0bddf1a77fc3a2ffa48f9da4dc5d7cad5e4b5e5aaf962d05c1f682b872caf757b8ce28bdd1468bba2eeaf71173df6f43fe8a1d342aed32cb7cab55a5da9d79efbbd8b84b6f8bf14e2f81bb5c96af3b07bc58545bd379bbe77f2745bd4121c85a3dd803cf9ae1adfa7f97280d2f6913cd6fb8cc5bf4144fa81918139302a⟩
private def x125 : Box := ⟨(76,⟨[73,1523,2851],[3],2199464051931,42,2852⟩),unpack2331 190 0x1cc51333224e274296e8ffd900499866dc4e6c6289d9fc317ed17f36be69b780ec2ea27e123e13afc3d4147f1fb09f9a4c892dc898d1774ec139c5f9562f088ef2ab23f727eed13c260651875f39ace833cc853fb2f03e63f668faa5872678b0b75b373db175de702554e4f47b788d3975c60a8926194eef256e82d6a5516fab4a70ac8f1c2fd6443f13e58d2e7c6e9bd98e18aa09d58d6923659d18649cdfd3cbade4adccb95a5a5071dcbbfcdbf2c7e7c835d8bc7dfe68b4d81d1f4daa48bcede76e7a60d32bbb404735fe70d7e217e63ef3d3fe3ff8d88fe75e36f2caac1767e2c12859b7be4e04fc3f556cdaac14234f81ed9dae345c3bad5d8d6b87581f96d411aa839c84a373d74ff1a1f2c1db02569b3093eda936709ecc9b3d5c84bab9eba34de54849ece119df98fc2bf781a478bff738f9ae7fa3bbfcd83f183af2c5c5d73e4d96a1da04be78b73b73e39f108c6ae31a9b88fb71233c794d58121e638fff0ef9f6c97256092f1a4b9f5cb1958139eddb3ac1b17c7328351ddb0f68c479aded1eeb5e0cf3a6ecf71b9b1f21f38e8554b45f86dcd4385adc1c46ec1fc3114f321cfed7d1d6feb9bc7ef55b49579fa754e93b04cc7e6992a⟩
private def x126 : Box := ⟨(75,⟨[73,127,2207,3967,6911],[],144166757599842473,58,6912⟩),unpack2331 243 0x1a8324af431fd54edd59f9d6d14fddd1041b4c36cf963ff0e3fe1f884d0ae1b0939fb79e22ebf735ebabd71a8aeaf677e34b8f77b877f7fe6d0f144e8dfc79c64432a1e4a44612a8529fc3306cd5eea7be8777bd8fa209b755af151ba3b2817cf6ee6e85229e0596fbbdfe9fd8b08c0b64b1b09363431b2eabae3ff36ebbb10b9cb8b8ffcdbd54dc85f653067424eeb8d32cd9f7722c737f9bfc3a81aff37edef0e1d434f9d7de3dfce97dc8b8590373bec7eeea1ea3f6e0598593e28aed65f3bfcfcfc38dbf771303a7bfc0b3ddc418faf7750f577dc53150ef48366b3cfba31f981f6596f8f382a780139b04a4a36b77c86fddd1f87695be27e3b7defdd0bbe77073a71ba0cf20d8fe8c9ae60d8dfd263d85450dbdc1fa7af027370a71bb0a76edfbbc7bfdd7a8fbfb9a039b061eea3ff8d8c6ec773b593f11be7135f3ee8a235e7bff1e3431aee72a3773fa28ffda382029c1c3e8a1b0fbd740a7d9bfe3d78139fc73c2a1dcd9aee0cde89d06bef4ea031ff8d7f44e8d3e36ff1743cf6abdb3bc3eea29f8d7f8bb9b9ede3f81ef7b7ac7dc7fe5e9abaf78ff45135f9e753875ec6e1c6efcfab1bbef3fa28a7da79f37b9edccd7f023d79c6777c1506b8be21e6be0a6bf9fc6a7ff37e7d7fcefbb3d051f816f3a9dd7be8a4f58f9da715ba0cf8b1f19dc6b1bf3d7105dde047be05bce814fd4c24acb1dde3dfa6885383a68a1b7a9bc09593f9efaea47457198bf133b3d7bf4d0698dd8f7cb829dd8021f6ec7e11b08d0b7395d1ffe1bfc2ef1fba3e35e86fd9dddfa16473e2ddf96f9b7c927f2d47f6f1b74030dfbfb96e6b6c8fe2403a137bde2dff1dbefffb1def690487bb1ff8fffcc46a45b79905ce27952d05634abbbdea972d365fce396c7cb7a8820bbdf69779b83c7dce1e5fa3edfbe7eade36947bebd5d963df73fd53c15d166⟩
private def x127 : Box := ⟨(75,⟨[73,2207,3967,6857],[],1126301510500913,51,6858⟩),unpack2331 231 0xf09229c6ed730eefc973e3f96fc677e6dc1ebf2e0a706c930b75171bcebc02121df66b9efae909f8c40bf255fcf634562ede20f171fa9c1701fe2e35f09abf00e7db7deb8dd199864fb615dc596881714e79d8a0fdb35fcf5c6e61bc6ee17c95f1b6ff432effb0c37e65796dbc5a37c586ee3dffe115d3f8d1c7bbf60e521cdaef92cc9ae467968e3ad7c396bf0041d3dfd80672ff4f40def9dcfee8ebbfb170d73d211da78bb8cec1d7a7b7215446b0a0d964e72a3bbf9affe8fee4402d2504f9d3df36e657cebd3c09c8a275ccfaf5d1eccb643e7ba8e6e61517ef1bafeec2a7b4eeb80eee7b20fbac0787aa6eeff9b453f98cf2b8eece0bba81bfe3db53c2274f0aa23405da281cdab7d8dd39947e032810ca72e0a61681ae5caa0e6dca3da7da79d2a957b83f3b5df46ddb9851c38dcfff61c4108fdba76da9fa957ff01587dd084f80ee6cef8aef3e3fa0b0e8f0cf9dec51fbbd49af753ff452f7c021b7057dccddadde5a5fcd047fb7a1c6e6b34e1cb3b17f310d923986f30c39bbcdd9c3ab56cdad590e4e3a2feed17c1cb76a3bae96e75f69492ec151ecf7245858541d0d76c491bae37753dfbb9ef38eeba7d1de9d71ff42ac7bf875170fc5d6cd5df67a1f0ed1686beea7f1370ef4c5e3f63edcd672df93db7c5d45d38bae9be7b0535436a5aadb50965cede614f736c96b664090e9e851949611e4168e424d1e42e9ed98be624f8bb7127899fac3a103da4bf32fc73bf91bbf4f19067a8cee6d25514fc9615fb35ef3f1f121beb67a7c75de583d7cbbcd22ffe0aeebdd838e0579c8af53d2f74f70f1d13af537e5bcfe6f3b7e63ba4f8f089de7e69cb091b61ad9b47cdba⟩
private def x128 : Box := ⟨(77,⟨[23,31,73,1523],[3],550058880753,40,1524⟩),unpack2331 301 0x334144804e8629429cbb1168fdb1a0679d90711db70ddc0e37986f69d67935a8f72efda43f25790f06cb96d2a04b702d72d77e14ef8723f66be875f4b04e55ff2ddff955dbde26c3bc827ac3a0be1b74057f5e86e3459ffac0dad1c24bf89fb5c8191812dfd5dde89f019d6c52453968bdabdfa1bbc606569bf53ac820a5d24cb20dd41e536946849661ee9ea48661da2e2a778aa54606e52d58f7e04357716914f8316215b9c66aeb71e72f029d9db0649335776e6b81f36d14138f2ec057f9d51d0afe3d4c22dda370250e64c10c562ebce72ca249f3dfd9ed6e0497cb42762fc97e698379281dca2736bc886bf1a37316f7f4eabe06cb61d4775b80eefe2f00ecabbdf316f7b8dc3ed037b8f016cd57638a067b18768bf71eff3d5c78cf886f7f43692f81bf2d8ff39cf94e568476dfa17619138c6a461d184af8aa52f827c621b817fc34fc37f7f7c0df803ed2dd79e71beb231f9e355df8e376ae3f01e17fa2143b45b8c1b41e36bedcd3d125bf0f4499a75ff74f73f158be03f2a950514fe0384fe0f62bde7d815dc6b1c5e7e4a0a0c6f2c9d7c106df62f509722e284e79dfa635757b05371b87e7ae055cda29c5c7fcd7fb0ee451fc74571cf29eb374cc55d890638be9c535bd33c33cfba0ad0b59e457877f88d7ffb64a763ff9f0ff0840e5f56b070ebfb48dd7ebd4e282b0e33166bd3da6abbf63a65a5acf8fb2ff9e7fe6bff226e80a82fe2b802b58831f01925a747dc6bfcd7f9cd229fbc7fce1fc48fd3cf4f8d9638bcfed11e5aaeb39af4ffb1347f9d3c4bfcea61ba03ed3abee35d0d7fce66bedee34cb4b0fe75c4ff8ffcdd6bdfdc1e6cef3eba68f17ce0d2cacda06d780ce8ee8a73866dfe91affeb244a83c957aa6e38b79c67871fe93a96f3110ef7bca153027e23f60858ddf5ebe3f85550b4a6fb63ed3cb9c7dd1fc7fde6d2c7c539defaa88efc3377f1fcb43e43fba56c2d7394194db7f17f4522b3579da239a8f74455ec78243fce9ff7be89f4dac66b72d72bd47dfc552bf4a170530c89f16fbbfd86560afec46f54eeff52a8da15501c8e13acc25a4fdab7c0b77e39fde0fdad37cb577c4dec0efbba4e787f87fcb65e2f1c7bf4f652135a92f281f655f2de7d2ae063771bd3b42a47cd825ff510a3fea21079ed⟩
private def x129 : Box := ⟨(77,⟨[23,73,127,991],[3,1],4398921518751,43,992⟩),unpack2331 279 0x216a213e7968c7c8be1562e5c09745c62fe436f9ed2fb6f1267f939dcecf6bbceef32a0762f302c1b9d64dceb95a0979411ed844b601fed9fa70b4a5ea85dc2a677b06fe500fe53fc2f42cdb4237956a43fb7f6fb5230019db04fa5264e4108f38d3013686439e188a782de2ae0b0788249f03f80b721fe23e70fc4e4138d1790477f62a6866d28fd80c88653ba8c5d7ecff29c5178a7969a1499f8ced8c0db78787f87fc97686327957443838b1c6823dba1ced219488c254b0a7de44f8b71dcddc62930328bbd8bf1fc7fdb77c951a2bd8b9f70677c256f8a872569179364484ca3fdb0caa3fdb2c6cbcb1b0e19477f8cb183d827d020781fe17c0ff96e553211e71aa423cf1f831a2422f101dd4d01cf73ffb50c6c708bc5ff7535ff9e1771cf8db17622b6fcdaec11115d34b5cf252ddb9ee63fd014f86522f6e1bfb7f6875468d0fda00193304fd076553413f708bb6135b0440c6b185518384a58ea0940c02740a77c393f1ea9a19ba2a9a09ca661980c6229ba52c3218cb543b4b0cf21f269431cf282499687cf63b76bf136c92f22788ef30fb7a872aa12b56d2c6ec22e11a2406e2fcb1da2aed121298bd11ea27e02fe1af0c6efb449b6d8f6ef9a3def34d449f31cc16c7bd1817de217aa6e12f1b80fe3fe19a31b7f7e43f8fe7db987c22dec5e78379adc6b6fc561cc311dbd4c04ff511fb5f50e4f081a169e263db96cab0945234fe2e7898e2a7dd9eabc19747fec715f76e4a0b4dcace7effcaa69dfbe7ed2fc2b4ca091c2ce85b0ad15d354e70afc6ebe7e7abfdba03fc19623e6d7bdd8bd2ffc2884ed1e3b392e34b696a92f03ea556dce5e72e7b72a14628635a8db70ad4049cede72f39730fcf6e7b28253ae0b3755e2a6fa8117c82d987ea9d906d4477f64193198643f519141368f6501bca891f2d0⟩
private def x130 : Box := ⟨(77,⟨[31,73,127,1471],[3,1],8800737953607,44,1472⟩),unpack2331 269 0xda088499069d059d9f41c265344814e80ce81ceb4c23b46bba15bc063f7c0c6ef1ac5dfe552bc7d7ace58bb0be1d3820caa54381053bfe32a751fd0f3dddf677a91e9b4abbe0fe8b1966bcf7686fe3c12f9b5dfbfd8542877e7f1cf9c2905f45f01c337e3751da0a6f0ecfbd05c9b53710ad541b72b526e024f4e0056e14c7c9c1fe2f5ea6bac23d86d0209e28fae3f68aff851ae4f69dfe4af91fb2466c7db08f17ecbc1669d7a970f68fb6aa09f5d1111d95f4ba78a761f0a8a702d37f146418d162de87f7add1afa1ff6ce3f3e0dd7fe5290f613fcd5fcf671eee28fbaf45f9e706f3bd834f777e82a2a32b904ddc8275fea530b5b774db766a6ebf283311e40275ad4c2d67671abbfa333ca7995261940cca49ed237853794d1507335e7e556b00496ad812dfb788369c76954a1f2c541ebf99c95a1d78d5b7b6162a5c97d83efe37cfc237bdeb74135047aa3483418ae1553a044d609b08cd02fce863df762f76317d7b8e1b8a3fe2a08d5ebf3b0c7bedebb0c0aefb186faf63c238a3e56efbc107f877c5e1def1836e134bc5d14459aef3a86f368962ff6257ee6af5c0bf85a63f15f749affc8114fedebb25af7c0aee4b717c77ff90bfcc2fd41696bfb48961b487777d88eca96ec19a5f9e839a01fb614328ff9b1fffad1e7f63c369f5edc8528ddf70df0ec37e7d79b9f85e7fb1dde15f4503b2bc75e026e5c6852711cabd9e0404d8b50ac4195c3b9dbd57ea7da14956f68dbc3fdadf0b85a75676ea6bbce9e46bfce9b0b4ebf31f98e0d2e60d2f38606b6ae9c26506499d8b9c98b29c1affcc7e6394096d9425e7b736b433db9532a0429485b2d355ddda80cdde11cef1535fe9378e35def9deffce8ffba33f8d1a12da36c1f5ad8bcc83b75f87f3ac381f5340f0eede1d22325f4d2f0b523f96fcb73b1e43c1276afa8662998fdf4d250b5b36ab4188829f55b623654504f2a8328fc9a23f540550a98d5c08bfd70a062e078dce1e071c5666413872da801866c6124aad291381a7e6d6ca44c843718bb7950483f0a54ca659a1cab4d24bb412b76d6043949f2aa9248ed2dea996d987d52d75c9323c254d20ff502d4be5157696fe822a⟩
private def x131 : Box := ⟨(77,⟨[23,31,73,127,863],[1],4398263908179,43,864⟩),unpack2331 258 0x2343e94a32033a013bc3258a7d1f2f122de5f30de61fcd3db9f5d53813e196c93edd79a4b1cdd716c33421bdbabe025bc49ce8f9edd4ff4f754bbcf106229d7aef4be2b145efff8d5dff7631918dd73cb7eeea28b3f45cd63bce8fce506cfe37e5ff2b79afecd086f72d2723789c51735190e51094b6d48f2d4f3d7194f630e457b6c24d548dc687ac608769d3e768705bc623f1cf62fb7ee065fa9a5fc3f87fb78113c3f8074b63982cf2e0e79d3fb8ba9c2aefed8334ee458ff9ee356cf473976eb07c972873979f922ebcf82d81c515dcd015fa4329770cad1fd9f9b4ad8f38d0ad6616c31e6c1b8eb5773dff3b75c6e5dc3690ed3df7e41cde5d3f0b8d7cf7ae138136905244cda04234fc49adc0711ae6568209665b513cfd48de5460e4c3e8de54a3431bf19edcfe9a70f3db9edcf6faa6ea9aa90979edcfc0432918dbf56949a9a0625d08a0717503b8f4c8249b1b8722e7c3bbf6d34ea069683cf6fc36f0c2d95d9f8f0faa67ef0ff325f973e504b65df9ab68df03705ff407b78c91bb7bfc732f92be2bb8eeffe5a552af7744bda55cbce2ecfe284c7e2e064b1bc26da0b27eaaca59fce547d75e6dbf53f52b6fb2defcb7bf2def43f2fe5b6d04bf87fb7f6f2ab45bef16e1e689eca6195240f64bb476e1fe5aad64bff850e2af81ed25cd55c47f2abedc9619c8fdca3ea8c847273b5862d4d0eb04b6df3d612647d8fc3b541eef02a249c0fa84e1f0251850ad34a1cfc0769a4ecfc7eda104477f6b4a62661fe44f3d6e13546fc0ed5a2a6cca3cf6f81fb839df8c91f8ea29ebea4fad04b46fb8cb5370b36e52d76fc2cc3ea4ecf2fe17532148fe07dc8a7e12d6baaae307f18b84642b5f5c6ebcb07c60ff183c60e175⟩
private def x132 : Box := ⟨(77,⟨[31,73,127,1103],[3],2199685919517,42,1104⟩),unpack2331 194 0x24d884a99c96a747f5be105a64434a20ac258a6eb4c04e374e029d22e7a2e16c739e9c5d773fd515d773b92c53cc453c7e461d7dcff655e44f8b7b1986783f788fcd1f6c89b550bf3268b81eb0cddc6c93c0d6356cf66ceef32b9ee345d7454dfd3dba1bb7f2cde72ba2e03f3db8c0e7b753cf6371baf9dd68814fb09488ffefd6479cae3b9f4c1cb5cc5bdeddc8d7ff9d611ac6f188f11833f0dd9f1b4f1e235f029943affee3ddbf1f2e0a7b93033e12c32de1878d49d8170de29e61be6d773eb9b7abb606af3d779c5d7f7146ebf7173d77179da979edc11e7ae8fcfccde520d5f94c184e117e6b71230db680a87ef2687973a3f2dc46ebf66e72a3275fb347fce16ca03695c33e20d23224ccc853c7eb6abf64ecf8121688259ce4e4417e89fb7dae8e7c60fe4b6e430ec6f197c97f16fee37bdf962cad8026795cb61db2e35bb9ede6d6cca1fa7aedece28bba6db8ff5918fcf0b93033b4260642b8097c33f0379daea2e2eda4c8aad4504ed35bcc7f03da2ab6aa1681f311cfc5ff6bf103e1cf10272ff07409da7e6905a6d6329812609b8bc29c6e4b8ba62ee7c1c7ff1ffff31504b6e59307cb69a4da7b6ea35d8dd797bb3d040a0d3705a7576c96b22b1764169f4f9afcdc46b82c7f03eedcfbc62fe6ec91479c29c199f0c2bdfcbb6f5a5b8ea96f4004eda1170f03c2127e⟩
private def x133 : Box := ⟨(69,⟨[31,73,6121,8191,11743,27583,131071],[],1237952997944769728076824399,91,131072⟩),unpack2331 272 0x70702bd16615f671213eba8ffc5173e89dcd0fb7a7bb83721c4b17f01fff1ec6ef9ef575105086c87ba3bd1dc0b7a432bf9a6be28b3d6f87dd622ff2972ec025db9bfb704f0f1baffde38c13d5de2f41f9afe7ba8c1629b7aa8ffd8cf69eac689de7da2f5e892175e1e8939eddf19f281e7e3bf8cee8560a23453f847bcf6efa1796aad7e9647766784dff1b87deec67ff5e8283063fdba2b73bfe09d0a2d3dfc672d74fecdc268fc2bf97db2124fe64d6a2b763f8c5ed63b35f1b36ac1e7e24188af7527ac5e299aee97fe35cfb45b8d66f0ac3b4fce5f85fc2bc18aec86563e30941ffe71ff97ff2afc1affd5037e43bfc0660cfe17458e1afd75c66fa2e29fcabfd7735a6d43c8ac0ecadd4e2f8a7f2be1fcab8ffb3ba7bf86f6e728dd7e1a9cadb3b3dc7776f45c46e8ede3fdf763ff6c79be5afc477f850fcc79eb72dca19ebacc6215fec5bf8a2dd89d0545886c6eb78c2547067ed39ffc4d3fa3ec2b71a8bf42a69c912a3c13ed1f66f206d51d093ba8fc0a5fbac4f63dfd78d7722c7f1a2fde7ed3f881f085bbad3c39be2ee73db7f2ab4967762418c5ff53146bba5ff8f02b1efebd35ddf82b0662c516fa29cfab9fbd03fe05bf7b4fdf68ef417f9d7fd8432ae0418f577ec0288f58b1fe08c51af74d7fe05e6bfe5135f745fe0337ea8f7069b4b383a89f5857ad1f536215f609c110544ee26bdb2e0978a2b94456ef0a39eee0ffb71ec689df7fba8fc0a6bf758cf8570e8b05fea11ffb58d0649443ef7113b8ecac77fe2b11a35fcefdd357c7f11ad1de69c8f8ac41f1f88cddcd67fc46a9ed016238bb9ffc12ffc463bbc76562d18f1f8ac5bf8fe20dbbcd28ff11a8bf8d6b46efd88dfdfe251ff24833f7ef71183deba8fa9fd3d753b42798bc664d7c13ad30af67e0d8a82bedd13ba82bec458c913a55283fe0ea29bf814ffc3acdbe564ff7f8cc057b8df190ca0575eaca42beb831d13b0d22974f4c2e298a2dd2ff25dd46f0d68b8ff75c38fe143a27603ef5d4411ae28b71af75c4bff2ff97072d2feba8e9ba7bff9077cc28fec819a00887c7d20e15f6e35bf2a9544ec4373dde7046f67aec7fcb4a14326bee95d13b8c556d3259fb750bb32b039df3ea3430af7f53e9615eba977c105d602bee93da277f85d47ff77513e⟩
private def x134 : Box := ⟨(68,⟨[31,367,8191,12241,27583,131071,149503],[],158457472765757021724179858561,98,149504⟩),unpack2331 166 0xd528de1369ffbe5b561e1439daf5e345bd8bf97f9a3f9ecf1badc768a39a5069ff6d3dcce43ddb986f88d7fd49afdb86f44e8e5f9ee67c6df0ba8e3eb4cb56c1e1d457b14579e75e47ff8744e05ff4288ac3bbd8b11affbbffc38af17c6297da3dc878972d2875c57bb1bff886fc5e82ba0551e2ee6fb178e2b8d7d3f3bda1dd8328f96deb672852c46bdefc1bf1945fcaadcb0a211e6dbdfcd3dc36d32d5d715c3bc588d7fedf9afb944d7dd178be22cfb05baa857d1cf0afa6f839eea3cf44e8ccf3c5eb44e8c2026dd7e7bb837c0ca1433f96a41b5caa9d790dbd7fdd0bff81f79deede3dedf09b9fabcb759f385e5bdfbfe52ff84ecf42be6cc8d13befc56ea3efcd5e93cac217f75c45f84ebfc263ffc501df832df896fff4277e650c7fffa37fc6ecfbde3e1f71dddfe6b79c67549b2bfc6f3ff0bf87526a96d7c6ee1fe395f977ce3c7bce9d0cf9f4be6f30b8857e968eec11eb7780d8ac7bd13bf148ef5b1afca3fc97f37fd72e511ddde3276bb1ddce6a15c023e7ebd1c29fe1d17fe8745127f1a1dfe3dfc180efc1ae3f2fce5c7e1fe7dfffa1c1ffe364c53fe05ff80dfcb93ffa1d38090f2d27b8bf88827b694c36de3fb7a633c8493fc7ebc63bee39eee3e6fbc5c8e89dc5eea38bc381dfcc2e7fa4de6f3ac2bdf4e268857dd1d30afb4c689d20bb10afb8f⟩
private def x135 : Box := ⟨(69,⟨[31,73,367,8191,12241,27583,131071],[],77372330400729500985700151,87,131072⟩),unpack2331 233 0x7d5a92e1d804eea60ff660d3fec2ea3ce16997d9e6d785b2852b07971aad07b737da9764f82fa5f2af506708a7a7423f2d6b0f45c5117cdbae7ed4bf9563eecfa836a79c17dc15e1c952fef7a88b24deb88ae6e3de76ff8da9623db02ff12995766853f907bf07ab89bdb8afe317db28fdf393077e3f53f174b7c779c9df0f0d8e984adee25bcf5d1f6ef0671fe0ffb9ea03ee1d951589b747654561461ca2bff4f514f762a22433f8cdfecf5056ebd82886dd1dec70e7f98114ff26cf9c24853ff250121e1c937c3659cf27df6d3ff8f221fdf1146f7ddca1833ef34de1f6cb15bae7bcdcf7cf3ddd9b3dbcf95967e622b8560cfcd5fc7cfa29fca6ffca3f7ee5d9736f216e6f0432a2bba6d13a667751f7eecf7f458c2815ca3cb5a99fb12a27789d951471602ebc5db21d7e6ab520edca5115f728c27be3dbae1fcf7879969786697ef44d84fe7751f7eecf7e9bcc34bc334bf8ce344ef140dbf3e7bc775f814837dfe3d0a6954a936086502bc19aea0af9da10f6489de6fb4f735f707f6095f17e33c1a7bf2adbecf024cb3173d879af767f9ab1f775e81456ee03bafc1acf7f9d9fc7bde767146b8273e8a73b3a7dd8defe3f97b69737710cab0b81bab069fa0efec2195ba17e2e0afc1b179efbbf35f728fe4d9fbe1dbfce1e7f15ff14ff04ffc15bbc1445c7f8cedc2881eaefdc4d6ebff4044f7bbe5178f7bbe51146bc13a38739ede3bf14dcd0e7bdfc07b35ff5e26ddf985c45158856edfc0daaf759efa6e29d4f4cf3ef1bfbc5def19fc64f6f2ffe6f9ea607ef6f1ed16eb88b753de2e7bb8af63dfc1be4a149be429451afba2ff117f86cc6eef07ffb823fc6fff8f7fe137fe52ff84ef069f3f44e8c82dcb56097bafb1179e7717f25d73ed2a47afdc4dc51ef7e0d9d8167e779ed5578c2be74aa547827069d5e489d1c583a8f1763dfc1be4a149be429462caa54da57c0bcc81b573db747615f4954a8e0c9ea289de2c56ea3dfcd7bb7fec11fb8bf82b8a05751bd47827e3d698579b968219408398ea15f73301beee9e0afba8⟩
private def x136 : Box := ⟨(71,⟨[31,73,367,431,8191,12241],[],9223905301539369817,64,12242⟩),unpack2331 291 0x8abfa4d639429a9b84ca49872d43a29a04e10ca86f45096ab9577a9ebdc5028ad94daafc52146f414bff1e77ec634516ee70cb7fb075c7383676e72b9e77dfcf52b40d5fecba1fc3afa1ff3bfcf4e33ff40dfcf2e8ecabb7a343d456371ada7927e6bf3f11ae37c5f14cd6ed039536d79f190622bdc66317bc37459769ba6171dfded14d62473c2815d445927f28cfd8fba8efbd14fc69f095f9e7154a057a17fc5e707ff8f837fae6bdda7fabf7dc0bf3479ee9fc7b8a2b83e5da2cdb959e77bee2e9c2395bd4534552a5b3c15e2bd07f853afd9c49177628d16ec486712444f2ae3c940bc2b7511af3a3f3e23757b9a1cb55d1705b29d459e21958a82dff281566bdd0fcb8719f65ba3371aff39f7757a7bd9e75cda1dbcfc9f9e4ff62367ee2ff7616b1e0668332bd9fb8a977ec7f8b1fc35341e37e63cb3a3eea47dd4ffb12fed6a27ff193471c53a7fe5ffe3d0779fb3882fd7a9f3b2e3f7477bef1ffbf5918eeb969d8cd3069f571fffcc6d3204ff61cf694affc3a7f8ba9e0a2f19f6660ca21b4f946ede813f0a7ee80ff8eff5fba29f54ebf71bd8f6ce54455d051a37720fd1bcef3dbc582d3f908aecda543fbd3ac4c25435beaae60c93c29d8eff3db5742ff8413ff1147debd3a17fe1c1bfba270131fe087dbbfe34fe052fe33fe6eefb828a73879deeea6ff8b3fca41d1474f750086f177bfa37e6b761fe137fc9b7fc2fcc28fda1fc2f7718bc7fa2dee37a71378ee7904bbf02e33da7d5cb70dc6e79966d375925b4dacc6f3b1bdbf26e7b034ff3ff3577bb86b08aeb70d590ff41626fc3a9e7a7358e6d92ff84dbe2a3ff8b8cff1519f8477e2a33cd08ef5fa372837cbcfc9e78b678885d2a940bcca77f4c147eee004ef25a4d8364ed2d95b9ea46ef11833cae3738d9fbf8dd31e0dada29cd9f2c7e78b78735f37e71f5b988ef154a77037da5d1ddd1df78998fcce97f4cddb6714cfed3dfee7c2bc7f48dfbfcdd1ddd23bdbc320eb0d763861455bdf5b8533b524f6ec2f9e9df1ce782efff6d8cd185da34a19f26ade9bf9ee6bff4dfe75c7b4bbdd1a7c733aab782e3906b9dfe9a04dbf1c7a8fecd187ed146f6e5a7660cbb25e3ae8dedc5d438d67edcdad4fde74f782cf73a783058f6b525c3f3af538d906e71db90f6e26⟩
private def x137 : Box := ⟨(74,⟨[31,73,367,431,3061],[],281594612317027,49,3062⟩),unpack2331 299 0x6e8ac8e7eba804b849fbc2d0e6a0cc774d6fc8a7aeff3de2085855d4348a5d9e81ce1e8a7bff96762e7a63f2dc3afc0417ee3fbc0ae9a5d847fb3b845d705215f1eff823dfe67c24eebc3d127f3afb4bdd9efd3f96851ff442bb8f4bf3c218ee78feee861eaee1150f455dbd3da71c5dfdfbb8d77f89e51fef75497b3ea06fd5a7b2e9a2717624f281229b9d1e13917c720c7de753f77419f8738ddc49397956fef47a00ad9d5cf0b6c84bf79d1bff8059fc774e0a7f2cf7f36920cff8f47654745fa2b175f4fa2eb7a0a1b834eaeea3e9f4f77533541b78ac779d4d7aea3f7f2795bb115b9903dfaf4f77458db59075c571de741b8bfe3c1bf87043b35de1bff11039857a22e57260c138dc2de5524fcedabf7ac2cbe4b3ecaf1ff863ee2bf97b69a3ed374f6d78fe75cd60eedbc3ce546ebe79e377ff678f8f3c7505f2e0e73db9a8936ab9b703542c2c1dbc643965745c5d4dd77ad46fe28bbadfbd8bafc09d8a2e6fba46b7fbafd00a2be1a11c5f19e7ef742b842fa5b6aa852bea3695fa1c4c2563154ab6966d84481f19663dd4fe79abe3eeee3dfe278bbffe3247c8c002777aca5bc73da7a9bca4fc28027b73f9fe067b3ee795ce573951f9fe5927dbe6b3fcd69f815fe4b8de0800394754b62846f867fa80de1e72cf8dd3997dda3361689216ca4fbb0bb6ccae7779953eefb162176f4bdb3f9c5dd27eaff6be6bc06f0b4b4efecbd2f8ddd23dda7e337ded19c417ee3b36cbcbb7605b2ee7d1036c33edde0fcc2887296bcb83af42f8c93e1d0bda6dfcabf06aff85d8ff9c667eaf1dcf872ee21de7536d986fc5dfe7caecb8fb3ed01df768bd347f7fb7f97c339b471ee5dfe6df8fe7b39c0bc7041d5ef0e472fbfba2f5bc0a300ced0b090fd2a95749c6ef1f90cabb7b00b9692ed6569d4d2f30adf675bc73a8bc4c853a9b43bc377dab7e9fd8b3b5b31b92e3fe6e657ceb8e969ef79bbb6e7545e366d5b8d9cc0dbae49a36e524bfd1fd1de65d1cddc5fbda92d3956ad2ad67fd60fdd474f9c62f1d26b767a2ddf6175c4f5057dbbdedc2b44ee083ba80ae9cf5dffb4762f873f2ff1e6f9b426dd11fb9f04ede898ba8a3ff175fbfea9e77ff8f72f8092042ecea29baf93034fbfece6fc28c7f6f5f1⟩
private def x138 : Box := ⟨(75,⟨[73,383,733,991],[3],140927630748903,48,992⟩),unpack2331 262 0x3f4d12d6a64324a165118b3b0211e7d8335d17e1abf6bc535da1f2b56fa0ae9fecaa5e463b6463f0342aa1617f9aba3bfee1cfc74776347819b4397384cc849821739796a516f803b64bf3d7bb13fc6e5ed36fda1d59d063db3d46ecfe5410fcb4de55a85190b3da47edd50e5055c29643cf8ba7b60127cdb979ebf98e43dbc197d984d21f677e15fc7b5064b6db90fc5c4d42a83255f6d8fa3fec56fb7546d6f94fe060d8617c879643a0fc76596998913e207cdb03cc61f25db012702d49f90e5b6027cbb6f0a3f37bf0bbc1a17b45504f9677e631ed9ea2ee7c90a5a6a4f681583e5bb490027cb430920c394b4c5879b5a61d56a6ceb04871bd6e74f2da7c600db2049e6d2e78bb4f1619a3ed7d4b2a825a78bcec7955b675c0e5da0493e3157053c73f1ffff30ecc57de3c5fddcd7fc7ff3f821959f0ecac6fdb36e9f773fd482d6a87681db0aba2b336521ded940d7c830e156d0b055c86e0f19c360fc8bc0b54714ed3540f58252d70ab5d1bd6fb7aed47d41255514b4a124f02d73a782b15cee82a2bf8ed096786d806a87788c28a198351df36b3fc65d9534e41ce1ff0ddfdb1ff393ed735518bcc769abaa377604b8c6560da652cc6f879f973e0f5d7f389addbd1ad9b09679cbcf7b9f1536656a859260be0dac6e107790b6dce5e72a7ca6d528b729d473b76a3ef216f3cf7f3efb7aa5eab29b2c0b93aa03165cdafe7f3f29c37bd9edc0ad985f6cdd2deb205bf98bd3abde3ed9f7751660a5b9ca7514f305b8edeb67a6d9dc89ef74690dbbce5fcfeb3f5db0f6e580f6d0b2c92fcd9df1c197d95e7de87cdc1517bd306e5583077a27633e79dd3b4effe33f62fc9702e1224fb670fec11b864bdb973fd7c39fc34e5fdab075de8fc65c517e58b6a94ad99075⟩
private def x139 : Box := ⟨(76,⟨[31,73,367,383,431],[],35233824409481,46,432⟩),unpack2331 270 0x3904eef7496c93c6db391a3095319468964537a904e1aff45d3f69b18ba8bcb45eecc446f17387ee98835d17bd34dfe1429876cc31bb6ddc6231b80c1be6b9d3f32bf4f71be4bf80215f1ef3cbf89fc6adf0ce7742c8a6eb15914c5d7d04dc29871710cb79636fff0defea96be53fc2c7df168ebdf66b4de3687def0c67f5ea612a537e024f85ff8fbff90459f9abf37bf1f67f9bf2e3e85e69ded18f8bfbe7574381adacc990865415bf212d9f7dd63a67bccf3bd0ae5c6b8754bf45f1bf1f5d7bd0bf0ea8f796f7fef6e9ee9f3bf75f01bcf579ef650e2bfe0837aeb182080cb757fde35fe71616f6e51eddbe76077ce3fb70f9951dde7da0e8ff9c33951691ca052fed057855b152fdb8afbacd67eeb3517cda94f683d8b0af715371b1f3ce98ba8b1ff175f7de1cdb9eaa8ac77dae6f9dc26aedd726aa1ca5157a2ec765451157b74c81a775979b57ffbd3ed7ed8cc9fd56fd667b781f72c46fe756873747e6ed5e24d239846cd639e7f368e436e71f2df7fde8ceebe26722e7783f875f48dd7a796f9c8337f6c1118fcf9a13b6f76ddfc28cfeafdf8988655bbd1f4539674ff6d5fe593f9b27f9abfc079fbceffa87c7361629915766b34875343b15bb350d35f7470a67f0bff08fff54b5fe0dd73edbe3ec561dc865454af6cef1dd78a3dd717f26cff1bf3f85a3877e6e968b2a23443b2a6129f1995a0e888951797ec1acf3d56f03a57ae88d6a26e59fc9943f1d10ae0b6e43e6e76472a4cfcbe763fc1d199da333967e7dbbfb7e7ceac7bacaeaf9d8967051719004ef742c8a744e80317be75c2fe71ec2e51f469d830a1b87377234e8a8fcdb3bae8a8ffe6cefc2e5b0328e79d1e7f7c6ee7f8dc9bbe6b3db88fb73a0db9e78f40fab5c0a9d453aa58327e1b457dd67a6768b90c136f6b8fbbae2db9f5f36e962e3d4615f6e8cc1b9bc689de2096d3ebbb3de2e6df5cfda97f8f7c1a5be15ba8a330e36eec2b3d152dda587e5d2f9afba3fef71f7837615e0f1fdb73d506ca55dae7b8bf61fc2a69d95fe71effba37bfbd6e8bc67fd853a27c1b1ff9dfddd0b5faf413a1c⟩
private def x140 : Box := ⟨(76,⟨[31,73,367,383,863],[],70549397831513,47,864⟩),unpack2331 260 0xcde6fe9f4f00af7c07bdf397052dfa2b439c76f2e0e63ed449b7961db6db0013e1c35ee8f7f2dfbdd067e61dcfe331eea5ec770dffb1fd5da1e5bcf9175fe86ba7af7f288abde0c726c2cf457780ee3df95722c77a9be7e41cf8da6081e387cfd5f9d5f96783fb70d1ef742fc7f3d8bfc078de0fa8e3fdefda23f9e3e6f6dc777714f3658884b610fc7adde1bb7885e0db22f7452ebe3bf3dff3a2b6954a1e7dba8c2c7cf767bff3ba7ddfb83f0a8fbb3b59c81642bf6e30f517752345dc19833aa42535defce88f5feba22746bf1f67efcfabf8fc63bfc1cf771f378fe35fe3271f73f957b6404ffc7aeff073ddc7cd9f6a4eef6f588bbb790a42ffc1aff137f851e3f7d77feeb40821df7825f38379c7f9947dd68102ff780529bc7ee2fbc659f17d3d7b3637afc67f924fe1b3e49181d8b9e8e79d7fb90edbe2f7be83395a6bc2277e7ff4c63c0dbf35fa6df2f815a3c0e3f80cbb17ddc71dddc46b8e3530d278d47f9dbf0a763f676879bbb8fdcdde4566a83696bf09b6f8f5178afc29cf77526a686bfd9eee0d355a1ebc3c897f7895fbbdc54426df2f5d735dfd83ca5e2ee2f176f451a7e0b1bfe7bfb490bea683f01abfc695f1f79df15f8b8cf685f8bd7cb2edcf3e7e7cea87b6a96bfc7e8bf2d4bf2f7e2edfed2fd4d07e5aff8dbe3baf6f4a3da485f524c73f80c27f8d27b1eebc552af460f763f047e0af513429f9defdebd4da534f867f2cf7f1f4deec7e9b0cff1f28fd3ddd14ed0f5f9eba1bf9a5fb075fea94ebfe268853b8a9592d82b1d0ae45431ea117c589c7aa2cd62c453af7837c47bc574d22e1bf8c25fc306c3b4a490663fb2f94ebc60ff86305d31d9573c0bbe0555e32f0ad9ede6ef60ef015e2b36d96b5f1ee5dc5ef71f858cbf7bed20488bf1433578f22fefe1d7d39edd9de730af5cf06fd0152995702ee44c2cd4cc3afbf7cf3bfe582ef3d71ff10e3431fbe2a6e3ebbcbfd7639b2c1b93f68546f714e9b3843e590f9eb133a3ffba304bb977fbe56765f2a17c13fce85afdba3fddc7fe3ffdb723e2a3a7c5c⟩
private def x141 : Box := ⟨(78,⟨[23,31,73,127],[3,1],137605012191,38,128⟩),unpack2331 290 0x126534921ba40e7416740a741277549c81c622d37035fc376c388731cdb9a4625049e090cc475ec029feebd2f825b047cb2102b8a7c08fc00f3da0d3a8569aa4234c3223aa962ded4a1c8013a033b8810530338db1b825bb86dbbf9612d92c5d46b47ecbb3e6f201f90fe0a8baaefe9ed095be373c6b7c6e3df8f3bffcb7a039c906d825b385b3977eeb80e08c7efce1d7ff17582e3f6e377cfcb3f521c9494325285bcb3ca8ff3bfc5bd8cf06cba289de9f6ea3a5d3df02d37e355e79ecc0ed97e4367c736c7f13eee7b3b734ddf67b3fe576dcdcca77c153de71bc76a365d109c721d685b1cdb1fd4c9ba3293220d9463b4c6f38df1033846dd22055e0cf397360f5cedbc8b75fd8dda432a30b451a72f94e1eab43e4e3fee7ef076da0cd15b45216e78f3dfcf3f55d3dbdcd08aebc37d753de2b4fd2763edec362f8f7fbd5ee3115e5da75ffb8050db6a3bafeef3d333fcff3f52affd9df85fdb7fe6ffcf15ef7ec53f5d1bd4bfe62a9c2fbfb9def575b2e5dbea56ab7686fa9a4ed5f5280f606d892c1f7dbcac12cf7c6f7bfdfd4d28f9408ff2c871e5a0d45e4e93ed94dd1b2e1ca42e6e185a6177d34c3727d179b6ed211bb488dcc71bd684e36facd3c774ee6d241cae9fa7d40c8fda6dc8223f90fe531bc2478363ed0309687ca43c9d45eafc7a63c3114b427e6e58e61ec1aab5f50c8929f2ad4351ccb54daad8490cc7cd81e425f181ab0692bbdd91dfdfdce5f3a7cd73e7a8994b68913d78a1cc5aa36e1cad10ddef2c0c3ed2a5db0fcbbf1ce29af54d04db31bca9ab7c8dbe3cf6846c3b70a5aebc1fa342c71aabc2a991813e20927cb1764117ed52bbf190355490343701a45fc06db2069fb2fa647e0d125b43fae103221a6557d342d54b767754832b402905ce3abe6971da4b0cdb87147f4cf8658c854d1e49803abf4d7221740e4d31ba08233ea3df8c254681eedf9a73e81b2db2a60b5d65bc6d36ba9a446d53ea3f8bf35a94428e4c181eab497da46c6f2bc29f4ebbc3c5b51bca884e93785905a22107d323ff4d2207ea1eca8fe810aa9d7ea1225aabf1eb7f46f29a64aa06c3d509ea126554f952805f⟩
private def x142 : Box := ⟨(78,⟨[31,73,367],[3,1],17288955657,35,368⟩),unpack2331 185 0xf6570a198e66db5014ef8644b0849e3ad0e7c0eb2f021cb60d9d4d7f4141caa51e05fae35b9147ec3f637335cf635fe0017ce0a8cf3db821064d9d6418ce8abb9ff162b574d6071c0fcb7c59afddbd8867f23c2d2fcd39f2bfdbe3611fcbddb0a80ae2b8b3bdf5d1af326541cffa2dd5c26d09e4a866f14ed8246fc5613fd49b41c30bb916ffee80874178c7defc3a5b875f390caec27406f9e77d0bc876598bb8df77d1be858ff213c232bf1b81023cdaf6d6612813a5f96d679e5bd6147ef0ecff7445e7e7fcf7fd9623f6c7b1bbcd71efa67eae2051d102722e0a02f3dbf0b3e40b23fa7f2ffb43f8547db3e72abedd5c42a1bd5370baef3f8a7cfcfe7b766ee7bf8af9eab678521d94ecff02f10ae134c396ee8f94dee071fc87f89b8bbf1fcec377e746dd97edc356f10b6c1206d4d9d83209d7e046f1e8ecaddbfc0b5607e21953d71162e6b7be0871af87fdaf8a8f767fba37c3f2f43f34aefc45ff7fd9d8133d3d7745b67543cf60987f1d1f9a3c23703b5bf06f7885517341dc7fb47a48655a3c7dd19945de16a747ef7515fbcfc6d34cad717bf63be5809f8716fcab534ad7d73af025da9679d15d39460ee7ae317d04c2299585631e013bca4490c5f20a81265213228643635647bf5b84aa859500ceca415370d4c1882499a83170b62db91237556e71f3a71fd9f0caa2f29085b808f9643ae61fc05569aa8a9a6aa52d5555864296c8d013962a⟩
private def x143 : Box := ⟨(76,⟨[37,23,31,107,127,191,8191],[],144139220497238353,58,8192⟩),unpack2331 178 0x7a9d7a3d1272c0d910f22dfd370a024d954dbd65f3aa4de17cf7dc1f6be86f0c87d078d7df81509d0fa39e1d01ac362fe638fac18cfba6bfdb6197e5608ac6dcdf178dc290cd79f8b1fb0f08dbff2ac783b382ee8cdf36db9cbafcc77b8fe7dd35fee5ccbf7fa8bd19c40b8dc298e2c0cda183be9dc755cf4ff351d87c2b3b19e27aae7b7869b9b670f2a95cf6f211bc0c7fd80f0362fcedea361d76cd7f157ba35c37fe0d32a6ad0851e10b3843f90cf0dbe3b3ca3d6e6384b3bf0ab796b3842884aa5d95e25dd4f34e7c7c76dd10dbfadcd197667f6e365ba3f7a87664f0dcd56583d4f5dff6c417067cafc2a708237c5e61fed1fca7f088cff36cf36ed31c6effb72ebb8aeba5fa5cdbac8c6ee7da15a6d8f1b67da1dbb42d4ed85851de9a36ec38d864ce77282ec39db85c18a30eff4ff2e0f9ae6b2badf947d0fea8c2abb2a8e73d3fc7bbdfff45ce7e368655043cac0deeb4e8f69974020752552b2f95365aff08ae907167b879a77dbd46d18f9d7be7e390622bbb4c562e34cd79801ca76c6d71687a7e7f9f29ebae3bac633665e97177e2a944d845ffe3afd870a730b1f65f122f1a4d3afa6f3de6cf5df4c8f743e2f8e7db3bddf19fee5208d615386a6b6329ac1d3e3d56eff147ad5cbe09⟩
private def x144 : Box := ⟨(71,⟨[31,367,383,8191,75181,109567,131071],[],9903553747225033201589293789,94,131072⟩),unpack2331 202 0x5b324faa65fab7917712e24b3f7408d0fbe6b2fc17cec763fce9fe6be76fbb9b4adea23853f0933f7f6568e1c6bff8a7dd3457efc51a7086ea3fd982f3df3a2bbe287bef85cc9381cbfe38dbbfbdbb1fdfe7b79cf7b853b81f73d457047f1637fcfbc6e08f3cefe7279def2098dd82eff9e7020e8fe632f21ba3fe1f1f6f41bdd46f047ee8891ddf0a3e1174d0a7f97bf7e1ca30e779b7ddd6f63ef74f5f0d796841d8fe5ddbcf1f8fcc39f543f6ea234c2568a2f4e8d14ee9ecd79ef79def3dbcedfffe8dfeee268dd82847c7d0411f34ea9e7abe3c40bcf51fb7ff327efe2a2e31ff3551f17a67c7d7a5ff0bfd3d70d8ecac5ea12a95bed3c38f8f702b8d799c799cf79df1af7a69eb04c6d2be0fe6aefedfe6ae8d1eefc1bf1706fdf80dce12a5fbbe0fff0e0dfde6144d8a43fc53bdd80e6efd8973c04ecb85f751fd8914feba8c6954aba8fd783fbd184a3dbbe8e0ce08aa56f50e0fc6ebdc37c3b7837b720473fe0afdb29231f9ea5bedc26cf505102a950ce35f66beea29e7abfb8bdeeebd7f7079b3bc02ba677c6bde05e2dce08f6f6ea2de74052a9585e2b7a016f58835789f77ee33c3cdf3d1f877d9f701baffa1857b7a8fa02b75f965e189ff8ebb8fc7ed94be3e70282453d7537baef44bbbf0673b6ffe5affc288545df83dd7c2cbf6dfe4af36affc4dbaf06bfb3dfcdff957eec28bd144e82efe3ddf42ffc387de42d556bf8baf135ddef0a3d09ad4b5fd413cfde7445f87503bd6552a1d35bb05ca023f8aff8f7db057f9cffe57ff02fe0d03bfb5ff9bef4aa578706fdf2847f9c8167edbfe33dfaea378cdc7bf8cf1ba8efc533f785a4b55797bda844532a7ceb51b4acb422b6154b56094259ccadbcf818d87377515e7b3⟩
private def x145 : Box := ⟨(69,⟨[107,367,383,75181,131071,253951,524221],[],5070616812255250271057674745219,103,524222⟩),unpack2331 281 0xc9131ae97ac7beab6822f47e616c3ec7dc3e8fdc8fff6a48ff182f8eebd2d2fb4b5fef87288a7615c1f71468af585ff7413735dbe8bf9b87db78deec37e7e2e7be85f9aee2bcf60efefb822d3efbb72ae7604ffe0c0fc3a9fcbf90da97bbf407ff8723f3f6eb0c86dbf68458eb8fda5d71f9f1b7e52ddf84ee1f60eff0ecabdbd4288bbe98bbef2dfe52b7e0778f9b3e1d6efcccff9c7cae6dc4b8bae191fec25fe1b3f55a08763bf99d8d16f28b487b5bb1510ac9bfb705645bb08b8bedd80acb5d84f283208239588268470a511afba28b33dba792af47867f6beebfe81f7ff4288fde74d7fce7ddfe8cf57b411fbfcdffc15fe3077f81b77c14459fe9967ee4421d7def823fc15fbdd88f0cfdb011f7afb01ffcb3dfe5d38190cf47463ee4f94e8f733db49bf0293a3ff458f719fc59fb2c440f515f90bf17fd10be69dfe9afe6c1df60969fbf69b54930cbbfebd01bf8d4bfc15f9ea61b43bfe408a7db86cfe2e13bfbc78bda77b72155d7e03a3fcdff8f67fc0fe4d977ee2f4b3a6af7fa5b158be02238bfbfcd7ec23f1f9407ce934f280773b05ee705157a74e867fc5831e3ef62059b0ce7b424c53ff2503208bf874d8667bf983cd7c574d7dde511c5f8b9af8ad81c4dd146bf13a22bf1638bde8b9aff45fc6af6e2a5b2a208865340202ae5cf23e35baf1459f9af9dbeefde2f28fdd0182be1c0b8acd5c3e05fa6a6d2af47825df8d7bca3c5f0182b35ba6b8f59e0585ff8d7702fe2ff40faf5de3e8ad9cbce7b5db851077ef17a2c5dfe8b2e2e33c26da83a8a7cdb7e132897ba3ecfeee8de8be22aedffe2c0467e17f3595fc5c4df3d5f29689e6bbbe8bf8b1bfdf3ca463f7bc0b8ff3833550e4ad7857704d7fe408a7fc15f75e13bfe4d9fe193bb8f59e8208c457c57823fb9a76fc2a3a276f87326faebddc4ce3ba6cf5b7becd8a7c5f008c18fbbe2b8fbe57ede35dd16de0241cdabf3da979ec7671f17d134a1e52c3bf179fccd0f9c2ff1add2ee587ea583a2bae26bf3b077fbd01bf8d0239f74657f68f7faa31d8ee7bfa5bba9ec3ffc0eb9fe9343cbcc6e1bf1b809c516eb8a345babc8ff759efa3833cf774b629850ae068e20aa2e2e6915d423c53a9ec68a7e23de6bfc3a56efc07e1e5ad1d8de7ebcf875e5f825fe22fdfbd060e15f84efc53a9e87dbcfd70efde2ae8a616158a2ac25e14b060bf05703eedec22e28fedd77fdd3d08f8e101e72138f7657e3c525db13eecf62bd6ecf0205fe05b828c25496⟩
private def x146 : Box := ⟨(69,⟨[367,383,75181,131071,253951,262111,438271],[],10384619346610909866724039067729437,114,438272⟩),unpack2331 280 0x16b244c6a84b6a81aff2d2a7fee6b4cf54bcdb857c5c676f29f773d339f7cb7f936fbf8fe97f1a1e7e6aa2f34ec7c566da6f8a19978e2ef4c877c383b1f9da56a078fb40f8ec1e7ece7eeefe8e99aadf4b39f0d3fbba611ebf8319e45ba173e363de9b4c2be06cecf456e9a2efa4b1f4b4e09ffcdddf89b81dbafee02b86fee1d66b773d35dd1de9b0ef9bcf7da73f745c6f19f1b5169863567e77779ecc7acfad353d62867378a356df0731c5f469f7b367c2bc7f9f8b97d14fd9ae6b9fdc3fad965b573ce50ab03be77a3b8161b1ddf545d9ae6e7ac8f17323ff4d1158bc3dc6bc3f3fce7bc8ff2affec1575e8a35ccc62f33ecd7331ff4d96fbba6a182c564e9a462aee9f5ee2c4cba6b99c7d27ef7d627951282f9a0b128fb6c0faaa10938be6be1f73f8f82b71c2f8ddd335bb4463dd3c7177b85ee9adef8aa5478e7f97fdee8a6dde2f0dfdd12b74d7e99f97a1dfed21b4acf8fb9e59a83d7b641f7bafe97fe55fe5ef0dbcfe55fda3df9df1df6aa5c1d45381d95e7bb816791609d1e09cf6abc0ecfdb4f52cc1be59bf98f96791f9bcefde335cb3ea841c954a69ec1537fa6b76feef7a22e3fd8a2fe6e11f9df3c86dbfe2e228f8b86cfe94f6deda780973dbafcdbb1f63dff1838bb99f171f359fef0e8aa50285fbdcd62dde2f4d72f17e83317fa263790afe3fa6baf73df468a7747bc1be756de11fb8fb3695747827e7af7d17f77447065171de9b9b4a1ddbce83e785eee7a1bce0f66dfd73b72a5f30ebf96a6ebff297fc277f81a4ef3d7aa236d162f975f06fe35277cf7ca0f5157eb47c7ac50e62c938a356de814612638bdef835efbdd0a3f6902299f8077ff81fb79fcdfe3958ffce05f35feefbbf178307edd76fca5b6af0ec8f17f0247e7e0fde7863f7b35fe08bbf0183f6ebb7e52da0bc18377e22967875db856736df9affa28f17f91f8ffe2aecd7bca222b17c7d71af8fb77895e7b5af77c15fda1b3fc367e184dfec46b0508dc6bd1fdc6bcae6bfd8a3ff837c25eebd146bde83f8c5f7835ecd7f83f8ffc19b865f96f12cd37f43ff308614cfef51fda52fc684a025d350ef4b423756d718ab78be29c379f49dbd35d462b2ba422315bbdffdc5805088bbe3e0f1e55dc795e6b762fe42febdc5c020d74d7f8371ee89bf827e20c713b341e2ceddaff3a5779bc0bfc3b2a37ad26bbe9e58b0e94865062fa7a8b09b17ec429b1e09⟩
private def x147 : Box := ⟨(71,⟨[107,367,383,8191,75181,131071,253951],[],79228841097900990174436762049,97,253952⟩),unpack2331 291 0x2d30a4d15a13b4dc492013b834daaff1832affd8545817cb73e5572d441efba6f296de5873c81b6b23f6eb4dd9ed39fe3b8e0becf3a5ab7fe8c2b68aee8b0371bae2fe35828ff6a5f7a2f95896472fceb87da94b7f98bbcae7534048f5f2c11f747d13bf808c7ba9a18f79c370f2ceb6cf0ebf9d35ea086546c26823f2e085f52c1fdbabd6023767b7823cf0be3dc19b0ed47eeecf5ec5c7c589b0e6963f8bb61bf9b6ff1b9447ddd7147eeeb16ee7be8b8f744d8794b1fc5dbefe7df8f8be2a033bc9131ae2c1a55b5d76b681975cab6b50b5cb572d48f1e817f5a28c55eed1023d62fbc0ffe34ef89dfb1c33735403b9b7367e43aff1f817cfcd9051fd696e411aaf6828262997ad489a6a110593a96b1a39ed540c20e7f67b87f9f7bf1b0edde6b161df78adbe43b779e86e3793d960feb9b07552f8fa08239eb0532be8e14fcf62fa29fac69fbff3d8be31e7c36b69f013fbb783ff90ebfe3f18315e5b1c19e2e128fc717c343bfdf0763e57bd03ceeffe7630bdf35761bd35cfdbaedf9d7cbb4104ff2d0a299fb3d47fb3ddd100ac4efe8855442d9543b8bf63287fe3577efe43b0973d63f45167f358bf90bf34ea286fef4c2299501bf78c58f04f8ac5d17e3559fabf36be7ef7c562e31ff1804f6ce6cf1d94ede0df90ebfe3f277ca76ebff0d98bbde8be3e99e0d59f9dffdc545d880577fef8eaf42f17bee08c7f60a3073caf512994e969837f67cf7ddc7c0b107667b4657183b51f3012f8fe8bf1b8c1fc7f277741781bdbf3e757f2cf71f61f73e17b7c367f56da95831dd87f9267dc7277e26fcc297e3f93b90f6a5f1fd17e3718ff8d7b6f816bfaee7af288613ba2c5f82a3750ff3d84bfb05cfda93bc1606c7fa083eeffb4de3ba67f01fbbd03ceab16d950448f5bb031c19446bb714496fe09c6f86839f0ebcdb720f07f96bff20453bb8ac137fe136c1f8259f0ebffba21f3af7c28b79d839ef956cfd2cf852ff0d9ff09dc22f6bc1fe7b09427b75eef88bfca5fe34a067fc451fb9445ebaff28dd8c208605880536275ee8a4363edd7146f7dba86eecf4378f8a76e27c9d4d50ff03cee2b725a848d5d86f4578d5dfe0de3ba2ff1162efb95aa6c19097de3ade9ae3f61f63777a3073b7c7b3ffee3e6a1fe05e3e1c031fa063f2bfd83bfe408a7fc7bff09bff0d9ff09bc7edd88163edd35a43beee7bf45f63dd17cefc45747e2e6ddfc5d1b82194ed16f158d4141c589dd41406b162d4913717d75034dafc9a0694d506fadae5d569a478f5dbec4ec56f662c62f2c4865d7a88aded46411bde2141c5c5f45852c5a8⟩
private def x148 : Box := ⟨(72,⟨[31,107,367,8191,75181,98047],[],18889653560307832873951,75,98048⟩),unpack2331 282 0x1904d5ac93b71d985509e77f0271a2e00e792f0f45106ceadf782b3e167e2ea619f9fec46ddfe9a97f9059e16a23f0bff44e1f9cbc98bff0fee375df8afbd1d1a39fcb410839ffe885e016552aef823fb7b18fe5bdf6c86e887ed543f8cff19bff637eeff467fbde81b046bba283fef352ff8efcafcc5bc87ebb833e6bbb15147dd141af5e552a3123ffbdec460e6d8671fe3f0da335dce6efec288de09fcec9e1fc02c3bfe2b94e1e73b6ffe52ff1ebbee08f19c7f31afdc5deeef13fda2cfceffc0ddd66acbe42d4be7326ab6e125bfd412bff010bcf1ef61b1f1eebc1ff1b9fe3767c394ebf9852fbc5c0b1de74f8f516f302a6e1b4e51fff3db6e5dbae3de7bb9b4db2b6693c7cd1bf62dfb709ca6b77fe61a3dd0cf8fdd83b784e3cd77699aee9bee8fe19fc3b3cedde38bfc0bbbf4a796abc778fc0a169da19bb6ca3ed8bce79070573f37865be43f3bc39549b357904b7d27fe6bd8bd4bc5c1820f8ac36f1ac717f9658f719c78d8e2e6aec184aef3e3ce5f96f3f8a23fcdffee22fe26fa2ec163f681a95f00edecde20ae7e7a24ede4b39c3cf1fe51114ebde0f9eee0f69cb6f9bc5def501689d6f14f7519fe4afee33788f7ff3c33ee6ff7839b6d736df75f148baff19cf7efda59a45dc64629d735767b9998657fc47ae3cd7e8d7b68fc1fe77c07c7ba9bce5c7b83f995e34bb79e79879f1fca3f184a9b9fc33bbc191f87f8cfeddee21958fb786ddfd37a9a12defb4eaa2086563bbc6b89859fd9be3fc67ed447f2aff8f5c7a457ae1f4520d25f8f690979cae2e8d68b16d14800e7373cb9ed7a28a31f767f37bfb4887c7dff0a2171efbbd63fc47bff96c33b5cdfe59e8e8cfbbe708cff7f69bf3cae7df45f148baf0fcf3befe4be36d7c959a017ad1fd4bcef80ffc07e37d7385f77c0b87d14f995e78e7d5fdd4dfe55ff05769ba36c2a5e1cc93fe3e6056e437e60de37cabf84beebe0cfe6eebdf036e9421e4a42c7edf979a3c3377da613f9ba3f97bf1387cd1f858f74f20e7bdb9d5e7d53d6ef029b9ca8db566⟩
private def x149 : Box := ⟨(73,⟨[31,107,367,383,8191,75181],[],73788461794832070239,67,75182⟩),unpack2331 276 0x2d4aadb200a77260e2c013bb4db39c7e36fccb47e53f744ff857e23f069a3ed2f7612bb08df902d9a4f96bbab1bafa5d94cd90b02be6bc29d4e2058fc6aec7bc6b26cfa85b8af9af4c6fafba9ae191f367ded96bcdd6f77395e7bf9c9b77700bf4d6cf6e5a8fbd2efb97810da190843371efaeff8bbfff628defbf1fa1613d1cb1753c6e32d95cb5d216b9c7b0b9b4f9736478fc4f1f374ed47cc3e1d7f5e9db81ab77828a776a8597f14f69527fe1167f19e5e3436e1e6d6aaf1d7fd19b9eeebc8273db0ebfd7a99ebbffc6776522b1bf1be485a5279bbe4acda54f6dbec5fc2db258796bbf65ee3a14ec7d8d2b7d4aaea29fec36930b56436959ee91ba832d37c84b4a9e14ee3e054de7b2bfdaffe6ffeba2683695f3b7b8fc235d18714c702c0d65fe055fe79f77f466cedab3ecaf8ff67db97fceafe6a8769ddbcfcbbc4cc7ccf8fc67ee97fe55ff055d56522b360d943b4ca8c3179ea0cd7379037e9ecda7e40e35d1b961e72ad3b8237747d8bcfb4cb45edd4d4673ce819ed97e0d2e8d13748bd5544d330c6abc279d33c855e76bcebcf690ebfb32706a95ff1ef745e35fe73ff8cffc15f8fd2ffce7ff2af82e23c13fe05cdb2f8de7564dcfc09b7bc7d8be6019d8219528ae661418b33069efda44c6b8ba9a5ae143357281f5c369893439d2219469d87bffda9e45dfb98e24e156d609def1f9096f8c9f96bdb072bec1e09c3be3be3cfce57e151ee9f9f57f9563eecedf39fb79bffebd04ddbe3df304ffd93e3e3401fcabfe05bbee39f0f1f362eef437dc732effa9bcecb3c7a8cb5781dfda097ee88bef1b4ac3a7013fdd09df2d978ec8171365d509a0fcc83afef1bc37cb77e3bd6c5c6ee2fbe265df97e7f9e3cafe104823ed9fc158e0b7eebe51bffc9791c35652f906a5f1702fe5ffc4a2f822a950d3a19fe0349067f874b7f89277ed94b5cedaa56bff20453ffb057ff41418209c8bda80dfaf1e05b836efd0501bf60841cff184ff8c25fc10cadffc209fe6ac7ba7ff0432a6853fc21d9fc6a51f767fc6367f8c761efb661619cc2fb997bd0ec2647d7797c7d0563396c965ee1d8daa717e2ecb35ffceb43b2a69c⟩
private def x150 : Box := ⟨(73,⟨[107,367,383,8191,37591,63487],[],75559199758582629385133,77,63488⟩),unpack2331 173 0x70765713592431bf549e5a0efc73be3926cd614065529af3f0a79835f7cf383dbc2fdd149e1683eea29f3d35f3c7de9d7a5ff0afe5fe6e7f0cff3cfe2b0feb933ecf9327e30414e97e3c3fbdf9cb2fc2fda55ffae851e35d747fd34265040b4f6cd08f68d96e18f6ff94824f174f9ea3f7be69850a6fe6fe7a8fd9da42ee5b6a7d1ffc43af9ea6e655f84fbee5a0aff9e4ffc0fe6eefc9b69f9fba30cfcdaac8336580de5165a7eeefd1c15a7d5e5a154f5d0cb3cf0df9daaff2a9ebdc13a1bc1be40039f9c79e23bbcfe4a74bfa184a7c7930590f6e869f30af637a7f0cf1faecd87ddd835ddfd14eec39f6057f6059f88ffc503c24213d9d8f767eec53e7bfe5c237942d3a23fb8b2f1dd287c2d2fbbb8d3c5df4df28fda5cde0770995ab31bba66fb657fdb777e347fb17361607a9a321937e9d453b73cfc9d7e35a6c8bc0fa37505bd460e77bc7ddffc068114fe3b3f9d89b0cfde4de1e73b55c2767b8f77dbffbe1c1bf8d4bea9fa69404fdf874577e11ffec253db561dfee7fe1b36fc26eecf6f02e3656b60fcb61073fdefe44bf6d26f963d77e2f1363eec4efc547c8791fc549f6dff9bfff1108d916f020df1d4cfcf93ff27fbe3e0b2bafc6b1427ae962bd690cac4362e5e22453fe05ba2af7c28f9d58a2dec54296⟩
private def x151 : Box := ⟨(73,⟨[31,107,367,8191,37591,98047],[],9444952407995793426061,74,98048⟩),unpack2331 135 0xdb15031f3264f967124db3abbbeef503b2a3c720a1b8d2cb3f196d2149eca7efe52a12fb457f98d585a096dcdfcfabcdb7fda0097f2afe66cf8609fd56a425013f9895bfe23e77b2c154afd26eea78c255ea5f9b6f9a0b81a9ec567b5e0a5db8c25a9ed91bb181cf5bf1a20df25bf058753ee371ab7e1cf2b8fcf3c3cfdbcfe55ff04d18f74f9b6c9cf5ebb7a1bf989e55eb186940abb077150ebd820d8bc7f42fe1b3dff7b7a35f747067f1af70f83f8f788aef8f3f76ffccfeffe1b27edd7fe3d83d3817f8ac49d7f73b732573c8ae30946d2a5e7ca862e85f8093e5fc2edbc7f09e1f34cf6ecfdef886fba3e41871766f9b5a9dc53e7afe6efc2bf8f7f2bf3fdf685dcb4ae52c0fbfc0ddbe0cca70f3cca3dbb707653bfe3d14f4e9ede8aa502ee0ad1490ca51da1b7cf92dce3b4ba3bba5bcef74c2562f3e2e97f4cddb87f0a8eeb9a387dc4bfb8ef2b54cc19f929df1cc86558538b2eef29a322a45e6b564d0d7fcb79f84b6f8caebf1b4a05fcb6ad5904b6960dc4355b4c2d70e36aeb8e2c20a27462b8296da1f9cfab1bafd95⟩
private def x152 : Box := ⟨(75,⟨[37,31,107,127,367,383,8191],[],4611962889212911481,63,8192⟩),unpack2331 306 0xa90a57ea4afc598729ddc65c4b639bbe91af987c3b857719fc73834a7d53d765ff2c6db9ade85bdf5ea1dc1dd1fe0ef885805faecbdfb16fea3bce71f94fe19b45219bf988fb7e41de7bf86374782a94c276f40fc29edc57fd1cfbe5bc77c69bf9bef40244ec68bafb5392681827cdc743d3a7f8c9ab7f0777bd80ff199f97eeec07cd00c7fc37e7d7537dd8a5dc6f0dc49d7eff81e77fe4adb62c31fb8d7c2cf1fe4811fcc7c95f677e15ed97f88abb089d7bd1c09145efd199ebb20fe58cafcd61e612af58fcb2dd3d1579653e5fe5fbb3d157a6b9edbfe2b82b32b5b27f8fd0bbd63e1af696783b181c7b7f3b227bf3cfacea3cc7e5cee7adfda077f98763fbc7b9f957fcabf68b27b7777c37867f1fe7e27b42ea3fd3efceeef3ce7baf38faa043f8fb3ff029e33c7c0ad1a865b43f856d094bfab75e33f037f963e2bf3dfe7b40f88522be1a9c25abc7ddbbb7259be6d80dd9d18ddcfb06b73a71bbece033a053a013bb558c96b92d5c7f6ed849bc9f8d47f1bd078d59ed97c51773b064aed42ad1535fcb27d826bff0da07c6f3e7bb7992cfdc8f3de77c0623d47b7c1bf01a97dee8847d1f0577899cf6bfb41dd4d482ece17b7c76546f6df6ff171fdbff8dc7fe3745f6cb587e351f7ba31678796f879f11fbb7ff8d4bf7445fef97e352fdee88b9f5cf5158274309535f17e37f35fd76ffe36d7fe253b07d7fc4affdb89bf979d35ff458fd3f8f62b17c44ec51adebd43f8e2ef181e5bc747e96fd7f9ef22190c9aaeb8ac614c0837834abaff2d4a3fe75511aa8af6242951e09c251bbbb0a0522b2d16162a1534ab6825f2215c54cc326f9f9ab1a2dec52b8b67f92dcee0ecab9867a69af340765431b484b8fcdfeab81e5941bcbe7c9e68f0ccb0e7bddf8f74e2ec6db2e6e7f31bbce345773f929da2ccce61715ddd3153c5e687ffe9699b4d2cac771e87a77172d6a12f1f960df796dbe7907b53ede778baf86b6795af177f8add7e9b9faae9ebdc128f6ba3ee55e5ae48da133c3225961955ae43e56bc5a2cf52f96c3c8eeb8a8a41cdbaf1a2dd1485bde3f62e1ffa7e6e7decfc2d10ed359e3cbe6a3f8762f6c8983bf2a3cb044f6b50b536ab090ca8d8765414b6156f8b600944355a6a7e19372730b43ed9e7cf77585c8290d4ddf10d4d51975343f6a2f95946⟩
private def x153 : Box := ⟨(71,⟨[107,991,8191,37591,70351],[],590312032307945122579,70,70352⟩),unpack2331 311 0xe5a379646c31a36d3ac1c6d6ed2385a56b64367b9947ff63f4ca21e2fdd85e35efc6f2f69b6f7e744686d2106e769ebb8d1ff7c09556bb04a1f32be305fda5dda5de68f90b5a47e6d7f0a211eeff1fb5d8635b2834a6cffb7401c51c6b09a45cc437461373863ffc5ddc69ef6637b53ee877c6c6f0cfedfe27ca47f2f4f7ceca15eb09d01c134eff7f177ff8ffe7e3096d9be4335ffc6edc95b9b5b32a28aeb3b660e8faeb9ef4f7ced41eeb0a201cd3bfe0fc7707fdec40befc67177d38fa67defd10ab53768a4bf8bad3f3c6bfde0bb88078ac76a6cd7c3f8dc67c95f34ece3779b145b07b7357ba9ede05145baccdcc15e3dc1f9f782c7763e3edd7341b23d4d03b6a940649fd747f8b8c68269d0aaef3df3977fcec348a62b747de7ec01ba11615162ea1470ab8fe6df98fcf67bacf4ff62ebfdd9ecf37bebbf960d1ce87656f7d13c13a9f4cf850662ff69136683ea9406ff70613a26ade7e47f48bbef3373ba8a736ebff5d8e69fef8bbd3c7d99ec1f3e757f1af736d64fd5f9ef9fd5f77d597c3b9fceafe1d2b8291ef9c1ff9b1cdbbcf5659fbf3f7e2de80f3735fad7d14c7f4fdbc47fc0bf8e91f8dcd7eb4d67fe67def9d7e7f7c7f4ff7c62fde9f8d5d99f1d23fcfba30b4f86905dfe80a9bfcd80f150574be8a5b3d3da7d5e7efcfefe764f9ef4f2c5e1cdff89be6cf5c8b00b7c78815ec0537f4d5d87c7e9bb8bd3769f936ef7746143ff618283fd8eeb36d3975f1f597cf9ff1e7f9bdfb7cfcd5fe44fe779ea7e76f53cf8c584ed152ea2cf07e7bcdc5d74779ed33fbcf879fb79fcabfe3f417d860ad22f3b45a7e767a1f8f35f3df1bbe7ba3d1b81acbb8051b8291ef9da7f3621e2b74cd5bcd3d1fdb7fe6ff847b9fde3e75e0b8b80991c5e667f78fd779ee81587f0c8a1fef1d43c7e1e3e77e79f7b3e9f17799febbb1eac7ccb6acba8a7b4eea7a377b0c8ba47759071f5d78f9905a6f92c1a77743b2b78239ea753ee9be47be76995aa94f6cb3afb6704f69e0af1fd76790db7fb5d493f9bc3f2f23fcbd875fa7216f33dfaec7e42df3e9abba769f936ef4325abdb03cffb1ba877477bf67f3b9ed2e8fa7d7441414584ea2e726c0eac5e75179c90556fa59f430a5c5cfeb51d946a7e36ff7b06df191f6904e5a2747de2e39fec29d19769aa1599c9be784bce854148a9a1aa4d0d15e815ec467f969ba⟩
private def x154 : Box := ⟨(67,⟨[37,107,127,733,991,16381,131071,524287,1572511],[],166153609286382244727214101866275121,118,1572512⟩),unpack2331 212 0xa657c7af5e4e9c1c85454309dcd7a2b0ef9a1ce6bbb366bcf4ea4178a8970afc412ffcdf75cd545dc76544bdef8a8a7ef8a52fb73e7766aa21dff52f63ba5eef0597f370e7efe3cafec4c283695954a9b14f17914c253b3649f0ede8fbe69d8bf89a2bc5c3b283e552b17c1ea5be3f62984acd5c7a8e0cf3eaf9d9efb8f5efd3a3997c25a941c984ac5f17abd3819ddfe88bfbc3b7f17e26fe4d818af82a940a783387b75ff86cb7c2136e8af82a940a6c539aff83ffe3dcd7fd172f81d0afe03517f13809f7be13bf8fd74e0a66d2b3575eaf4f0e76f294bbbde84ef6fd2f3e97ced2809e5ecf5df8e6893fdee518fbe1bb7c28271ffa2ff03bfe3dff7805f1ffc63ef417f9c63eefbc029a14f877deaa14ffcb1ff1f155867ff29013ddf704df8fd74d867ef34e829b1ce3ff06fecfdbbf01f77ff28cf875cbf6ebfdf80dc7dd3c199fdefba828cd0a6472b3dfae9c14feec4d0a7bd62a14a86102f9b4ac5cd029b14fbd1afe0a9d14f702fe89d1cf9f6a21cffcb1fe7626fdbca51867fe58ff1f6e9e14c7bb8f04ff1960edcb5feddc135bc0ab751f9aef1f49b984a35febc63fdbbbc65b90de14ee3f15dbcd28f17bd17f8d78bc96c2415e37137e2f6e4efcf7eba6c33fc9b1dc570432947f9d4aa5466c33dc7b7af92e54e867e3f6277e3bfeefc0b1ffa28795baf8ddbd1e199fabc7e60fec5008c2549b7814561c792a6d2a7813c7b448671028ac7dffe35ba3eee8ae22c93ee35bc1bffa143bf8d60837ec2851f1f7febd7954a74d777e37ec28de90ca707f3dfd75173de6b0a3ef38c7db9849067eecf4e826efc45c5ee09c63fcb652419f76288c7fdb24c3219db5fc62e1be755dfbde97cb61e7c6e8bf8d4bf69d61dc6bbc1beef1adc1b3e4c24df9563f8e4329c08ff2d9585405eefc45ff063ff9910c85df8a93bfdc886e8ae3178ee8ad3eaeda149d873e7e81f7f9567bdd7d0bff2af9ecf1fba2f9d7fe79fcdc3cf57e60fdf8d02c5ef47066efc6bc5c3a2b86bb8f17d7afba307375ef80de3e63fc751537e58345f8dfe7b09e8bde88f04c2a3ee9b0cf3f910cffcb1ed57cb5ee05f13c09⟩
private def x155 : Box := ⟨(67,⟨[107,127,991,16381,49141,131071,524287,867871],[],166153523498153018970490707597381301,118,867872⟩),unpack2331 120 0x377ee4d7ed5d47d451a7de8ca6545dd13d19f9acf2d2f9234c776117cfd375fc54f510bff8508c7e7fe5ff1a8560f82fa20bfde1d30944df8f9d8a24fc82cf9ebc141b4abc8f87fe8effe6a81ee9aeffe1d9fe1d2bf7876f4b7d3d77289a70cb418f762b7ff1c52df8e28bf1715fcb52ffa38a5b1fc517f86cfc5c573d7794d0a7ee552a2e23953c39fcc24853f8e296fbd1c54e0267b72940cfe612619f85a498a4110ffd83d183f1740c7778cd6504e8267702fd9c0cde771f731e3eeee63e3edd91ca9e04cf61c87cd9ffdcdb0fc951dd73e69eff69ec91fffcf01f3a3b90175827f0cb7e07613ff03f89be77c4d1b82f8c934c3bc26df2de778fdbb9854f7ee6da11dcb5d1bafd3fd1ecaeaa5e0eb8fe0376dd7c66ee113f176083775e21745b875f3cec3fc26d598be66cfd5e6d909e6fdff57041efbd4ea6ef288a2bed1bfc5ff48f04db84f5f3f7766bcd6f5652dded613b8ec85052dcf7c48ed853e6d0b50e5b76fcdf3fbba6be6f3d5f96bd⟩
private def x156 : Box := ⟨(68,⟨[37,107,127,733,991,16381,49141,131071,524287],[],5192303592116118671436974482093051,113,524288⟩),unpack2331 274 0x2741f68d4d1e402771a1da0e9afddbffc3a5bf8d4817499587137877dde837451bc0823cd6561d2df174dfb7bb44d8e7ebaf185f1f8f83db31ffda162c6fee35f5de08f09e4c73f9bdfc6d2fe317f217f8d1277e33fe6d7fc85f887107cd7dd35f5de9c0cf8c331c3f227fb42c588b77f46bf4d867cc9b930c87e6967f02296cfbe2df51fba162c277c6f7c5df70b052d92e15f1f744efc0bc06f6cb58ffc304bf2c4b7f2c4e027f162d45f3575463ff2124199fc2ff8b1693bc5c4aa54c254a6c331fbaf53429fc3248537b8dc8528aa54e0e6f46eb5a6ff2fc6eb586fe42f1bbbd166fdaf0dff216cd2bbd0b2a0a1b4a9e04ff7a80463feec4d0a777dc184a0de3d3cb77fe697f2f63f7767bbecda54b536290e724fc5d3d66bb7b89b874c254da55536198d166129c552a6c538ff9d17fd868bf8cff0c9214feec4d0a7fee1a6cb3fb40beaf90839f1e6f7bc06f9f282900e0be0c1ef7c0477788be3f9d3c09fef723e1a17350498a72a95f79d3629ede683dde25bddc06e7f63fbbc183c17fa0c7f05fe8ab04c60aede514895bb309526c33dae02c8ef5cbb2d6167d05f760c78fb9e41279d82de0df8aeee0fb75de88fbf8c53f0a53ddebf817e7ae2a940a5814f6e36957a0ff0e57e3ee76c3c47f30bbd8b805845def4617ffac5e96fc7e2bf7c6f288fbc138238eeefcfc3aff9375fed297f689c04ff25d70fb52e42d2b5fdb297e5a9071dddf87cb41db70bb0679b5f60a285fc1b8e5706fe697f26c0fd8dc37c4158f17dc4c2c6f4a38faf6dbf7addf4aa540882c3af5846e3df8da55ea3c93f1d951789bf8d5feec06fe6e1e3f3a5ddf1f67fd750510bf8dc1ff805fcdedfdc3c6eefff241dfdf71361f6a5c77437f8161f9ebbbe2f4786510dd3dfa1bc6ea37e6fdbabf8f3f3d5f9dec161de28dea2de9c118bbd3e2e33f8cfba7bec5e37620fcf5ddf178376fbf9eafce27ddf722d850ef17d90ca874aa528019dfc79af66b20955b7d8baf4f3d719fcbee3df9bfe57e3b83b7e3efdc6e058f753ebd1dd8fdd42a2cd5c7a8b78d7e12bf1baf9fc32df9cfbbe26f9df00b71e45d3b8f22bd8f8d86acf469dfba62b0ecd67dafe2e3f4bff2f71afb7bcff6793a6853aa0656123d4147eb45c40bec63edde31449f3809f9d8d9c170d2d2dea0a5fc4a5bce1d7f2cf7fa2e8fbe7d07e60f7f30bfcbdee8de96fb770083f771de511de77f6fe3f9d866f3aac1aa6dc84f3b64f7fd1b837ebbc06f8f17296d78dd78140a8ecabb7b0831e07655d7b098f9e8147cd4e2af5d29f17d1a3b9afb4c7ba9fc52de6f⟩
private def x157 : Box := ⟨(72,⟨[37,107,127,733,991,6143,16381],[],9445411882920355088849,74,16382⟩),unpack2331 297 0x3f015954aa3cadea29cf839096d92e8c0ba3d778ddf7f857e1c97d1c5716987e602ee91ddd2ee3f19fcbe3ef174dd35d38fb6ccbe54ee56f1a613e0e66b8b8a4279951f9dceebd3efdbb1fdef1ff83606e8a3d79db85b28f523959eca3d1849fb3bb367a877de9357503e29e03ce9db92e76b79ca771b9767f8552d87140a1df7c57b1538f9e24d0fd458e1d95f5ee33094abb4216515d78cde7647fc74f20b5f6b51ed3c5d7f46ba9efd333dba1ddf178d7c315fb4d19f1be379c7c3057f77e15f749bf24b1d7c69fba7cace0d7b911ef7a9875d77f67aefede3915daa174f51df7efddcaa5462893c54de55e82a951839cda56a92a1d1a49f14894094653a7433f719ca80cdf3a2a95fb046a9be43ed85e1cf3f97fda8e71eefff1fc3b3b9dde3e6552a2b43957a31849fb04a8746127f96498a7fc7bf34ea9f98fc2fe3f0fe29f97b1d488da54bfe02cff12dbda14668fbbbfddc7fc68bfe6cef1b86fe0a31476578c542f4995a7cac6d0781955e574e9587069fcae6d2b7a26c93b675f75e33c2bfd0570aff626853f8cafe7d7ffd057fc393b0cfb73e33d1db21b53dddcf96ebf3f7ed8788dbf02f8ef4ca92a3453e3f4cfc692fcdf7bf0578add808fcb4faecd7e738802a3ffd34eb85e23dc2e7eb9f17628f7df1ff88ade7635e9bedee2172a957822ed015e845b9fc7374f77b24f3979c2fe3c3f9963777a6e3ff1bb9ff3a3f79bfb91fe3de20bbf9d3dcbee8e64c1b57f07537ed3cfe4d8887c1d2ff69bfed12d8af0638fbf7a0145127e8813837f14f32fdd02bd0fbef629a0df01033f563ffa21f3d78145fbd1ebc08c1ffd1783ffde8dffe33fcd5e47ff9bff82bf76037dd054dce933ca47f8f6795f88ff30c7dcfb479df635d058bec77a8a69ddebe86f1fce8a5e12d5aff78309408371f4fe3d051df6612823f982a2171751ae747443f8425bed8ba7a8d36dd8bb8df70ea359bc7153f3dafdc88637e5e657e6241b8510de08778af5fa1d954a8b70545ea083fdd1f486d09824b58196f7c55ea3b33881047405c57a397eee03fc79f8f4cda59343ceb70eca0bde0a804ed11ae2aa6b9e6e13792bf31f88f8be1e31f614e9d14f365fcf7f37f8a2b8c28e2fbfe2b8de9fe35882bfee9a45ff88a757bdf9e77ff1ac17839e8e8b1767e3424fbc58ac6b9d38bdc5b9cb5d94d71690b5e35970cb77b817bd14c5e94cafcc20d95a1f3096eeec2a31596fc87b5b433eec7f3⟩
private def x158 : Box := ⟨(70,⟨[107,733,7927,8191,18793,131071],[1],9671428848966355147427571,84,131072⟩),unpack2331 214 0x6f8c26942abc208c859ed8c669f89fddc4f9be5b612fdb47b7fabf30df2dbf5b61d7e31be07686312679a8927e5c1365401f781afe530f81a1f98c7b78eeffe1f1b1b02d8c78d8d690fc9f380000ff56feade1ed97064dcb6f0c3b75f60eacb79424858081f0adf2fe16d0c87960f1a1d7e70c1258f1b13947e41891387cfb65f5f0ad4742cca60c6f2becf747fb7b4887c3bdfe21790ff0af6cbff771e0e792becc2538f3f867ef87213fb885c6e9f9d1fcc7f18de6d7e3eef7bf32be77dd7aef4537dbdbe7aeed76f5fb71e05875e79e4c6f29ccd335fe74663bab2fb68fe0cfe3df9b76b5487e79c0f8e9e1b7c47d5c2ca5278ddf7b9f4f6c0f9d3cf6ff5090cfb64c872bf53467687f1d1eefe7d309c1b857d2f69fd96b3d9526733cdde1c876b1c913fdde833c7fed3d12d3410813fb885ce8fe630f36afce8fe63f8c6f36bf3b179cbabede8e77cc343ccb1fffccaf9dfe6596a9965b02def8767cf8dbcafb650bbd771e9a51bed946a471b6864b6e53edfcc065e35ee8ff399ecab5a8b3ee3d9fda5f2ed384ae7697da6f9fc37ca796a27cac1bc6cc3ab51b9057c6e17b8f655282b82d30d9e1f23fd34427b7025db8f7f7bc777bfbe3ffee3fe374f9edbf326abfc4fcf7e7467dc7a9f7c38cd83dbc5dff458fff0e71a0ef0efd984ecc8e9ee5fe064d0f2d55af9ef7f677e1401f36e7d7e8287290a283cc369f8⟩
private def x159 : Box := ⟨(74,⟨[37,107,127,733,7927],[1],2252456609250873,52,7928⟩),unpack2331 269 0xc27bbc2e37bb06eaeedb8a249876a319a7dae4439ddfa372ef3973b56f94fe1cfa7f29fcb5b21e5747efbe377bfc2bbec73e1ddb09e5b046f276370b25062f6e03fd8cefe0794d8ad9db094b4a88946361d51cf2d1fb1f2c76c0dd3dcf804ef2ca46981e3796a7aa5a3cb91fcb6d092f2d2ad3d8c3b4d361123cd39c3e1b99215af3bbf609f67e627b17e377fca79f857f2f379526fd4662cfdf0e73ebce5bbc4fcf8ca85f529300fc2eafea755ea20a8a361ddbc3bbc7550bea7503b75f989c25e6d2f5739ada8f6f093cd1e8834c23fbba036846ef954d9c5f81fe69c775bced6a3ddfc7b9c9da5c8392e3728f0eca635073ab4e1cb2dd5b87359e9fcd1dcda1ddf2a249b6550736a8508932ecc479ff5fb282d908d9f6e7647e71cf0e7f16c47cb72dbf0afe3de61bff1edb8fe1fd8bfb5a7b67db56415833cb8cb9f11bfab0de17372ec7ffc774f69ef34f7367773951eea79fc4f0c396b64f6ea81dad4fb6418dd73e710eff4f6f957f3cfbbc391ff3a983e3a78167f13ed09b6408ea3e7cfdf3edd832daac0bd889d565cb0675db9b5b0356c0d996d9ef90dbbba79db91479c2a936f665b47c06fafa7aee9b4e55ec13745d7dccfd3cee9771d1b3fcfe5ee8f3ec13a7609b45876dbfe8712195f0ea5e8be31451271fbc441cff3f8eeb3747a29a1dbdfd48ac3b9078b1de33f89a7b855c3efd299574213c06e5c1a3a6db7e4d376fec4fccad027fc6db9aba379ab817f17bfc77e6b3874f5fbe315fdf25f359ff35730afae8d677a9efb2a940bf3a05c02350cca4bb3be4db784da3fe710fcf01bab81db8f7f73ba05bdc136af08fae82ef4642fd40d9f3da0b56f259e5dbcb44eb1aef9b6dcf58716e05d766bee7f637399c3904fa27d6c7b8de1c97e9bafed6abce83c8bcf69c094606abe5b3ed⟩
private def x160 : Box := ⟨(74,⟨[37,107,127,733,991,6143],[],576607770155689829,60,6144⟩),unpack2331 257 0x138324f68925058ba7a24f8fb0bee0aeb3777a8bc341f88ff3affd0e7f6f47928f3e1243059acdfda69e7de9d14f0517a9ff4390bb1fbb8ffc5d03c77ecece6ce369c3caa5601453d927c6f4ff8ffef19dff9d9da3f2dfbd7c6814dd9882f8bd8a28d3f1bd4fde89797aa03a8e78bfd14fca697f86cff056dc198331c5ff043b75e65fa822cf8bdfa9ff44fe3f736edefb0da29f6ac8fe63177fe18919a01954afd17a9bff40777f6f407f1769e20b37c5d8be2552814b7bd8707cf47e6dd73b57f92fe5ef0885552fdea2f45ffaf40fb7abb04f2965b616bccaf9dfb7ebfdc67fee337788295bbe29f7c38ffce73f7ba226f089f9e5700bf399d8378bbfc0b369469dfd9ee82da35378ff45b875cbbf0ecacded7171ea2893b710fba7e05373535aaff65e3378f9b7a1f7b2a958c7f8d0447fc4fc39e5c37f69e4393c390f6c2e037dfb4c3e1bfcfc39e57154ab5309583d4d786f66a2893f2a95f445fbd3a37fff45382c7d2ff19fe0a2f45debfa26ed21bbbc7e9b97214a2a9479283e1cb5a479697cc376f2e690cbc83c0ef69ab8769e6dcabe2f505f19e1d05378fff92bf1cef02dd27dfcde22bdba4102d5f115172984ac6226c25d725e33be05c3a78dd059451271bb0fc6efddf1fe3bbdde8fb04bb7b170282c6ebda5ef1f6975ee21f877ffc8c3877f53e33bf0a46376e6377ea5ec5dfa605c6f422fddd9bfbb88acf7718a89b9f5f0363c0a2debbef1a18769da9f2a6bf5ce79614d76fe6bb7f55e2465b569f1e2515b957b4becedb725ed56d304a9f0ac74543eebe9ad39e7749dbe7fb63ee3bcebe0510a0574562faf50a0518a1fc5d7df7fcf3bdf9edc08a7eec15c7bcebe96f75187fdb817e79dc5f8762c5fbc4ac2a09d15978651bb82a2de8c50dba05f5e350ff069d831dd7f06f9eb8376f1ee2ff472db04ae8fee7e154af14c013a6aaeda1acb6f7b61b708a65317cac538c6dffda3d41d9533a81a5df614b1454ce411bbf0a0358b1744d23547e5da70a199078deb9f62e150d20de6c4571af8aea22bde8aa94da8375e41aad3aef47657d7aba143b0dccdab7ca7f40859cd5d715fce9ec0e06585b095d96095174c28a3d73⟩
private def x161 : Box := ⟨(75,⟨[37,107,127,733,991],[1],281592594899409,49,992⟩),unpack2331 179 0x10e536cafa8caa696f2d98b7fbb1abe24c1487216bd1d4d04b4e1b03c96371cf48877b78dc73e374732dd1f9a4526129c15c63be6e479aff01d95f46efe7a771ff8b835cd6df35ff1f9e42b537c796d396861f1aedb2eff6fc2a12da3efe15fc7aaf126066078bdb8ed3a618dedba8dc8d0e16ce51e8a778cee9a946d1ac2ae8d7faf9951dd79db08d009dcd8362d37fdc9a1b79647c1b36da7c9871b0e6cb7c1e768b3dedd4cd7b4f7c5fd182fd9e769cfe7e2fd1f33df3b7a0a8dbac294c5670c2cb151a853f4dd38aa5048e57e39688ea532a2934533dc49629ed17dc6935e58ee9ab7e6809e45c502ee21fe2f818f837246d9ba7c10011fe3d35ddec1c7bc463816960913de25ab73db69f5f3814f4cf019d9e1b9b473c992437bc3586cc88b9b8d6ebf1bf8d0f4a76d416b9add05f4b4f7edea0a5b3ca8baee6dcdbf10bf11a7f56f47eb977edb8c7fdb93fc73bf1361d95ea6f15f2f2bf8578c7cb0f2c1bb3d82eebc0644d7f9fd2194de14410caff816726b5cbf8d52185fe99542bba5f20f3c8c91770685a7bf8def1bd75cd9e4d5f3b3ade3a26b2a55299740a7784f57c8df86fc3750ccbe06caa5cb69964a38a8d61db0cf5dced86b798e7d36e63c6e32b8f7724d5063b70e786de53812c3c769da70ea6f2a110e57536899aa⟩
private def x162 : Box := ⟨(76,⟨[31,107,127,367,443],[],17601598336103,45,444⟩),unpack2331 314 0x93bf025c14da36eb4c24a6ab024dabd98a3bc236b24cff9f183d5ebe3bb17f18b1ff5edffe73ff3b87f817fc5796d9beec67fd7ab1fb0ebf9f3b641e5bb09fc239edf3747f2f9c1af773828fb70a67b7608c5ddb8ffb8ddfbe2c6bb9a11fe736cbcd921df3838ffe3e7773e35b5c2195abecd3f0a6117dec932de2c88d5d46bcb6335f3ee3da2fe6bee4d5d71de6171ab7fe7ddb77b39fae72bc79ad3dcff367b9a6aeb85e5ba6f20fb34ebfedcc37ab9b2cbb3dcbca785ee3545d4082ded7394169f7f30f23eea47ec13a9e6efe14436f4ff3f3f69ef0b67a5b672a51dd8251cfaa169f4b63def40bedfe73eac6ebca5b105436b1ce05a3768b3faa0376a3baaef06987681762e3fdc6bfd8605bb646915bdc42eb0f20b4ebc6175a790ee6bb749fefd83fb3c6d5f9eaff1ef9cd9edc7be37cff1baff1b13f1babf1b7aed166980dfc76248b9b02d73b459a65b0f1d8a2da9af7ecd7e472af7e35318621957a0e3d414ec0faa413afc4291735c58522b70a66b44ea17b4046f9bfe4a8dc1d150ef19de88f4bde8eeb2f1779062ae8f4e28f33f955dc502c0dcd6ebfbba23d331bacc75efb3dcf837e744ebc7e2e48bfe60cebd356103a99d854743d3886558511b20ad159e3603ed1b8646e70d9f4f3d38fb7c6efff0b0b65b67e58773d4bf7a2a9503c09a7bb183762c7dc6b66377e9eb9d14d4ff03621ff7995088aa55b1bfc2baa854ca136db26e6dfe9a8efb609fa7b73e4a0e59f306d52fbdc7e6d14bafaf6be0960fb48bb28fba7cec5e954a9836e5c7f92a02916eb37cf9f06e770c42abc260efbae2170ff01be5afd8fde70463e0a7c184be5801dffa09d35fe337da79fcd206f0dffcdedfdf9caf3bc7a76afb0c2523ee3d47e90cac4e83d7f69fd8b10ff1632fcd7303fb1638f8922dd657e75628b75bc57089e831e6c937b1856c1ced949c7ff9fab66575efd9052b606faeb9e87fe55c5e8a02e76f26df79fefe7aaedee7a9bddfc6aef1e0f3f7fe33f1ba9fe22fcb05d162ea1e15f6c299c5df6c2c4e8857dcd015768b15e8615d4526c2d2c3ba8bc1e5aebdc5d65ff8f416717042bf5a09656cc2f82eaf478fbac7f67bac7f45ddde88839dad6136d667de85b3bc515de27648b1c580757b87fb1efb0ff8ebe9ea6b8de77bd6fdefd1ccfcef3369f7ee8e54146f3b05f9ab1eecd942acdddbd614d4d36f6caadb5572cf9f6ef10a860bea5ab557db78edb296b887f6ab6a16b3b3b92dabda6c5d08db⟩
private def x163 : Box := ⟨(76,⟨[37,31,107,127,733],[1],8808648276369,44,734⟩),unpack2331 255 0x768194d521c9470cc5da113ee2a6b69547d95379ddeac516c739e37c9797c38691fcc7c3f3efc51479b16eaa3645e56b76eb91ca8ffc107f8be176ee2071a60261924e36bc35f9ab90f479c7bb16d1e61f21f177786bf633f1e07e2dca1925ce4bee373c47c05dc2db007810e0375b9d3e3017e0b235f7906526a0afad0a0d304d8f67f69adc0f5c81d479b834b5e56f36e747fcb1ffff703bf67974f574fbfc455d2fee3d4563ef18bffb8d7d71f92ef031efbba7cc28d797370a7f0adf0b15860ac28c5a2bd0d63bbf77ee27c62fe8416e439bed0bb612bbbe217db462eff872edbbbb6ce09f1aef3cefe3ddeff77e160c7b3d53697a552a9ad84c93f179fb36ef7a3e0ff8e0f14ef1d47da6bd51bb78cc87f396dee196abd53f56ac8c56ed3fb8d3f3b7a2f52e00390f3c79de88add05342beb7f8a277f46b6c83b906762f9ee6bff8eeb91f5d65efb615d5054e662489d9e380d75726929c25e3f8086d9b63076b7473b82817ec0de2f30bf39f29d594275f460a7da7632fd61276e286be710d7835bbb6657e236d290dcf966dc79e3c86f98e42dea3bb3b0b78269c68aec6b6ca3c1d633c2eb1a6656eed0e54b222bbaf4376ccadd63a732b79c3957fb87672a6eb729c3836e8857db96e4b9696b13ca8b5ecfb6ab3a8c5cbefe138f35bd31009de78178528c70531f92c3fa8ac19b79b5bc7ce3f32e70762c73f3d9cea3eccbd8335fd6ef6c5a20dcab7d276647bffa16d646d495aa76efe85c6e6914fdc5ce38f446bf52d0acea29e72a5aa94378acd5eba98a046af5d8fd173c6485acad8f828e20afd30eca8369515bc6129c8ff6e5f8e2fd20f3489da7ba8d2ab4a4166581659175f9be7ba1110fdc37fb79fcbfcf5fffbcff7fe78affde7fbe7b5fbe7f3feeeffc0adeee72839936f74f7a423753ef8c53b3bd2794efc67cb6816af54d43955492cc0394e05f003⟩
private def x164 : Box := ⟨(77,⟨[37,31,107,127,367],[1],4410332765931,43,368⟩),unpack2331 303 0x3ebc292525ccbb4d22dda06b82c3694bc29ed92f36b1d2c333e9b4f75a7c7c0e7c78f739362e7898f6fca923b44774c04804efec8f2e8a70d4d6a845334c72236e4be569f583cd38f8b3f9eea30ebbd154a5d6f8231ee0e6794d2aed55c544bc82e3d460af409df4f3b6415614b1ef6f3c7f31efef3f0ee697c13862a925178a14d6399ef6eea6b701d66b3bac56b6399ed173d8bfe8c39c0f715bbcd67da7a3f8bdf7ff8fd1b703c3baee2a375a4538ddf46e2e3fe6bffe7d7c4463ededc61e2af067cc6ee6bff302e1948d50764c6e5b725f6e436f32a3bab98a2b7fdd67bf387cf180da4ee8d5a473cf7d71f92e6d5483bf9a753f1f07fc47cda30fe67f746f3df5ea5ff1a37c75d7c67f8dc7fe5ff3ce97fe339f658df8b3f6dff8a7e5a907c86eee7815e05b1ed7728c1ed157b1d8518beca18f1724da29cd728574d6e5d350f7f98e7b51e2ff9f2de8a34ec6b3ddcf8e2c7ffd35cbde7ba7b9ce2ca2bbbdc5f47fcd3bffe3fcf6c7d86e79e458bf73a9a1b87ca27f17c0774d7cbc7f2ffef74d7ccd38567ce35ef4d20b4da4f85d1ad463b09e5064611ca882684b8eca3d72c6b8ac5e3379afcd823db357e2f450207628d7978f17593b9af3e6bf65fef8bd33b146bcd0f9e367f9f3a6bcd78103a35fa9b2d951741515e70e17dd9ea69c09665c311d70566adfec8f6161ab867f1cf950ebe2a635705a5e1487317684496c4c5db7e1bfad75448f6ad3e3c7cf6d53a814eef56abfbf45968739a9893f2490de51d1f183bafe8d21cfaf915984a8bd1b4a058b14d4b1ba3b84b3c9856457adf8530ce57d9eddffe6dc2d683fdbe7088514f5ec15ea8a7af4aa5470673dbb7a2bdfd8b835dc73658db510add69b75ea29aacb9ee1ff97dcb6ad5ff347f174ff1767fd045529d63f92f5feee26f6b3067e4afcbef3979edd9bafd3dff8baff1ffe7f0e8562e7ca06b6e3f32a115ee2f3c33b7697e5b7f0d056ebfc42a5529d02a6eeb35f07b985fb14c83cfb2def67e611f3dfcfd5eb8d417f7bec6627be777bfc415fd11dff6836cb27f8f1b0fe633dffcda59a4577feeb1fcf9714b19f3d753433f13064780cec961d72cd6da5e6b9c6ee257255b568fd81e72f96ad1ea6f76ea0865b93b16e533b884e157e9a5e4a1d634bebb59506015643⟩
private def x165 : Box := ⟨(77,⟨[37,23,31,107,127,383],[],35286667879279,46,384⟩),unpack2331 262 0x26dc2fa049f47ce0e97a9813f1b2f976d72b6adab4871e3f73fb486786846d6ea9b4a1bd78763b6ea9a25ed13ef36d455b0736e5b20cb750cb61a9bc860dcdb69ed1fff3cbcee771b91fb7397646b3eec8d7d53db233e3f66f0f167bb8ea21f353fdbdc46f9d38faee3ebbc25ad6ee7bf177042136747ee58a8ed5f646a984b53eadb8b21b62bdb94f8fe99b4afbcfdddc79a3f774db73e79765e3b664feffcfaf3f886aaf29cade3a595429fc7d6d38fcdc325ff7defd14f2cee76f151e9cd7d738ac5e828bff451be6f8eebc70edeb8d3f10cdaaed35419bf1ecd5e8145e77e337beba21f74735f3dfe399f3bff3b199c787f3bde779d0517bee76f2c9da7275efb00ac1fa28bb376e7e73defd75c5368c6ef9f75c19e7ba79e0f4e8fd041f15176f078c56eacb9ae60735c38078b1fa9cd6ea6ff12f3fbdc7a8fed3115bb4f8b1339adc67f2fb489ba8d52f06015a3efac15e22cb20039debc5d1f47cf0bf85504e3fa8c6ebfa3453fe3d8fddbff841377f0a3e8baef63073fc612f046bec41a912b8750a5154a9f0ceef82bedd50c09c7bbbffde1c55dfbc5467d3f9ef4b7eff9bf175e3ef3d747dfde8fbbe08f35f6a3fc367f326ff93647ff07ffbefcebf1f87fdafffbfdb7279edec7bb3df167b075fd8ee936ec45c371bad3ee2ea0b1510ca77e84764518f9dcf71f5d19eb2bcf85e2ef8bf178d1487ce6cef7e27413fd1d78e14f3e6ce16c0efe033df6ce48331f8b2bdd3d86f9cd9ed98114fe5a97f2ac5de7df699370c6f6bdb9f5cdbfae76f4b1bbcb46c277e87f7a8b88473de3ef1ba57c86f6e77b74f708f0ec6fc7a4f6ecd7ed751c84f6dff9abf9a95fcd10dff99fabcfbd3d3a7e82efe2a2d3b7b12298c564ef7e38abb08bb35e17e3e5439f7bfb8b1a3fcd7860f88230dcd370df9d2461df935d3d47d059671ea2afdc4867e70eca8dee5be81baa2175d131b4ada34840bcf087f6dff95628af7562507bb4fc3c748726ddd47ec9cce40ecfd482d3709b5b08e6cda092c69d410de751004e7cdcb26f953be4b6cfd676942ea76a53e⟩
private def x166 : Box := ⟨(79,⟨[37,23,31,107],[1],2176353357,32,108⟩),unpack2331 267 0xc16a1c8169525cedbc0d449c0f57351279aad0e6e3dfa7eecf3770eeddefb740d636c77e637e5be36e3badf0eff07cb918bbc6ba3038e07cda8af3acf4260ae2d849e3657bd1a61aff9c35968151c6f86fba3ef3fc6dce9e45b98dd38baede075b9b18e445eb823ce7a24e1ce139e0fb467bff5d19978debcf6f69cbf3afc6f118f9f8eec6da74fe18849f3f8771045b2a5f1d17bf06ea375f60b69fc8dd7dcc472bedd17a24cf5185ec933f6a7f1cb797ce23ffb7c2f3b91773c0a7de2ce3bcd7f8629d7b0e396f6f96c11a722aede8a770e426dd4116cade741aee458ff875fff03bdf98589e3eee78f8d5248deb46bf4903daf8726b51fe031282bbdd569e877cff6eae19c95842b00869df80fb8f5169f8547fdb7f44836af9b4cbe558d0ef0b63a3f6e9ce6dcad9b5ad6acb58a3d7796956f023fb3ceb710abb0455c432bf8aa546f1aeabe7c730bfdef03b9d80af9f5636bcb50b72c42ef72f3527c3b55ec169581321dce88579be1e086542e9b60c770b60c7d767dfe6e46f28293c85a93e59532796da0bbd0e47dd48fba9defe89836e5f5d78fa6a9b90f2a94f6983bf9886577a0231625fc087dfcded9eaed9defb67d91fe60039e3edd4df8ea023f9be05b631f18bfebd16f1aeefa2fe1d17ff44579dc637ba0573408657bd01b167faf411fcdedf15f3eaf8dc4f6f851db95f8ff3f8aa55e6e1f1722e6f5783f8de4b241bf9e7df9edc36ee6ae61c640db6a4ea39cf6e7debff4443b2bef7a8eff147d335fff92da07a22eb05f679ecc9f9b73fa9357fac3795e149ad799ca30952a95f407e2b05bd88a6b774f8b96e47175ff8dd7ff69c61c38c705f7073423e7ddf0e7571629f13caf160166d2da2d23952c76586c9f0b715eeb379f853cd839f1857685fc02ba7f14fa9d8cff7221fe3d74ded94a5e1d6f7c4d8fff3e58dd7157a28768b33163fd334332d2f9d0ace3e1b6a596f9bcb7095274517cd0b3c2693ec6e10e1bd53004ef50424e7ae4d5aca046782ae4c04814e80cef3ceb79e76fcdcdbc6f59718bf6caa58790fe5be35b2d4504ed2aa0995301a825a1e583f1a1fced⟩
private def x167 : Box := ⟨(79,⟨[37,23,31,53],[1],1078006803,31,54⟩),unpack2331 214 0xaa350933e82499a77101dbbb6f11db486eb553da2aecbd1d9af742e2e06b9afd98cfb78bc7f26b509a38b1f869d35fb3bf21bf16fe4b35ddeff13fd8b93eeb0a6f4e5d7878c7ecd61d43eff8f37fdc152e20e80afa6128102b78bcde43fcdb01ffade4b34236de8c8f395b4dcee6e47fa7f8a7609069a06723f4715167a2b4d024ee53523cf38ddd103dab439da63768a3e9cdb5244db171c3fb3a44eabba8a179a710abaaa792b5559d0ac7fc22e297fc3acfe502916b176166d249cfd20c7b66df85220ef3f4bba3ff747ff8fc742ac3193e15e18d6de07d910aed15bffcd15edc59e7dfcf72f86dbf9cb17587fcf7fe2eb25d8a2f8af470a6d9f7f3bd1bae41fb72fdd3dd31bac86fe616d3d447ec1cd7e610cb0d9d8336f8aedfea5100a7bf1158baf8a8a375e9e7f3c7ccb6565da8161820c7e1a8c7ba76f97e4b6fcaf835ff3ead57771ce053b5496a669b4c48bbf01d58701f1f2e8a736b517c51fdd7350fa28baff759ef7cf7fc7dbfec28d0792f64fe650f03e805dc0b1634578ce72e6c6f7c9629f0d5b62f2d547b8b03f006787e310de46e45e27d8589fdd4b0cf313c6dc5e77db6c13b56147f14a14f1c44ac1ad758dbe62e1c55e36ee8e22afa2612a630df6075477fbcc7e2afeee97f7b473e8eec56f650f518bf47655222b76178b11ac59af839e5cd7f61e2c7fcd7fc21d7b6033a013bf9dff034e38f9dffda681878bceffea92b5f1233f6a6027947c8626235a6b1673e073b94488cad4248676a48678a486717e84e04a104fa8bf21fb52a556c0f84e12a⟩
private def x168 : Box := ⟨(79,⟨[23,31,73],[3,1],1083504033,31,74⟩),unpack2331 210 0xc9191a4067786229faebd88bb09229f9d84b0cc3b55e1ae0dc6ec7a11de70ede43145bbfe7b3f03dabf7a845da5f7813ae1af08b719e7ae5df780f177dff8bc5a45335ffa21358bfff90b7f41eaefb805145da9b79e67bba8ecf6bb8342de191e42c13edf224fb5dcf4fed2c7ed8f19451653f0aad5b6caddb0e3b181c70384c7dd7d3fb190e71f916126609d4c6609c26d554a76af104b39d8c075aed22738b463f93413854723b1545daca0776d288f85a47ba9ac2cf6e72d98f9d3cf5a7db9432d68b8b01ff5d4d7bba7b9f7535d3ce19da5e154c1209b653db0386376fc50f1c23078342de58c7c56fb55813b765d9560cabe262ac24f04c7f22e70eb0b2a8344124cf5efd3f3df51706911b096ccd8376081f24c1db21da10395a05685a7585a1f298d855dfe864ab3a158053e85b2fc40c02ef3bddbc64db2004cdfba03c7f4f9d7fc69f388ed9ff11fda143da5f2cf4fedd5fcd93f3b27c33bc570520b355be1ebf7264456552ae7f0cf11af0ff8d5e6bfd7a8efc3e8a67fcffdbd9ea73ba6c091f29fc5bcf607bff747fc0bfb2432ad0f9ea3f776fc562fc0fb88d7c7dfcbde76dadbf0eb47fe58f35ff629fc49bf451c19ce5b43027fe923ff2c7e2f7b08ffdb0d8ef8e2cfefff744388d7e2e7059f66b766e3d47eea36cf78dd618a3ba862f0cd28af0532ce951665628b7a6129f18c3d22a45da3d4bedc8288e76ab7b3d8628b85596ad6ee7becdcee772d67da2b80dea2b8cbfa73b35fc9a09ef479d3f56515004e86345fe6e16b74c0fe7405f8c27b7eb5808f⟩
private def x169 : Box := ⟨(79,⟨[37,23,61],[3,1],1080631287,31,62⟩),unpack2331 193 0x934323c86aa11a6552811ead8e7818bf0880c74d730df1a3f877f0ed3c615672795bd0852ada39bac81cb63cf1c8643cb1dd600dd1eedda18b47cd30c94d508643946786fc0dea815be00fc4fc7b9a453f885f873f3a747fa774ff4fb4d56d5653178e9a9e1ce1e1daaa09d5032f2d0f540f569a09240d7880b649db32dd08dd84328165e863eddb6cede659b7f1d1a2c6f44edc76995f6ea3a6d30bfb6ec2d660ced92bbac69e77ad5b2a0b04eb5c11b818b4c04da1ead035476987b5543d9705bc3c02740676304e4c3ae2329e4b0cec1101b28974711f968e11aa76ea12fdb9672c76fdbe5acf7045476fdd151db46289b29da682598e9429e1d248665c53c35db2d6e71d4126e1e368f08dbb758087cf7d69af9ef0da6b2ecf62a6865bbed09de2af5d90510a77de7f971bab5fe932fb2d7c13ced7f6134efd00a7ff4535b526353214811472dd506d0c3655e1fe1f690a4d17f0ff0f0b9141118d558df4aad0c453c3114fd8e1c09619f91b6c23e72db3978b67e1dffbb10ff8dbefe4b54b3eade5dc1e77ce9b792b177efe3eddf7ce570c702f7a235aa9b48bc0a5add92609ed7580ffcb5dda5d3d8a8c5f3c053bef4fa150eab4c3ac21fcb55fb4ef3ed56317f3ed9df17c822a958750e3ff4ff1fe9dbcbc1695a23ed4032149bca94b58bf044364fd0989b40f⟩
private def x170 : Box := ⟨(80,⟨[37,23,31],[3,1],549173277,30,32⟩),unpack2331 212 0x30314cb650952013aec54bcb459cf024b14ced4fcb18dd886cc853905910760e8521387f84a14f963e438fe4b0cf1fbd563f3968731baddee92c53cf258a7d1dfc70eb4f04fd8f6878d34136be954a8863058e3b05c7d702b1fbcdc865466f298aa5459a73dfcea4da56ea5037c30b27192395e7b37dd7a27f781419fcb51e3a20335bab79ab8cb75197bfb39ba8616467a2b4d45fe9d11449cf5d7f8567aa8d9e2195922742e7bbacc6f353ec74553a5dbcc95cbdd14b7e0973f7463f3f3b6f1b6e63ff6c3765b878bbcf9e759dd4f7e6e9eef7d9eea39f9cae7bf393ddda5e99ca0583094666fb07e13afae88d7b45ab90fe79d6a24e2efdff98d1ff5e377bf744f7716eee3fc5df6f396e46f397e63f6bac1ed679418df7e37dd1fe327fcbff97ff8f7c97adb123cdd7985c98dab559a33daf3631bcedbfdafd8a30ebe7db0f3891ba06198fe1bec1fd8ae8c502bdfba3f40e2e81f31f992ba3b7f77f9b9e54c81bdf17f474e2fd104f8c03afcc06761550cb3da16cdaa658be18b9844c7f5b0cd55ade37420a628c5a8be188a7d1f3c4cd57655a9b0b4f7f4ff363258478d87e7ee4a16fd97ec918722922e66609fa93414e4409e0b43d9705a4b3f6d0f6971330f049d029d039d059d06fa88659d822edcc6efa7908c9bea062d09b3e8bfb0437fa6092fa3759fc68fe4a1c696d25b506d0d845d5e30b483fab409284b07aa4d25f3b769b720a8f6549062fc3ea84ad07c2695047e6d6c16ca556c3f5b0f⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4104000000 in
private theorem facts :
  (((((((good x0 [] ∧ good x1 []) ∧ (good x2 [x0] ∧ (good x3 [x1,x2] ∧ good x4 []))) ∧ ((good x5 [] ∧ good x6 []) ∧ (good x7 [] ∧ (good x8 [] ∧ good x9 [])))) ∧ (((good x10 [x8,x9] ∧ good x11 []) ∧ (good x12 [] ∧ (good x13 [x6,x7] ∧ good x14 []))) ∧ ((good x15 [] ∧ (good x16 [] ∧ good x17 [x16])) ∧ (good x18 [x17] ∧ (good x19 [x18] ∧ good x20 []))))) ∧ ((((good x21 [x19,x20] ∧ good x22 []) ∧ (good x23 [] ∧ (good x24 [] ∧ good x25 []))) ∧ ((good x26 [x23,x24,x25] ∧ good x27 [x15,x22,x21]) ∧ (good x28 [] ∧ (good x29 [] ∧ good x30 [])))) ∧ (((good x31 [] ∧ good x32 []) ∧ (good x33 [] ∧ (good x34 [] ∧ good x35 []))) ∧ ((good x36 [x35,x34,x33,x32] ∧ (good x37 [] ∧ good x38 [])) ∧ (good x39 [] ∧ (good x40 [] ∧ good x41 [x39,x40])))))) ∧ (((((good x42 [] ∧ good x43 []) ∧ (good x44 [x43] ∧ (good x45 [] ∧ good x46 [x45]))) ∧ ((good x47 [x44] ∧ good x48 []) ∧ (good x49 [] ∧ (good x50 [x38,x37,x36] ∧ good x51 [x46,x49,x48,x47])))) ∧ (((good x52 [] ∧ good x53 [x31]) ∧ (good x54 [x41,x42,x53,x52,x51,x50] ∧ (good x55 [] ∧ good x56 [x30]))) ∧ ((good x57 [] ∧ (good x58 [] ∧ good x59 [])) ∧ (good x60 [] ∧ (good x61 [x59,x60] ∧ good x62 []))))) ∧ ((((good x63 [] ∧ good x64 [x62,x63]) ∧ (good x65 [] ∧ (good x66 [x65] ∧ good x67 []))) ∧ ((good x68 [] ∧ (good x69 [x66,x68,x67] ∧ good x70 [])) ∧ (good x71 [x70,x69] ∧ (good x72 [] ∧ good x73 [])))) ∧ (((good x74 [x73] ∧ good x75 []) ∧ (good x76 [] ∧ (good x77 [] ∧ good x78 [x77,x76,x75]))) ∧ ((good x79 [] ∧ (good x80 [x79] ∧ good x81 [x80])) ∧ (good x82 [] ∧ (good x83 [x72,x71] ∧ good x84 [x81]))))))) ∧ ((((((good x85 [x78] ∧ good x86 []) ∧ (good x87 [x74] ∧ (good x88 [x82,x87,x86,x85,x84,x83] ∧ good x89 []))) ∧ ((good x90 [] ∧ good x91 [x90]) ∧ (good x92 [x91] ∧ (good x93 [] ∧ good x94 [])))) ∧ (((good x95 [x89,x93,x92] ∧ good x96 [x94]) ∧ (good x97 [] ∧ (good x98 [x96,x95] ∧ good x99 [x58]))) ∧ ((good x100 [x64] ∧ (good x101 [] ∧ good x102 [])) ∧ (good x103 [x102] ∧ (good x104 [] ∧ good x105 [x104]))))) ∧ ((((good x106 [x103] ∧ good x107 []) ∧ (good x108 [x105,x107,x106] ∧ (good x109 [] ∧ good x110 [x109,x108]))) ∧ ((good x111 [x110] ∧ (good x112 [x101] ∧ good x113 [])) ∧ (good x114 [] ∧ (good x115 [] ∧ good x116 [x61,x88,x100,x99,x98,x97])))) ∧ (((good x117 [] ∧ good x118 []) ∧ (good x119 [] ∧ (good x120 [x119,x118] ∧ good x121 [x120]))) ∧ ((good x122 [] ∧ (good x123 [x121] ∧ good x124 [x123,x122])) ∧ (good x125 [] ∧ (good x126 [] ∧ good x127 [])))))) ∧ (((((good x128 [x125,x124] ∧ good x129 [x56,x55,x54]) ∧ (good x130 [x111,x114,x113,x112,x117,x116,x115] ∧ (good x131 [x29,x28] ∧ good x132 [x57]))) ∧ ((good x133 [] ∧ good x134 []) ∧ (good x135 [x134] ∧ (good x136 [x135] ∧ good x137 [x133,x136])))) ∧ (((good x138 [] ∧ good x139 [x137]) ∧ (good x140 [] ∧ (good x141 [x127,x126,x132,x131,x130,x129,x128] ∧ good x142 [x138,x140,x139]))) ∧ ((good x143 [] ∧ (good x144 [] ∧ good x145 [])) ∧ (good x146 [] ∧ (good x147 [x146,x145] ∧ good x148 []))))) ∧ ((((good x149 [x144,x147,x148] ∧ good x150 []) ∧ (good x151 [] ∧ (good x152 [x151,x150,x149] ∧ good x153 []))) ∧ ((good x154 [] ∧ (good x155 [] ∧ good x156 [x155,x154])) ∧ (good x157 [x156] ∧ (good x158 [] ∧ good x159 [x158])))) ∧ (((good x160 [x157] ∧ good x161 [x153,x160,x159]) ∧ (good x162 [] ∧ (good x163 [x161] ∧ good x164 [x152,x163,x162]))) ∧ ((good x165 [] ∧ (good x166 [x143,x165,x164] ∧ good x167 [x11,x10,x12,x14,x13])) ∧ (good x168 [x142,x141] ∧ (good x169 [x27,x26] ∧ good x170 [x5,x4,x169,x168,x167,x166])))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩

private def c0 := give x0 [] facts.1.1.1.1.1.1.1
private def c1 := give x1 [] facts.1.1.1.1.1.1.2
private def c2 := give x2 [c0] facts.1.1.1.1.1.2.1
private def c3 := give x3 [c1,c2] facts.1.1.1.1.1.2.2.1
private def c4 := give x4 [] facts.1.1.1.1.1.2.2.2
private def c5 := give x5 [] facts.1.1.1.1.2.1.1
private def c6 := give x6 [] facts.1.1.1.1.2.1.2
private def c7 := give x7 [] facts.1.1.1.1.2.2.1
private def c8 := give x8 [] facts.1.1.1.1.2.2.2.1
private def c9 := give x9 [] facts.1.1.1.1.2.2.2.2
private def c10 := give x10 [c8,c9] facts.1.1.1.2.1.1.1
private def c11 := give x11 [] facts.1.1.1.2.1.1.2
private def c12 := give x12 [] facts.1.1.1.2.1.2.1
private def c13 := give x13 [c6,c7] facts.1.1.1.2.1.2.2.1
private def c14 := give x14 [] facts.1.1.1.2.1.2.2.2
private def c15 := give x15 [] facts.1.1.1.2.2.1.1
private def c16 := give x16 [] facts.1.1.1.2.2.1.2.1
private def c17 := give x17 [c16] facts.1.1.1.2.2.1.2.2
private def c18 := give x18 [c17] facts.1.1.1.2.2.2.1
private def c19 := give x19 [c18] facts.1.1.1.2.2.2.2.1
private def c20 := give x20 [] facts.1.1.1.2.2.2.2.2
private def c21 := give x21 [c19,c20] facts.1.1.2.1.1.1.1
private def c22 := give x22 [] facts.1.1.2.1.1.1.2
private def c23 := give x23 [] facts.1.1.2.1.1.2.1
private def c24 := give x24 [] facts.1.1.2.1.1.2.2.1
private def c25 := give x25 [] facts.1.1.2.1.1.2.2.2
private def c26 := give x26 [c23,c24,c25] facts.1.1.2.1.2.1.1
private def c27 := give x27 [c15,c22,c21] facts.1.1.2.1.2.1.2
private def c28 := give x28 [] facts.1.1.2.1.2.2.1
private def c29 := give x29 [] facts.1.1.2.1.2.2.2.1
private def c30 := give x30 [] facts.1.1.2.1.2.2.2.2
private def c31 := give x31 [] facts.1.1.2.2.1.1.1
private def c32 := give x32 [] facts.1.1.2.2.1.1.2
private def c33 := give x33 [] facts.1.1.2.2.1.2.1
private def c34 := give x34 [] facts.1.1.2.2.1.2.2.1
private def c35 := give x35 [] facts.1.1.2.2.1.2.2.2
private def c36 := give x36 [c35,c34,c33,c32] facts.1.1.2.2.2.1.1
private def c37 := give x37 [] facts.1.1.2.2.2.1.2.1
private def c38 := give x38 [] facts.1.1.2.2.2.1.2.2
private def c39 := give x39 [] facts.1.1.2.2.2.2.1
private def c40 := give x40 [] facts.1.1.2.2.2.2.2.1
private def c41 := give x41 [c39,c40] facts.1.1.2.2.2.2.2.2
private def c42 := give x42 [] facts.1.2.1.1.1.1.1
private def c43 := give x43 [] facts.1.2.1.1.1.1.2
private def c44 := give x44 [c43] facts.1.2.1.1.1.2.1
private def c45 := give x45 [] facts.1.2.1.1.1.2.2.1
private def c46 := give x46 [c45] facts.1.2.1.1.1.2.2.2
private def c47 := give x47 [c44] facts.1.2.1.1.2.1.1
private def c48 := give x48 [] facts.1.2.1.1.2.1.2
private def c49 := give x49 [] facts.1.2.1.1.2.2.1
private def c50 := give x50 [c38,c37,c36] facts.1.2.1.1.2.2.2.1
private def c51 := give x51 [c46,c49,c48,c47] facts.1.2.1.1.2.2.2.2
private def c52 := give x52 [] facts.1.2.1.2.1.1.1
private def c53 := give x53 [c31] facts.1.2.1.2.1.1.2
private def c54 := give x54 [c41,c42,c53,c52,c51,c50] facts.1.2.1.2.1.2.1
private def c55 := give x55 [] facts.1.2.1.2.1.2.2.1
private def c56 := give x56 [c30] facts.1.2.1.2.1.2.2.2
private def c57 := give x57 [] facts.1.2.1.2.2.1.1
private def c58 := give x58 [] facts.1.2.1.2.2.1.2.1
private def c59 := give x59 [] facts.1.2.1.2.2.1.2.2
private def c60 := give x60 [] facts.1.2.1.2.2.2.1
private def c61 := give x61 [c59,c60] facts.1.2.1.2.2.2.2.1
private def c62 := give x62 [] facts.1.2.1.2.2.2.2.2
private def c63 := give x63 [] facts.1.2.2.1.1.1.1
private def c64 := give x64 [c62,c63] facts.1.2.2.1.1.1.2
private def c65 := give x65 [] facts.1.2.2.1.1.2.1
private def c66 := give x66 [c65] facts.1.2.2.1.1.2.2.1
private def c67 := give x67 [] facts.1.2.2.1.1.2.2.2
private def c68 := give x68 [] facts.1.2.2.1.2.1.1
private def c69 := give x69 [c66,c68,c67] facts.1.2.2.1.2.1.2.1
private def c70 := give x70 [] facts.1.2.2.1.2.1.2.2
private def c71 := give x71 [c70,c69] facts.1.2.2.1.2.2.1
private def c72 := give x72 [] facts.1.2.2.1.2.2.2.1
private def c73 := give x73 [] facts.1.2.2.1.2.2.2.2
private def c74 := give x74 [c73] facts.1.2.2.2.1.1.1
private def c75 := give x75 [] facts.1.2.2.2.1.1.2
private def c76 := give x76 [] facts.1.2.2.2.1.2.1
private def c77 := give x77 [] facts.1.2.2.2.1.2.2.1
private def c78 := give x78 [c77,c76,c75] facts.1.2.2.2.1.2.2.2
private def c79 := give x79 [] facts.1.2.2.2.2.1.1
private def c80 := give x80 [c79] facts.1.2.2.2.2.1.2.1
private def c81 := give x81 [c80] facts.1.2.2.2.2.1.2.2
private def c82 := give x82 [] facts.1.2.2.2.2.2.1
private def c83 := give x83 [c72,c71] facts.1.2.2.2.2.2.2.1
private def c84 := give x84 [c81] facts.1.2.2.2.2.2.2.2
private def c85 := give x85 [c78] facts.2.1.1.1.1.1.1
private def c86 := give x86 [] facts.2.1.1.1.1.1.2
private def c87 := give x87 [c74] facts.2.1.1.1.1.2.1
private def c88 := give x88 [c82,c87,c86,c85,c84,c83] facts.2.1.1.1.1.2.2.1
private def c89 := give x89 [] facts.2.1.1.1.1.2.2.2
private def c90 := give x90 [] facts.2.1.1.1.2.1.1
private def c91 := give x91 [c90] facts.2.1.1.1.2.1.2
private def c92 := give x92 [c91] facts.2.1.1.1.2.2.1
private def c93 := give x93 [] facts.2.1.1.1.2.2.2.1
private def c94 := give x94 [] facts.2.1.1.1.2.2.2.2
private def c95 := give x95 [c89,c93,c92] facts.2.1.1.2.1.1.1
private def c96 := give x96 [c94] facts.2.1.1.2.1.1.2
private def c97 := give x97 [] facts.2.1.1.2.1.2.1
private def c98 := give x98 [c96,c95] facts.2.1.1.2.1.2.2.1
private def c99 := give x99 [c58] facts.2.1.1.2.1.2.2.2
private def c100 := give x100 [c64] facts.2.1.1.2.2.1.1
private def c101 := give x101 [] facts.2.1.1.2.2.1.2.1
private def c102 := give x102 [] facts.2.1.1.2.2.1.2.2
private def c103 := give x103 [c102] facts.2.1.1.2.2.2.1
private def c104 := give x104 [] facts.2.1.1.2.2.2.2.1
private def c105 := give x105 [c104] facts.2.1.1.2.2.2.2.2
private def c106 := give x106 [c103] facts.2.1.2.1.1.1.1
private def c107 := give x107 [] facts.2.1.2.1.1.1.2
private def c108 := give x108 [c105,c107,c106] facts.2.1.2.1.1.2.1
private def c109 := give x109 [] facts.2.1.2.1.1.2.2.1
private def c110 := give x110 [c109,c108] facts.2.1.2.1.1.2.2.2
private def c111 := give x111 [c110] facts.2.1.2.1.2.1.1
private def c112 := give x112 [c101] facts.2.1.2.1.2.1.2.1
private def c113 := give x113 [] facts.2.1.2.1.2.1.2.2
private def c114 := give x114 [] facts.2.1.2.1.2.2.1
private def c115 := give x115 [] facts.2.1.2.1.2.2.2.1
private def c116 := give x116 [c61,c88,c100,c99,c98,c97] facts.2.1.2.1.2.2.2.2
private def c117 := give x117 [] facts.2.1.2.2.1.1.1
private def c118 := give x118 [] facts.2.1.2.2.1.1.2
private def c119 := give x119 [] facts.2.1.2.2.1.2.1
private def c120 := give x120 [c119,c118] facts.2.1.2.2.1.2.2.1
private def c121 := give x121 [c120] facts.2.1.2.2.1.2.2.2
private def c122 := give x122 [] facts.2.1.2.2.2.1.1
private def c123 := give x123 [c121] facts.2.1.2.2.2.1.2.1
private def c124 := give x124 [c123,c122] facts.2.1.2.2.2.1.2.2
private def c125 := give x125 [] facts.2.1.2.2.2.2.1
private def c126 := give x126 [] facts.2.1.2.2.2.2.2.1
private def c127 := give x127 [] facts.2.1.2.2.2.2.2.2
private def c128 := give x128 [c125,c124] facts.2.2.1.1.1.1.1
private def c129 := give x129 [c56,c55,c54] facts.2.2.1.1.1.1.2
private def c130 := give x130 [c111,c114,c113,c112,c117,c116,c115] facts.2.2.1.1.1.2.1
private def c131 := give x131 [c29,c28] facts.2.2.1.1.1.2.2.1
private def c132 := give x132 [c57] facts.2.2.1.1.1.2.2.2
private def c133 := give x133 [] facts.2.2.1.1.2.1.1
private def c134 := give x134 [] facts.2.2.1.1.2.1.2
private def c135 := give x135 [c134] facts.2.2.1.1.2.2.1
private def c136 := give x136 [c135] facts.2.2.1.1.2.2.2.1
private def c137 := give x137 [c133,c136] facts.2.2.1.1.2.2.2.2
private def c138 := give x138 [] facts.2.2.1.2.1.1.1
private def c139 := give x139 [c137] facts.2.2.1.2.1.1.2
private def c140 := give x140 [] facts.2.2.1.2.1.2.1
private def c141 := give x141 [c127,c126,c132,c131,c130,c129,c128] facts.2.2.1.2.1.2.2.1
private def c142 := give x142 [c138,c140,c139] facts.2.2.1.2.1.2.2.2
private def c143 := give x143 [] facts.2.2.1.2.2.1.1
private def c144 := give x144 [] facts.2.2.1.2.2.1.2.1
private def c145 := give x145 [] facts.2.2.1.2.2.1.2.2
private def c146 := give x146 [] facts.2.2.1.2.2.2.1
private def c147 := give x147 [c146,c145] facts.2.2.1.2.2.2.2.1
private def c148 := give x148 [] facts.2.2.1.2.2.2.2.2
private def c149 := give x149 [c144,c147,c148] facts.2.2.2.1.1.1.1
private def c150 := give x150 [] facts.2.2.2.1.1.1.2
private def c151 := give x151 [] facts.2.2.2.1.1.2.1
private def c152 := give x152 [c151,c150,c149] facts.2.2.2.1.1.2.2.1
private def c153 := give x153 [] facts.2.2.2.1.1.2.2.2
private def c154 := give x154 [] facts.2.2.2.1.2.1.1
private def c155 := give x155 [] facts.2.2.2.1.2.1.2.1
private def c156 := give x156 [c155,c154] facts.2.2.2.1.2.1.2.2
private def c157 := give x157 [c156] facts.2.2.2.1.2.2.1
private def c158 := give x158 [] facts.2.2.2.1.2.2.2.1
private def c159 := give x159 [c158] facts.2.2.2.1.2.2.2.2
private def c160 := give x160 [c157] facts.2.2.2.2.1.1.1
private def c161 := give x161 [c153,c160,c159] facts.2.2.2.2.1.1.2
private def c162 := give x162 [] facts.2.2.2.2.1.2.1
private def c163 := give x163 [c161] facts.2.2.2.2.1.2.2.1
private def c164 := give x164 [c152,c163,c162] facts.2.2.2.2.1.2.2.2
private def c165 := give x165 [] facts.2.2.2.2.2.1.1
private def c166 := give x166 [c143,c165,c164] facts.2.2.2.2.2.1.2.1
private def c167 := give x167 [c11,c10,c12,c14,c13] facts.2.2.2.2.2.1.2.2
private def c168 := give x168 [c142,c141] facts.2.2.2.2.2.2.1
private def c169 := give x169 [c27,c26] facts.2.2.2.2.2.2.2.1
private def c170 := give x170 [c5,c4,c169,c168,c167,c166] facts.2.2.2.2.2.2.2.2

theorem part4 : ∃t,ElevenRapid.Guided.run 80 (ElevenPair2331.root [4]) t=true :=
  atRoot (p:=x3.1) (fuel:=80) (s:=ElevenPair2331.root [4]) rfl c3.property
theorem part31 : ∃t,ElevenRapid.Guided.run 80 (ElevenPair2331.root [3,1]) t=true :=
  atRoot (p:=x170.1) (fuel:=80) (s:=ElevenPair2331.root [3,1]) rfl c170.property
end OMA.ElevenGuidedChunks

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1.H1 :=
  OMA.Eleven2331Large.from_guided OMA.ElevenGuidedChunks.part4 OMA.ElevenGuidedChunks.part31
