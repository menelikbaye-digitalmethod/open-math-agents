import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1

/-! Erdős #1052, exponent eleven, with 37, 23 and 31 and least successor 61.
This source uses CBaquero's normalized equation in proposed reduction PR #82796,
and the finite census and packed-tree decoder from our two-and-two proof,
PR #67114. Each arithmetic block is checked by the Lean kernel. -/


/-!
# Forest bounds for the exponent-eleven census of Erdős problem 1052

The census through `below_two` comes from `Erdos1052ElevenCensus.lean`.
The remaining forest bounds come from `RapidFourRemaining.lean` through
`coverage_bound`. Their state records whether 37 is present and the unused
factors of three. Both choices of side are covered.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

The source census targets Lean 4.33.1 and formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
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
  deriving Repr

structure Ratio where
  numerator : ℕ
  denominator : ℕ
  deriving Repr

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

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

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
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices,List.mem_insertionSort,List.mem_filter] at hp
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
  simpa only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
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

end OMA.ElevenReplaySound

/-! A faster rational upper bound for each of the four remaining distributions. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
private theorem rapid_smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem rapid_smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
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
      have empty := rapid_smooth_empty shape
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

end OMA.ElevenRemainingWeight
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay
private theorem rapid_inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem rapid_fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem rapid_tail_frac (first : ℕ) (hfirst : 1≤first) :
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

private theorem rapid_smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem rapid_cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem rapid_smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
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
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact rapid_inc_val a (eq ▸ fl))]
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact rapid_inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,rapid_cap_take]

end OMA.ElevenReplayCap

/- Adapted from the 23-and-47 estimate. Each minimal future prime is charged to one ordinary open child. When every
ordinary prime is at least 23 and the ternary budget is spent, only the five
dyadic multipliers below 23 can lead to another future prime. The exact
integer effective floor applies @studer's Graham path bound to this restricted
set of multipliers. The full forest decomposition uses the earlier path
inequality and ordinary-prime uniqueness from the accepted reductions. -/
namespace OMA.ElevenParentRapid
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

private theorem parent_possible {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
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

end OMA.ElevenParentRapid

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

namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes side a s S) :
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

theorem root_old {a s S} (st : Realizes side a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes side a s S) (F : Nat→Nat) (smooth mers : ℚ)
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

end OMA.ElevenParentRapid

namespace OMA.ElevenParentRapid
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

def run (side : Bool) (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices side s (floor s) C)).all (fun p=>run side scale k (after s p))

end OMA.ElevenParentRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenParentRapid
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes side a s S)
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
    rw [rapid_smooth_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,rapid_smooth_tags,r.counts j (mem_Icc.mp jmem).1]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  have mt:=congrArg Core243Large.Frac.val (rapid_tail_frac x (by omega))
  change val (mersenneTail x)=_ at mt
  unfold upper
  rw [rapid_fold_factor _ (smoothCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [rapid_fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>rapid_inc_val v (by have h:=pos w hw; omega)),
    ws,←sint,mt]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenParentRapid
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

theorem coverage_bound {a s S x xs C} (r : Realizes side a s S)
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
    exact ElevenRemainingWeight.rapid_smooth_bound r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm
  · intro R sub h
    apply Core243Large.mersenne_dynamic (x-1) R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    have := lo p (sub hp)
    change x  ≤  p at this
    have hx : 2 ≤ x := hh.1
    omega

end OMA.ElevenParentRapid

/-! Checked dyadic rows used in the 23,31,61 branch.
The row algorithm and the range and completeness proofs are taken from the
credited 23-and-31 certificate. The 2,000 row witnesses are specific to this branch. -/
namespace OMA.P61Rows
open ElevenCensusReplay Core243Event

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
    baseline present s lo hi=ElevenCensusReplay.choices present s lo hi := by
  simp only [baseline,ElevenCensusReplay.choices,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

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

/-- Bit j marks a surviving dyadic candidate 2*d*2^j-1. -/
private def survivors : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, z, m =>
    if m == 0 then [] else
    let xs := survivors n (2*z) (m/2)
    if m%2 == 1 then (z-1)::xs else xs
private def r (d v : Nat) (left right : Cache) : Cache :=
  .node d (((2*d) <<< (v%64))-2) (survivors (v%64) (2*d) (v/64)) left right
private def l (d v : Nat) : Cache := r d v .nil .nil

def rr32 : Cache := (r 1531 1140921448 (r 487 17179870246 (r 111 88516598180 (r 23 133675 (r 3 290820834008043 (l 1 68740716028) (l 9 281475045134705)) (r 61 17593281037609 (l 37 108) (l 69 17469625955))) (r 333 1099511701798 (r 191 39 (l 183 134283800) (l 207 105005206)) (r 383 2236578 (l 367 1073742956) (l 443 34846)))) (r 1101 1048863 (r 827 35195143069867 (r 573 526614 (l 549 283736478563) (l 733 16777251)) (r 887 550427068579 (l 851 524318) (l 1097 2656793))) (r 1329 135504 (r 1149 1342178397 (l 1103 29) (l 1151 32935)) (r 1461 3226 (l 1403 570434073) (l 1471 262193))))) (r 3447 262159 (r 2553 66197 (r 2207 9126838813 (r 1951 21814645023 (l 1719 82194) (l 2199 4202591)) (r 2297 144 (l 2257 1116) (l 2481 133))) (r 3061 94 (r 2663 532639 (l 2657 2191) (l 2927 525)) (r 3303 2165350682 (l 3291 262351) (l 3307 24)))) (r 4413 533 (r 4383 17301524 (r 3547 1073758238 (l 3453 134348822) (l 3987 33555476)) (r 4393 65567 (l 4391 134219799) (l 4397 529))) (r 4603 37 (r 4583 133646 (l 4513 24) (l 4593 17309846)) (r 5853 2625552 (l 5843 166548) .nil)))))
def rr33 : Cache := (r 13751 8388633 (r 9921 2379 (r 7989 603983897 (r 7067 34078747 (r 6597 201719964 (l 6143 149533582041260) (l 6771 16655)) (r 7659 2368529 (l 7103 667) (l 7983 176694047))) (r 8809 66571 (r 8783 41496 (l 8191 4398046516327) (l 8807 32918)) (r 9183 10267 (l 8831 2192) (l 9187 1043)))) (r 12241 21239129 (r 10651 65561 (r 10189 1064981 (l 9927 1107) (l 10641 524303)) (r 11651 19 (l 11201 557090) (l 11743 268435491))) (r 13191 34058 (r 13173 4239 (l 12627 25162) (l 13179 66641)) (r 13539 2424914 (l 13239 4398046511142) (l 13579 268435740))))) (r 20401 67109977 (r 17551 17043737 (r 14207 34393303201 (r 13809 17253465 (l 13779 4294967323) (l 14171 2069)) (r 15607 1054 (l 15583 68719480878) (l 16381 281474976776236))) (r 18371 8915091 (r 18019 88 (l 17559 270415) (l 18363 135180)) (r 19863 73868 (l 18429 4169) (l 20313 2067)))) (r 24573 2097430 (r 23363 2063 (r 22387 1113 (l 21201 33037) (l 22447 1106)) (r 24481 1327138 (l 23371 16778262) (l 24571 1099780064362))) (r 26423 2097302 (r 25253 131096 (l 25231 331) (l 26387 8215)) (r 27023 557071 (l 26473 65567) .nil)))))
def rr16 : Cache := (r 6121 16846943 rr32 rr33)
def rr34 : Cache := (r 42621 524439 (r 35327 146 (r 31953 2097170 (r 28351 4191 (r 27549 8468 (l 27121 1346376986) (l 27617 134219798)) (r 31231 37 (l 28411 67109983) (l 31923 2102160))) (r 35227 1048 (r 35117 34359738400 (l 33603 2261270) (l 35213 41951253)) (r 35311 1367 (l 35229 22020696) (l 35323 4120)))) (r 40617 312912 (r 36767 23 (r 36671 140 (l 36037 1118) (l 36723 32910)) (r 39573 270 (l 36857 33290) (l 40589 131597))) (r 40847 19 (r 40801 9 (l 40737 526478) (l 40811 152)) (r 42513 4366 (l 41247 709) (l 42587 671121566))))) (r 54057 1550 (r 46831 17039380 (r 44893 276 (r 44773 19 (l 44713 273) (l 44873 131610)) (r 46751 524436 (l 46749 67395673) (l 46821 16))) (r 50447 654 (r 49141 1358959647 (l 48991 67125276) (l 49143 805306653)) (r 52587 711 (l 50461 65806) (l 52653 33291)))) (r 56821 5385506848 (r 55287 592 (r 54427 262174 (l 54107 2069) (l 55089 12555)) (r 56701 1060 (l 56647 278555) (l 56767 17435))) (r 63863 33297 (r 61249 1328212 (l 56827 4194328) (l 63603 4620)) (r 67161 787855 (l 63927 33865748) .nil)))))
def rr35 : Cache := (r 85247 2621472 (r 73719 262436 (r 70621 17060949 (r 70351 16781336 (r 70211 32917 (l 70207 25) (l 70271 2075)) (r 70457 33295 (l 70403 10259) (l 70607 44048537))) (r 73327 13 (r 72187 16401 (l 72073 16781340) (l 72223 268435480)) (r 73483 1048848 (l 73443 67599) (l 73713 202765)))) (r 81363 8392725 (r 79367 33293 (r 79161 528654 (l 73727 536879136) (l 79269 8268)) (r 79451 134217750 (l 79419 8464) (l 81233 139406))) (r 84989 523 (r 81659 131089 (l 81581 141) (l 82683 2699)) (r 85233 12939 (l 85053 134218394) .nil)))) (r 105983 34961 (r 94207 40 (r 93487 17 (r 91701 4 (l 89731 1145046110) (l 93391 268435481)) (r 93503 16 (l 93497 134219927) (l 93693 135564))) (r 105639 4364 (r 98047 21 (l 97927 67125278) (l 104859 580)) (r 105691 67108887 (l 105687 262236) (l 105869 15)))) (r 122359 1292 (r 110573 524952 (r 108631 268435480 (l 108111 20758) (l 110169 4362)) (r 113647 32 (l 113257 17430) (l 122211 790548))) (r 127691 18 (r 127539 12362 (l 122497 20) (l 127583 151)) (r 127761 1049616 (l 127727 526990) .nil)))))
def rr17 : Cache := (r 70089 17997 rr34 rr35)
def rr8 : Cache := (r 27077 524308 rr16 rr17)
def rr36 : Cache := (r 170103 166028 (r 146973 8335 (r 140561 23 (r 140247 671350809 (r 134139 11 (l 131071 285230120) (l 134319 77)) (r 140463 14 (l 140407 1044) (l 140527 86))) (r 141307 4210706 (r 141241 16462 (l 140783 545292443) (l 141289 262224)) (r 146683 4366 (l 141311 8421395) (l 146891 2188)))) (r 162947 16 (r 162443 646 (r 147429 16408 (l 147423 270) (l 162171 51532)) (r 162541 263245 (l 162467 524434) (l 162581 19))) (r 169417 1034 (r 163281 527440 (l 163243 19) (l 163369 17891412)) (r 169941 4107 (l 169669 264) (l 170047 16))))) (r 201483 8392722 (r 179461 18 (r 170347 99 (r 170301 327 (l 170111 138) (l 170311 268697623)) (r 170481 69899 (l 170463 41482) (l 178729 16793622))) (r 187003 4116 (r 186521 13 (l 183747 2063) (l 186721 67109909)) (r 195967 41 (l 188393 134217758) (l 196583 131604)))) (r 211711 16 (r 210339 586 (r 202009 5203 (l 201727 1036) (l 202023 267)) (r 210633 4745 (l 210621 5314770) (l 211373 145))) (r 219841 268697883 (r 216219 69708 (l 216191 2054) (l 216967 1074003995)) (r 220391 8912915 (l 220329 19) .nil)))))
def rr37 : Cache := (r 294141 328719 (r 268823 16 (r 255159 19 (r 243207 135 (r 226477 278605 (l 221181 16777241) (l 227291 20)) (r 244973 32781 (l 244089 262162) (l 249727 278548))) (r 262111 68786585699 (r 255699 394514 (l 255383 11) (l 255741 7303)) (r 268637 10763 (l 267973 65548) (l 268643 139277)))) (r 282427 1039 (r 280961 34830 (r 280783 1048591 (l 280491 69645) (l 280843 19)) (r 281079 4259858 (l 281053 277) (l 281543 19))) (r 282621 1314128 (r 282487 89 (l 282481 272) (l 282577 18)) (r 293983 65804 (l 293781 137) .nil)))) (r 326761 1035 (r 324719 131090 (r 317073 4233 (r 303067 16410 (l 294911 30) (l 317043 1049365)) (r 317799 264 (l 317663 140) (l 324333 26))) (r 325859 16 (r 325081 65551 (l 324971 32787) (l 325529 33562647)) (r 326323 1048857 (l 325893 98321) (l 326561 140)))) (r 359143 21 (r 356971 327757 (r 339919 78 (l 339771 623637) (l 340693 17826071)) (r 358409 25 (l 357703 65805) (l 358961 12))) (r 373951 11 (r 367491 1033 (l 359167 20) (l 372641 32789)) (r 374723 133134 (l 373987 17430) .nil)))))
def rr18 : Cache := (r 221139 16912674 rr36 rr37)
def rr38 : Cache := (r 499651 4456469 (r 421727 136 (r 404017 262161 (r 393213 25198614 (r 391711 4259929 (l 376763 131089) (l 393143 8589934623)) (r 402957 77 (l 402417 202) (l 403673 11))) (r 421221 392 (r 414437 17 (l 404037 2065) (l 420759 5131)) (r 421537 22 (l 421479 585) (l 421683 11667476)))) (r 441887 139788 (r 432437 32907 (r 423931 71303190 (l 422417 2066) (l 431087 133262)) (r 440833 23 (l 434491 1073807385) (l 440919 16928788))) (r 452953 16 (r 442291 17422 (l 442269 262491) (l 452917 78)) (r 489843 9963927 (l 453631 1048597) (l 499423 4124))))) (r 524287 17179870306 (r 510767 2059 (r 509823 8206 (r 508633 4364 (l 499711 4121) (l 508787 133140)) (r 510309 529 (l 509893 65805) (l 510331 81939))) (r 511041 102422 (r 510907 17431 (l 510903 32791) (l 510933 32778)) (r 511443 32780 (l 511389 196624) (l 524221 4311744543)))) (r 564973 21 (r 563063 146 (r 561877 262166 (l 560537 2579) (l 562943 8520343)) (r 563393 525 (l 563131 16397) (l 563663 2066))) (r 565241 524310 (r 565179 12301 (l 565133 522) (l 565183 4110)) (r 576571 262172 (l 565247 131084) .nil)))))
def rr39 : Cache := (r 734919 70668 (r 652831 66578 (r 635589 1287 (r 589711 16460 (r 587891 11 (l 587863 268) (l 587901 20879)) (r 606097 1074003997 (l 589751 32792) (l 633287 526355))) (r 650007 6815764 (r 649683 5000 (l 648657 80) (l 649871 8388626)) (r 651653 131086 (l 650901 1371543833) (l 652073 17)))) (r 716323 285216794 (r 681727 28 (r 679727 2184 (l 678233 10) (l 680411 20)) (r 713941 66827 (l 681983 134217752) (l 716017 263181))) (r 718303 15 (r 716383 17 (l 716377 1038) (l 717967 17)) (r 733549 71 (l 718313 2097168) .nil)))) (r 842529 522 (r 786431 25 (r 783421 16777491 (r 745597 1038 (l 734931 7) (l 747871 1048592)) (r 786271 1078001694 (l 783487 24) (l 786333 1052687))) (r 828851 13 (r 807691 1296 (l 807579 2368080) (l 828319 275)) (r 841473 4366 (l 840519 8212) (l 842483 649)))) (r 864727 8 (r 845491 65549 (r 844629 16905 (l 843683 134226070) (l 845281 66573)) (r 847863 1086232 (l 845567 131599) (l 864293 523))) (r 884537 142 (r 880127 136 (l 867871 65815) (l 881343 4617)) (r 884733 16777747 (l 884591 524326) .nil)))))
def rr19 : Cache := (r 577459 262163 rr38 rr39)
def rr9 : Cache := (r 374783 2574 rr18 rr19)
def rr4 : Cache := (r 127863 12305 rr8 rr9)
def rr40 : Cache := (r 1173313 4122 (r 1022079 526 (r 977651 17 (r 909151 1090519065 (r 908287 278561 (l 906943 26) (l 909127 67108889)) (r 909247 16402 (l 909201 33806) (l 976319 10))) (r 999241 17427 (r 978871 82957 (l 977679 8200) (l 979501 5392)) (r 1020937 23 (l 1019313 40973) (l 1021807 17425)))) (r 1123387 1031 (r 1075227 32846 (r 1048573 268501023 (l 1048447 4456547) (l 1074809 10)) (r 1076883 4361 (l 1075273 4108) (l 1123327 17))) (r 1127311 1048848 (r 1126793 2097175 (l 1124351 147) (l 1127263 1048592)) (r 1153183 20 (l 1130289 1035) (l 1155547 263186))))) (r 1304123 527 (r 1243311 265 (r 1178623 285212699 (r 1175743 15 (l 1175133 40973) (l 1175807 13)) (r 1179429 262169 (l 1179421 1096) (l 1179639 536870936))) (r 1299743 10 (r 1296881 32785 (l 1267251 4295) (l 1297313 2192)) (r 1302881 138 (l 1301749 20) (l 1303473 143)))) (r 1498831 5130 (r 1322499 10 (r 1306243 15 (l 1304777 526) (l 1306951 16463)) (r 1495231 264 (l 1490707 1034) (l 1498269 75))) (r 1568767 4195348 (r 1564481 17 (l 1499133 32787) (l 1566847 16)) (r 1572607 262167 (l 1572511 5141) .nil)))))
def rr41 : Cache := (r 1762949 12 (r 1689301 83886103 (r 1656271 65551 (r 1611497 524302 (r 1608561 329 (l 1572861 16859223) (l 1610509 70)) (r 1614853 15 (l 1611803 8207) (l 1615149 81931))) (r 1685631 4105 (r 1681611 9 (l 1656601 16397) (l 1683027 263374)) (r 1688693 648 (l 1686721 8) (l 1688829 2097234)))) (r 1729747 11 (r 1724347 73 (r 1693121 524437 (l 1690179 1032) (l 1695721 1349)) (r 1729411 327758 (l 1727389 1292) (l 1729713 71825))) (r 1733071 25 (r 1730537 140 (l 1729787 34828) (l 1732747 12)) (r 1762181 524303 (l 1758727 12) .nil)))) (r 2043631 67108889 (r 1818217 17 (r 1812667 21 (r 1769111 27 (l 1763703 1056917) (l 1769167 263182)) (r 1816063 21 (l 1814431 4259862) (l 1816543 268435479))) (r 1959967 14 (r 1949613 32785 (l 1818291 5341202) (l 1959371 32911)) (r 2034341 13 (l 1994623 69668) (l 2039129 17)))) (r 2150431 66573 (r 2045949 17428 (r 2045181 4109 (l 2043647 532495) (l 2045619 11)) (r 2148051 1416 (l 2096893 25) (l 2149149 779))) (r 2246527 17484 (r 2241661 18 (l 2150569 76) (l 2245601 524308)) (r 2248447 13 (l 2248423 272) .nil)))))
def rr20 : Cache := (r 1572663 14 rr40 rr41)
def rr42 : Cache := (r 2980927 16398 (r 2597807 2061 (r 2350263 2574 (r 2254481 2073 (r 2252101 1052696 (l 2251771 4195613) (l 2252321 12)) (r 2259967 24 (l 2259847 18) (l 2260967 163859))) (r 2358813 2567 (r 2351603 9 (l 2350847 34827) (l 2352769 72)) (r 2359293 561553 (l 2358999 4589140) (l 2597659 72)))) (r 2725543 1052697 (r 2606801 7 (r 2600027 2058 (l 2599951 1290) (l 2603613 131087)) (r 2715107 2108051 (l 2713099 264) (l 2720829 6361107))) (r 2861623 271 (r 2727741 326 (l 2727603 33554452) (l 2727899 2228250)) (r 2871391 262163 (l 2869921 78) (l 2938503 65547))))) (r 3223361 32782 (r 3014633 32918 (r 2991641 14 (r 2986981 16650 (l 2980937 33291) (l 2988451 20)) (r 2997723 37386 (l 2997601 8) (l 3006097 1038))) (r 3145327 16394 (r 3135487 1051 (l 3128771 14) (l 3137153 559118)) (r 3145719 327767 (l 3145341 8392786) (l 3145721 2064)))) (r 3382271 524306 (r 3369981 65804 (r 3352241 136 (l 3225681 3081) (l 3365883 647)) (r 3374731 17 (l 3371629 74) (l 3380379 11))) (r 3459549 4106 (r 3458761 1052689 (l 3455467 12) (l 3459389 131596)) (r 3466081 332 (l 3462787 74) .nil)))))
def rr43 : Cache := (r 4494807 49163 (r 3905247 134 (r 3623299 8 (r 3535869 73741 (r 3523211 524307 (l 3485659 1074790490) (l 3525399 5134)) (r 3538151 144 (l 3538147 17) (l 3538287 132121))) (r 3633151 20 (r 3627739 16463 (l 3624223 4109) (l 3628927 4194385)) (r 3890643 65675 (l 3636991 17) (l 3890869 4103)))) (r 4082679 16913 (r 3917981 524309 (r 3910419 16908 (l 3908917 17417) (l 3910567 262224)) (r 3995647 20 (l 3989017 4194329) (l 4077053 14))) (r 4305857 9 (r 4091201 19 (l 4086143 34493956127) (l 4194271 1048859)) (r 4493053 1114127 (l 4493023 4118) .nil)))) (r 4718583 16778009 (r 4505791 5389 (r 4497399 131087 (r 4497343 270 (l 4496859 523) (l 4497347 20)) (r 4502731 1048848 (l 4497569 523) (l 4502819 131090))) (r 4703207 15 (r 4521409 269 (l 4507241 2064) (l 4700541 33034)) (r 4717989 608241240 (l 4706301 266253) (l 4717997 131091)))) (r 5189251 4194330 (r 5079363 4616 (r 5056343 141 (l 4849627 4194331) (l 5066487 19)) (r 5187037 16 (l 5182167 3078) (l 5189139 8211))) (r 5213969 11 (r 5200067 9 (l 5199499 15) (l 5213891 137)) (r 5438001 8 (l 5429327 654) .nil)))))
def rr21 : Cache := (r 3471487 17431 rr42 rr43)
def rr10 : Cache := (r 2248703 2099728 rr20 rr21)
def rr44 : Cache := (r 6755313 2263057 (r 5983869 2424854 (r 5743721 10 (r 5718841 14 (r 5448189 518 (l 5443293 4369) (l 5454873 131091)) (r 5727769 1289 (l 5718961 17) (l 5739841 77))) (r 5968289 8713 (r 5879901 9 (l 5746627 4194322) (l 5961367 76)) (r 5975071 269 (l 5972011 269) (l 5983807 18)))) (r 6290679 81996 (r 6103023 521 (r 6011827 30 (l 6004003 12) (l 6028553 21)) (r 6273923 131601 (l 6267367 1044) (l 6290047 84))) (r 6446907 33811 (r 6291437 8423442 (l 6290681 16) (l 6441217 1103)) (r 6626491 8 (l 6464219 524) (l 6755071 17))))) (r 7256783 32784 (r 7047193 16 (r 6942967 262160 (r 6772483 65818 (l 6771013 16) (l 6932161 74)) (r 6971317 16399 (l 6970541 137) (l 7045271 21))) (r 7076439 82003 (r 7054811 17 (l 7052543 2105872) (l 7070593 4374)) (r 7250779 66836 (l 7077879 1298) (l 7255477 263181)))) (r 7835939 131085 (r 7454871 138 (r 7265417 141 (l 7257853 25) (l 7273087 19)) (r 7810839 78 (l 7782563 565391) (l 7821133 4108))) (r 7995391 83952730 (r 7977547 15 (l 7836007 16402) (l 7995331 1046)) (r 8154467 524302 (l 8152173 142) .nil)))))
def rr45 : Cache := (r 9437157 2097237 (r 9014527 1036 (r 8618629 1350 (r 8182359 5385 (r 8176629 75 (l 8174583 8202) (l 8182143 526355)) (r 8570743 1048849 (l 8183223 2182) (l 8601701 142))) (r 8993791 15 (r 8980453 4108 (l 8968591 4361) (l 8993169 81997)) (r 9007087 20 (l 8996863 65552) (l 9009353 13)))) (r 9404933 652 (r 9043899 17417 (r 9036353 2062 (l 9018367 4195346) (l 9043871 2063)) (r 9225343 4118 (l 9043967 32778) (l 9239899 1048847))) (r 9427841 26 (r 9411459 1095 (l 9406461 4296) (l 9412511 137)) (r 9436023 18874900 (l 9435977 8335) .nil)))) (r 10451797 1099 (r 10404817 17 (r 10391167 17419 (r 9698107 1111 (l 9437171 32781) (l 10378647 1036)) (r 10398961 1094 (l 10395557 5) (l 10399923 12))) (r 10416041 149 (r 10414461 32909 (l 10413731 140) (l 10414463 32909)) (r 10433513 33294 (l 10426837 1103) (l 10448513 10255)))) (r 11469823 19 (r 10872669 331 (r 10857367 71 (l 10456977 521) (l 10860427 16409)) (r 11422339 1037 (l 10911707 34838) (l 11461777 79))) (r 11953987 4210707 (r 11922733 14 (l 11479681 262162) (l 11942071 69646)) (r 11967583 1048606 (l 11967051 2184) .nil)))))
def rr22 : Cache := (r 8174527 1039 rr44 rr45)
def rr46 : Cache := (r 14548881 525583 (r 13288291 16 (r 12535807 16402 (r 12057083 32914 (r 12048961 20971612 (l 12007273 20) (l 12050431 99)) (r 12058601 22 (l 12058531 1048591) (l 12534271 4456469))) (r 12582813 8400916 (r 12580093 27 (l 12540421 1310994) (l 12581357 33554459)) (r 12893753 9 (l 12892351 14) (l 13261133 8333)))) (r 13942783 12 (r 13822121 137 (r 13521723 8330 (l 13410301 264) (l 13529071 20748)) (r 13837519 1049873 (l 13836157 1103) (l 13940231 140))) (r 14152603 22 (r 14143487 524307 (l 14140381 348) (l 14152599 327759)) (r 14153463 131085 (l 14152877 131089) (l 14546291 8912920))))) (r 16777183 31 (r 15990781 19 (r 15597639 69645 (r 15546501 71 (l 14906439 264) (l 15596869 73)) (r 15679721 15 (l 15643007 35343) (l 15988771 22))) (r 16348887 68 (r 16329879 66575 (l 16314003 11) (l 16344567 262159)) (r 16352257 7 (l 16349023 4113) (l 16363953 2059)))) (r 17989571 13 (r 17951607 32789 (r 17936033 536870937 (l 17196457 1102) (l 17951421 32912)) (r 17979697 80 (l 17978533 65811) (l 17987383 17))) (r 18018683 139279 (r 18006511 263 (l 17993537 2097685) (l 18014167 262165)) (r 18034747 80 (l 18020201 2191) .nil)))))
def rr47 : Cache := (r 20828901 4106 (r 18874313 2132117 (r 18487087 262157 (r 18085659 16394 (r 18075391 65548 (l 18068243 532623) (l 18084233 32912)) (r 18087913 16 (l 18087743 14) (l 18478651 16652))) (r 18854531 32781 (r 18802101 67661 (l 18489307 16398) (l 18821769 527)) (r 18874111 1047 (l 18872037 131153) (l 18874311 7)))) (r 20268909 8777 (r 19396213 21 (r 18874367 32922 (l 18874343 12) (l 19396177 1040)) (r 20265213 517 (l 19398619 262169) (l 20265939 9))) (r 20789449 16398 (r 20739869 14 (l 20317449 16656) (l 20781283 16777235)) (r 20828891 17 (l 20797921 1291) .nil)))) (r 22923553 1048847 (r 21714647 8201 (r 20890601 2069 (r 20865967 16462 (l 20855531 2061) (l 20876431 16398)) (r 20904001 16396 (l 20899597 76) (l 20913917 8203))) (r 21812633 524302 (r 21751967 2182 (l 21745337 138) (l 21752337 136)) (r 21819253 4110 (l 21813247 1105) (l 22922593 268435491)))) (r 23982271 72 (r 23859103 267 (r 23857573 4115 (l 22957897 1044) (l 23858617 1101)) (r 23935487 529 (l 23932641 2118) (l 23981723 527))) (r 24100861 4194326 (r 24096451 17039382 (l 23986173 144) (l 24097921 17)) (r 24117179 18 (l 24114281 20) .nil)))))
def rr23 : Cache := (r 18035481 266575 rr46 rr47)
def rr11 : Cache := (r 11967743 2061 rr22 rr23)
def rr5 : Cache := (r 5441281 74 rr10 rr11)
def rr2 : Cache := (r 905797 1052 rr4 rr5)
def rr48 : Cache := (r 29097947 2067 (r 27728647 262222 (r 26415121 5131 (r 25100287 82 (r 25079311 262161 (l 25072651 334) (l 25083391 1046)) (r 25765969 262157 (l 25161727 17) (l 25828037 33554460))) (r 27057809 17 (r 27021311 2062 (l 26503951 65549) (l 27034687 14)) (r 27587089 1351 (l 27108329 525) (l 27671491 4171)))) (r 28305791 526355 (r 28280761 5451 (r 28219383 163852 (l 28177631 8388628) (l 28276229 19)) (r 28283523 521 (l 28281221 144) (l 28305197 136))) (r 29061667 11 (r 28989019 65549 (l 28311489 16393) (l 29003263 1048593)) (r 29092027 16406 (l 29064703 17) (l 29092351 1042))))) (r 32618007 9 (r 31359487 15 (r 31241193 392 (r 31130251 1289 (l 29828263 267) (l 31134501 4169)) (r 31285649 2097685 (l 31243383 32787) (l 31344031 332813))) (r 31977481 66581 (r 31959331 1098 (l 31370931 8405139) (l 31975711 4114)) (r 31981567 21 (l 31981507 1045) (l 32536277 526482)))) (r 34267017 199 (r 32732919 523 (r 32695109 131084 (l 32660343 8) (l 32698359 71)) (r 33548287 24 (l 32735121 206) (l 33554167 1050))) (r 35874367 17419 (r 34409469 1805 (l 34392427 12) (l 34409471 12)) (r 35960823 11 (l 35945323 69645) .nil)))))
def rr49 : Cache := (r 41704321 65547 (r 37618201 16400 (r 36077567 11 (r 36021847 4194323 (r 36011551 267 (l 35983249 76) (l 36021819 13328)) (r 36069493 15 (l 36046327 80) (l 36074431 262158))) (r 36175871 12 (r 36151293 136 (l 36143941 1051) (l 36175803 7)) (r 36977503 17 (l 36971917 12) (l 37602813 262)))) (r 38797201 4373 (r 37744073 524309 (r 37743907 16401 (l 37703173 1048594) (l 37743983 532496)) (r 37748663 2097171 (l 37748439 2097174) (l 38792539 1065040))) (r 41610211 65615 (r 40530163 9 (l 39783399 8) (l 41478587 519)) (r 41691341 139 (l 41654923 264) .nil)))) (r 47699563 14 (r 43622603 8203 (r 43412581 7 (r 41792581 267 (l 41708731 70731) (l 43405381 1292)) (r 43609051 14 (l 43441711 5132) (l 43609087 16))) (r 45876329 524 (r 43638873 534546 (l 43630591 278) (l 43646643 1063442)) (r 45940801 1037 (l 45878809 12) (l 47697857 9)))) (r 48228539 12 (r 47970751 16395 (r 47814661 336 (l 47773027 1036) (l 47962591 5243923)) (r 48103057 14 (l 47972343 392) (l 48228331 65547))) (r 50142241 1048592 (r 50137111 1376527 (l 50063201 8388626) (l 50138623 13)) (r 50200193 8334 (l 50145301 16654) .nil)))))
def rr24 : Cache := (r 35978743 19 rr48 rr49)
def rr50 : Cache := (r 62343849 69713 (r 55405507 12 (r 54036027 2057 (r 50331549 2097233 (r 50317313 10 (l 50200573 20) (l 50320351 82964)) (r 51470649 263 (l 51464663 2695) (l 53010427 12))) (r 54106443 12 (r 54042623 32779 (l 54042501 2066) (l 54053029 17)) (r 54216703 15 (l 54179863 11) (l 55272901 264)))) (r 57885797 139 (r 56622933 2056 (r 56437631 137 (l 56345323 4109) (l 56610423 17)) (r 56623031 20 (l 56622939 16398) (l 56623101 2063))) (r 58064453 2058 (r 58006231 67108885 (l 57987583 4105) (l 58044379 1033)) (r 58186459 16464 (l 58182907 79) (l 58195857 4195409))))) (r 65338817 13 (r 63955267 19 (r 62566703 137 (r 62486703 2057 (l 62486673 2061) (l 62517349 67371034)) (r 63831577 1037 (l 62645477 32783) (l 63926143 4115))) (r 65072899 70 (r 63963007 67109975 (l 63962953 271) (l 65072363 2567)) (r 65257011 32783 (l 65242901 14) (l 65320677 2056)))) (r 71839021 264 (r 67108351 1048856 (r 65413247 144 (l 65396717 8205) (l 65457783 6411)) (r 68767779 71 (l 68600897 138) (l 71728549 15))) (r 71958519 1288 (r 71919889 1300 (l 71896003 276) (l 71957979 10)) (r 72065761 16397 (l 72056671 65554) .nil)))))
def rr51 : Cache := (r 83327737 1039 (r 75497327 33554584 (r 75234871 1097 (r 72342843 139 (r 72302583 524302 (l 72286411 81) (l 72336931 16396)) (r 73801051 262166 (l 72351537 72) (l 73927453 10))) (r 75483647 32782 (r 75300861 16649 (l 75250173 4103) (l 75401743 271)) (r 75487967 15 (l 75487823 131084) (l 75497251 13)))) (r 82956023 145 (r 79499341 17674 (r 77585041 16400 (l 75497467 21) (l 77585077 22)) (r 81063933 32909 (l 81063783 12) (l 81268657 1039))) (r 83192539 6 (r 83028031 4366 (l 82958989 65548) (l 83028087 77)) (r 83315527 12 (l 83315327 10249) .nil)))) (r 94036617 10 (r 86809231 1048592 (r 83583691 1048592 (r 83410529 13 (l 83407171 65616) (l 83562473 33290)) (r 83618779 69644 (l 83592517 7) (l 84934539 1289))) (r 87293841 11 (r 86992951 1048911 (l 86813381 12) (l 87282963 5)) (r 93723579 264 (l 89484789 6) (l 93744369 4114)))) (r 96194737 13 (r 95929027 16463 (r 95435929 1036 (l 94078461 6) (l 95629321 22)) (r 96075043 65553 (l 95944701 1032) (l 96186913 15))) (r 100278271 16394 (r 100126211 32911 (l 96468233 524303) (l 100138817 11)) (r 100335583 65557 (l 100323367 67108892) .nil)))))
def rr25 : Cache := (r 72116201 32782 rr50 rr51)
def rr12 : Cache := (r 50200543 23 rr24 rr25)
def rr52 : Cache := (r 115785727 12 (r 108432257 8913426 (r 103155993 133 (r 100662501 330 (r 100646911 4116 (l 100644861 2066) (l 100650623 2570)) (r 102801051 2120 (l 100663097 139283) (l 103069381 6))) (r 108065457 3 (r 107585883 2185 (l 106019383 17) (l 107709687 135)) (r 108232567 10 (l 108232337 521) (l 108232703 131217)))) (r 110869477 73 (r 108526463 2571 (r 108452417 2063 (l 108440649 69484633) (l 108453879 275)) (r 110343763 267 (l 108526591 1034) (l 110701631 32778))) (r 112852097 138 (r 111541421 141 (l 111087583 10) (l 112808439 6)) (r 113220787 82 (l 112876037 18) (l 113220837 83))))) (r 137636427 5 (r 127836937 10 (r 116391603 32780 (r 116259977 9 (l 116013019 17) (l 116354243 32908)) (r 127640353 16777238 (l 116391677 139) (l 127648057 11))) (r 130827261 456 (r 127910473 4111 (l 127860223 16781335) (l 127926013 4115)) (r 130916619 37748756 (l 130891773 14) (l 137534087 166029)))) (r 144230917 1048 (r 143917029 1032 (r 143828263 65548 (l 143756293 11) (l 143898939 14)) (r 144161791 22 (l 144149441 13) (l 144227137 5))) (r 144685617 6 (r 144283847 9 (l 144283481 142) (l 144572821 75)) (r 150208321 65549 (l 147829207 1042) .nil)))))
def rr53 : Cache := (r 183517183 13 (r 162316489 1352 (r 155188027 21 (r 150975647 140 (r 150601719 780 (l 150601629 263) (l 150862721 17)) (r 150994647 145 (l 150976367 13) (l 155170303 4109))) (r 162127503 140 (r 162041233 272 (l 161806797 3085) (l 162125673 1575823)) (r 162159087 76 (l 162149881 81932) (l 162312723 7)))) (r 174565593 392 (r 167174737 78 (r 166767917 520 (l 162715489 1037) (l 166814341 331857)) (r 173985901 18 (l 169869087 6) (l 174133137 69))) (r 183388423 13 (r 174587571 4210707 (l 174565917 70) (l 182991169 14)) (r 183483581 8 (l 183393937 16395) .nil)))) (r 200548351 16777239 (r 192127363 8 (r 190763257 5 (r 187552047 2061 (l 187460019 270414) (l 187674593 12)) (r 191472811 4372 (l 191264707 14) (l 191889021 4168))) (r 192805441 1301 (r 192389107 262159 (l 192362083 1114387) (l 192413329 79)) (r 200277443 526 (l 195329573 2059) (l 200523871 4103)))) (r 201325053 131217 (r 200801921 524302 (r 200669701 17 (l 200555743 273) (l 200800771 279573)) (r 201281407 1038 (l 201261061 20971544) (l 201325001 138))) (r 216169763 10 (r 214718157 517 (l 206303337 14) (l 215146837 1036)) (r 216868059 11 (l 216170013 526991) .nil)))))
def rr26 : Cache := (r 150600579 325 rr52 rr53)
def rr54 : Cache := (r 255852511 1073741917 (r 232175263 9 (r 225678347 131598 (r 221833793 11 (r 221403153 34831 (l 221400859 76) (l 221403263 5)) (r 225116993 19 (l 222437599 14) (l 225558017 10))) (r 226450941 1029 (r 226205229 1094 (l 225750519 8209) (l 226441673 32907)) (r 226492401 2129 (l 226491753 4105) (l 232024927 1039)))) (r 255295627 80 (r 232783871 2059 (r 232714501 16398 (l 232492457 8719) (l 232731739 74)) (r 249946581 4232 (l 237736089 1543) (l 255265123 4111))) (r 255721471 79 (r 255327769 1037 (l 255311743 4123) (l 255658267 12)) (r 255850531 4111 (l 255813121 1034) (l 255850591 1100))))) (r 288268927 16400 (r 287797329 266256 (r 261831159 147471 (r 261582327 2568 (l 261574681 65548) (l 261828243 5)) (r 287435777 137 (l 275254409 8202) (l 287781399 131343))) (r 288092407 9 (r 287834103 65676 (l 287833563 131853) (l 287896591 7)) (r 288225129 16394 (l 288173819 525) (l 288267457 16)))) (r 300367937 8 (r 289145641 73 (r 288561457 77 (l 288537253 266) (l 288620177 14)) (r 295179067 15 (l 289404699 73) (l 295829467 10))) (r 301934583 16 (r 301006749 521 (l 300951713 10250) (l 301689761 15)) (r 301989307 18 (l 301987503 525) .nil)))))
def rr55 : Cache := (r 392292603 2064 (r 382074967 8 (r 348869503 65547 (r 333262219 1311759 (r 325295469 24 (l 324625437 2059) (l 332797527 2054)) (r 348719681 2060 (l 333630373 4112) (l 348830117 15))) (r 366288163 4110 (r 349044727 79 (l 349042073 8) (l 349174809 8459)) (r 366745633 270 (l 366721447 7) (l 381526027 74)))) (r 384302371 16 (r 382967807 526481 (r 382889893 18 (l 382517287 1096) (l 382921059 5)) (r 383692867 16393 (l 382991897 8202) (l 383778039 518))) (r 384826657 16398 (r 384780049 4363 (l 384303103 18) (l 384826291 17)) (r 385875209 14 (l 385565281 266520) .nil)))) (r 433815497 32906 (r 402650111 32785 (r 401208331 1034 (r 401023261 13 (l 400506563 2567) (l 401162407 74)) (r 401291941 17 (l 401285281 4111) (l 402497551 66588))) (r 431965693 266 (r 424085749 6 (l 412278991 10) (l 430331949 261)) (r 432930811 74 (l 432448323 4616) (l 433814081 18)))) (r 451508741 34828 (r 445811557 13 (r 442800571 16460 (l 442297519 1288) (l 442988201 2055)) (r 445865983 13 (l 445865947 16402) (l 451507967 32784))) (r 464908837 13 (r 463824859 1097 (l 452883159 1034) (l 464052223 268)) (r 465042943 18 (l 464984027 8200) .nil)))))
def rr27 : Cache := (r 310377607 16 rr54 rr55)
def rr13 : Cache := (r 216907749 75 rr26 rr27)
def rr6 : Cache := (r 100628483 11 rr12 rr13)
def rr56 : Cache := (r 603213943 12 (r 536866807 4194325 (r 511442941 13 (r 465567743 33564692 (r 465463441 332 (l 465420811 337) (l 465564081 38924)) (r 510655051 17417 (l 510593689 12) (l 511378561 4171))) (r 511705021 16464 (r 511611391 14 (l 511595011 14) (l 511701181 13)) (r 523305983 8 (l 522056079 1033) (l 523656449 12)))) (r 577111537 12 (r 575301313 270 (r 573989401 5 (l 561192061 10) (l 575167361 32911)) (r 575737489 74 (l 575359111 16394) (l 576453923 522))) (r 578713601 144 (r 577146769 4170 (l 577122913 19) (l 578288561 138)) (r 590322097 1097 (l 578719721 8) (l 601522651 16399))))) (r 666524179 12 (r 603975159 13 (r 603897857 8201 (r 603378371 32782 (l 603319813 9) (l 603454337 145)) (r 603906047 10617491 (l 603902587 79) (l 603971551 20))) (r 648591849 1030 (r 620677663 269 (l 603978587 16) (l 620755771 4199442)) (r 664209459 8208 (l 664202577 135) (l 665205721 333)))) (r 698351579 14 (r 695943607 15 (r 667291201 16394 (l 666614881 16460) (l 668704831 7)) (r 698089453 13 (l 696741503 649) (l 698342107 12))) (r 748334371 4110 (r 735074881 4103 (l 732026641 65612) (l 735076291 5449)) (r 765935229 523 (l 765795369 8203) .nil)))))
def rr57 : Cache := (r 927934507 1036 (r 848171461 1032 (r 802582351 267 (r 802193407 21 (r 771226177 19 (l 771129091 4107) (l 771745841 142)) (r 802321771 8 (l 802285591 278542) (l 802521571 269))) (r 805300211 11 (r 802683397 262158 (l 802668511 1043) (l 805169153 135)) (r 848114689 10 (l 845283871 16715) (l 848135941 272)))) (r 884600161 1294 (r 868211711 22 (r 865787903 2097296 (l 865776161 15) (l 865861621 4105)) (r 882750103 7 (l 882730201 262157) (l 884422681 4360))) (r 901793537 8333 (r 889837567 14 (l 889796521 6) (l 891731857 75)) (r 905182081 8 (l 903020247 517) .nil)))) (r 1023279391 4108 (r 930955231 272 (r 930833941 16393 (r 929972489 11 (l 928085467 1035) (l 930084251 13)) (r 930883087 1034 (l 930841621 15) (l 930926881 16458))) (r 931135487 131084 (r 930997313 5 (l 930983899 264) (l 931132821 1038)) (r 1003503593 17 (l 1001138933 12) (l 1021186891 264)))) (r 1073733343 1048600 (r 1045438337 16 (r 1023408223 271 (l 1023408163 17) (l 1023410041 21518)) (r 1047314267 142 (l 1047188187 5) (l 1073602561 77))) (r 1150723729 1029 (r 1148763177 523 (l 1096690513 4108) (l 1149493381 1032)) (r 1151334117 5 (l 1151320771 11) .nil)))))
def rr28 : Cache := (r 768604009 1035 rr56 rr57)
def rr58 : Cache := (r 1539297457 262160 (r 1331521547 8 (r 1183315759 8 (r 1156604641 1102 (r 1152907113 4103 (l 1152720931 14) (l 1152909309 327757)) (r 1157625627 16523 (l 1156606111 1048658) (l 1180843903 65557))) (r 1207721987 8388626 (r 1206762497 16 (l 1203780901 4109) (l 1206907523 142)) (r 1241286619 83 (l 1207956031 13) (l 1241504179 15)))) (r 1396176281 12 (r 1337325817 12 (r 1333366417 11 (l 1331526019 13) (l 1336090177 10)) (r 1391873437 1031 (l 1388943841 75) (l 1391883301 10))) (r 1526982169 8 (r 1396692243 16 (l 1396431107 139) (l 1462058659 10)) (r 1531871227 74 (l 1530037921 21516) (l 1539166753 1048591))))) (r 1735261987 12 (r 1605172357 17422 (r 1543204867 4194330 (r 1542443527 24 (l 1542265537 10) (l 1542450883 16)) (r 1604842507 9 (l 1543492073 2056) (l 1605165697 16460))) (r 1610600063 12 (r 1610251231 1034 (l 1605365263 12) (l 1610283007 18)) (r 1696332193 9 (l 1610600421 4108) (l 1735248969 4616)))) (r 1811532663 10 (r 1804935159 333 (r 1777399807 15 (l 1774633411 1094) (l 1777401343 7)) (r 1810070657 11 (l 1809959439 69) (l 1811349549 341))) (r 2006018011 266 (r 1811935761 1415 (l 1811628031 13) (l 1861853761 65549)) (r 2042609977 75 (l 2042479393 15) .nil)))))
def rr59 : Cache := (r 2415616001 557071 (r 2297805687 13 (r 2090234177 139404 (r 2046820351 262158 (r 2046445507 7 (l 2045763583 1048594) (l 2046816223 65549)) (r 2088224343 6156 (l 2082321727 76) (l 2089937123 521))) (r 2147074051 1073741914 (r 2094585651 1158 (l 2090840993 2061) (l 2095054737 8)) (r 2147477503 1048605 (l 2147205121 4107) (l 2147483647 29)))) (r 2314878953 32780 (r 2313163681 5 (r 2306281567 16401 (l 2305814527 9) (l 2308447249 7)) (r 2313212221 1041 (l 2313209281 10) (l 2314760197 26))) (r 2413293061 264 (r 2366631259 81 (l 2365267291 14) (l 2412989263 11)) (r 2413817347 1042 (l 2413523843 10) .nil)))) (r 3053753761 335 (r 2668299437 8712 (r 2593564371 138 (r 2482573237 16397 (l 2415916031 2060) (l 2483008987 15)) (r 2663632051 4365 (l 2594407113 10) (l 2666096827 7))) (r 2793401099 12 (r 2790454207 21 (l 2669028001 1032) (l 2793398287 8)) (r 2934090433 14 (l 2793406279 16462) (l 2934308497 12)))) (r 3209681953 265 (r 3125088157 9 (r 3077969473 13 (l 3074400643 10) (l 3084529603 11)) (r 3208749151 65613 (l 3204441953 32781) (l 3209166847 1100))) (r 3210739711 1296 (r 3210331393 269 (l 3210135427 27) (l 3210343183 4107)) (r 3221200029 519 (l 3220545541 1049) .nil)))))
def rr29 : Cache := (r 2045625097 13 rr58 rr59)
def rr14 : Cache := (r 1151453623 13 rr28 rr29)
def rr60 : Cache := (r 4722693061 329 (r 4084475713 21 (r 3611627469 7 (r 3463151611 14 (r 3458721339 8265 (l 3458720207 8203) (l 3458727927 10255)) (r 3549266821 16397 (l 3469842583 11) (l 3606390661 1030))) (r 3712416571 1037 (r 3623868093 646 (l 3611959457 11) (l 3623878463 9)) (r 3723858181 14 (l 3715993921 5) (l 3723935707 16393)))) (r 4294148101 263188 (r 4176413369 10 (r 4093478401 16459 (l 4084987903 65555) (l 4093609411 78)) (r 4189241867 10 (l 4180394627 2058) (l 4190109687 523))) (r 4602675977 2057 (r 4386175977 70 (l 4294434817 17) (l 4403874653 9)) (r 4612301377 262223 (l 4606381189 17417) (l 4616894131 4168))))) (r 5881593833 647 (r 4830937091 134 (r 4826001541 1032 (r 4733262481 6 (l 4723269631 332) (l 4815105157 11)) (r 4827605921 9 (l 4826581519 11) (l 4827630091 266))) (r 5193564867 8204 (r 4965146623 13 (l 4831801263 2065) (l 4966041727 16)) (r 5559624727 11 (l 5332199421 262) (l 5586801939 1100)))) (r 6417544087 17419 (r 6157226161 20 (r 6127438179 4168 (l 6107507521 4173) (l 6156702241 13)) (r 6416617891 9 (l 6169772641 16653) (l 6417498301 82958))) (r 6440345761 1034 (r 6421428901 262221 (l 6421299361 73) (l 6440329381 10)) (r 6441222153 2568 (l 6440609921 2056) .nil)))))
def rr61 : Cache := (r 9224602753 19 (r 7998290481 5 (r 7224150573 518 (r 6926798737 6 (r 6900509199 263 (l 6442450941 17420) (l 6917443581 6)) (r 7219740663 11 (l 7133801317 6) (l 7223241159 7))) (r 7446659257 11 (r 7431856771 72 (l 7430929411 5127) (l 7439778817 72)) (r 7447641847 16461 (l 7447585291 15) (l 7449026961 6)))) (r 8588345347 11 (r 8187265783 10 (r 8170488121 1031 (l 8028028721 8) (l 8183022721 9)) (r 8369752401 8 (l 8351825893 6) (l 8378597079 1035))) (r 9204107137 70 (r 8588877823 24 (l 8588861443 13) (l 8802925491 136)) (r 9211805329 6 (l 9210674007 520) .nil)))) (r 12297675139 74 (r 10627595127 2060 (r 9446539261 1096 (r 9444809551 10 (l 9233180353 8) (l 9446534491 14)) (r 9662459903 520 (l 9630014347 7) (l 9663600087 294925))) (r 11737235089 327 (r 10676160193 267 (l 10662409281 5131) (l 11169343673 5)) (r 12254963709 4105 (l 12252460993 65806) (l 12254963711 8)))) (r 12880396651 3 (r 12314379289 332 (r 12312221329 13 (l 12311913121 10) (l 12313392739 65547)) (r 12879905251 69648 (l 12347805697 23) (l 12879921631 4476947))) (r 14123929591 4104 (r 13879449751 268 (l 12882255877 8) (l 13882057947 69)) (r 14169808893 11 (l 14166926041 9) .nil)))))
def rr30 : Cache := (r 6442432509 16396 rr60 rr61)
def rr62 : Cache := (r 24590894371 9 (r 19306229413 5 (r 16371946051 74 (r 14892409387 72 (r 14446491273 264 (l 14238572767 5) (l 14881390591 15)) (r 16051120997 2055 (l 14895283693 13) (l 16339913059 12))) (r 18449209861 10 (r 17176674313 65552 (l 16374560767 16402) (l 18394769161 73)) (r 18893078521 74 (l 18452568593 8330) (l 18893730619 11)))) (r 19864184671 16402 (r 19327297527 10380 (r 19323666459 71 (l 19310537633 2063) (l 19324919807 2189)) (r 19327352823 18 (l 19327351807 12) (l 19864071859 4107))) (r 23474423569 7 (r 21248097817 13 (l 20832841773 9) (l 21353547781 4109)) (r 24045081751 5131 (l 23538430943 8200) (l 24478808401 7))))) (r 28984909869 72 (r 25685917687 12 (r 25682774017 6 (r 24628764817 17418 (l 24623814499 16651) (l 24679236193 65548)) (r 25685392351 65547 (l 25685344417 9) (l 25685590657 71))) (r 27701725257 5 (r 25764036607 74 (l 25761391237 4) (l 25766633469 520)) (r 28892982537 8 (l 27758873029 72) (l 28896657399 519)))) (r 38654279681 137 (r 32748875227 1035 (r 29790568447 1099 (l 29681156059 9) (l 32679903103 4110)) (r 36764891127 1033 (l 34355150881 9) (l 36898418191 70))) (r 49391505409 65548 (r 49009881733 4117 (l 42794426107 74) (l 49019854847 33291)) (r 51521734027 72 (l 51371835391 1048659) .nil)))))
def rr63 : Cache := (r 137421905953 12 (r 98507423743 65551 (r 73772735521 68 (r 57982055421 265 (r 57098580079 8 (l 56788269091 10) (l 57702319621 4)) (r 68718821377 16397 (l 59580471259 70) (l 68718952447 22))) (r 79456667611 65548 (r 77308141571 2060 (l 77043589537 8) (l 79441739887 5)) (r 85646127289 9 (l 79456894939 268) (l 89377792037 7)))) (r 119050085377 10 (r 102742950529 261 (r 98716384321 10 (l 98705080321 76) (l 102742885381 5)) (r 103057326241 73 (l 102743670781 4107) (l 103058112511 265))) (r 137412739231 1100 (r 130996502467 10 (l 127972933299 10) (l 133932515319 5131)) (r 137421389857 73 (l 137420996737 11) .nil)))) (r 295006624321 8 (r 158883479737 7 (r 147057569921 2186 (r 137437511683 263 (l 137422045183 268) (l 137437872127 12)) (r 151144552411 12 (l 147167116673 137) (l 154449830701 1031))) (r 206119764041 12 (r 205485705091 12 (l 197398110211 20971541) (l 206116487167 16406)) (r 261438842689 11 (l 221358587327 8204) (l 294739877043 646)))) (r 886566813687 9 (r 781760962783 13 (r 549687132289 71 (l 549684503041 4104) (l 604578209791 4109)) (r 788126498449 77 (l 788124243601 7) (l 789731073097 75))) (r 1648919292421 69 (r 1099301897731 16394 (l 1045754908801 73) (l 1580528078881 65548)) (r 29220215651041 264 (l 2471753677697 8) .nil)))))
def rr31 : Cache := (r 51539607551 12 rr62 rr63)
def rr15 : Cache := (r 14219214811 13 rr30 rr31)
def rr7 : Cache := (r 3446009037 2058 rr14 rr15)
def rr3 : Cache := (r 465416971 1098 rr6 rr7)
def rr1 : Cache := (r 25034561 11 rr2 rr3)

def table := rr1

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

private theorem checked_node {d hi : Nat} {ps : List Nat} {l r : Cache}
    (ok : (0 < d && ps == scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) = true)
    (left : validate l = true) (right : validate r = true) :
    validate (.node d hi ps l r) = true := by
  simp only [validate, ok, left, right, Bool.true_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified32 : validate rr32=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified33 : validate rr33=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified16 : validate rr16=true := checked_node (by decide +kernel) verified32 verified33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified34 : validate rr34=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified35 : validate rr35=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified17 : validate rr17=true := checked_node (by decide +kernel) verified34 verified35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified8 : validate rr8=true := checked_node (by decide +kernel) verified16 verified17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified36 : validate rr36=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified37 : validate rr37=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified18 : validate rr18=true := checked_node (by decide +kernel) verified36 verified37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified38 : validate rr38=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified39 : validate rr39=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified19 : validate rr19=true := checked_node (by decide +kernel) verified38 verified39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified9 : validate rr9=true := checked_node (by decide +kernel) verified18 verified19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified4 : validate rr4=true := checked_node (by decide +kernel) verified8 verified9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified40 : validate rr40=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified41 : validate rr41=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified20 : validate rr20=true := checked_node (by decide +kernel) verified40 verified41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified42 : validate rr42=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified43 : validate rr43=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified21 : validate rr21=true := checked_node (by decide +kernel) verified42 verified43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified10 : validate rr10=true := checked_node (by decide +kernel) verified20 verified21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified44 : validate rr44=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified45 : validate rr45=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified22 : validate rr22=true := checked_node (by decide +kernel) verified44 verified45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified46 : validate rr46=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified47 : validate rr47=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified23 : validate rr23=true := checked_node (by decide +kernel) verified46 verified47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified11 : validate rr11=true := checked_node (by decide +kernel) verified22 verified23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified5 : validate rr5=true := checked_node (by decide +kernel) verified10 verified11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified2 : validate rr2=true := checked_node (by decide +kernel) verified4 verified5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified48 : validate rr48=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified49 : validate rr49=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified24 : validate rr24=true := checked_node (by decide +kernel) verified48 verified49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified50 : validate rr50=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified51 : validate rr51=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified25 : validate rr25=true := checked_node (by decide +kernel) verified50 verified51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified12 : validate rr12=true := checked_node (by decide +kernel) verified24 verified25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified52 : validate rr52=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified53 : validate rr53=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified26 : validate rr26=true := checked_node (by decide +kernel) verified52 verified53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified54 : validate rr54=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified55 : validate rr55=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified27 : validate rr27=true := checked_node (by decide +kernel) verified54 verified55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified13 : validate rr13=true := checked_node (by decide +kernel) verified26 verified27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified6 : validate rr6=true := checked_node (by decide +kernel) verified12 verified13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified56 : validate rr56=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified57 : validate rr57=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified28 : validate rr28=true := checked_node (by decide +kernel) verified56 verified57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified58 : validate rr58=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified59 : validate rr59=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified29 : validate rr29=true := checked_node (by decide +kernel) verified58 verified59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified14 : validate rr14=true := checked_node (by decide +kernel) verified28 verified29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified60 : validate rr60=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified61 : validate rr61=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified30 : validate rr30=true := checked_node (by decide +kernel) verified60 verified61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified62 : validate rr62=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified63 : validate rr63=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified31 : validate rr31=true := checked_node (by decide +kernel) verified62 verified63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified15 : validate rr15=true := checked_node (by decide +kernel) verified30 verified31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified7 : validate rr7=true := checked_node (by decide +kernel) verified14 verified15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified3 : validate rr3=true := checked_node (by decide +kernel) verified6 verified7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified1 : validate rr1=true := checked_node (by decide +kernel) verified2 verified3
theorem all_checked : validate table=true := verified1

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
    choices present s lo hi=ElevenCensusReplay.choices present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [choices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]


end OMA.P61Rows

/-! The guided prefix and chunk proofs are adapted from the registered
37/23/31 two-and-two certificate. The candidate catalogue may retain
composites, and any rejected candidate must pass a sound compositeness check.
The original cut uses the unshifted weight when the parent estimate is
disabled, including states with an open 19. -/


namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo ≤ p ∧ p ≤ hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- Zero requests the reference test, one keeps the candidate, and a larger
value proposes a proper divisor. Keeping an extra number merely adds a case. -/
def hintedReject (hint : Nat → Nat) (p : Nat) : Bool :=
  match hint p with
  | 0 => excludesComposite p
  | 1 => false
  | d+2 => Core243Event.divisorReject p (d+2)

theorem hintedReject_sound (hint : Nat → Nat) {p : Nat} (hp : p.Prime) :
    hintedReject hint p = false := by
  unfold hintedReject
  split
  · exact Bool.eq_false_iff.mpr (fun h => excludesComposite_sound h hp)
  · rfl
  · exact Bool.eq_false_iff.mpr (fun h => Core243Event.divisorReject_sound h hp)

/-- A certificate can replace this lookup with numeric hints. The proof of
catalogue completeness holds for every possible lookup function. -/
def hints (_p : Nat) : Nat := 0

def choicesWith (hint : Nat → Nat) (side : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded side).contains p && validShape s.parts p &&
    !hintedReject hint p)).insertionSort (· ≤ ·)

private theorem transfer_mem (hint : Nat → Nat) {side a s S p lo hi}
    (r : Realizes side a s S) (hp : p ∈ S) (old : p ∈ choices side s lo hi) :
    p ∈ choicesWith hint side s lo hi := by
  simp only [choices, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true] at old
  simp only [choicesWith, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true]
  exact ⟨old.1, old.2.1, by simp [hintedReject_sound hint (r.state.future _ hp).1]⟩

private theorem transfer_catalog (hint : Nat → Nat) {side a s S lo hi}
    (r : Realizes side a s S) (lo2 : 2 ≤ lo)
    (old : Cata s.openPrimes.toFinset S ((choices side s lo hi).map (tag s)) hi) :
    Cata s.openPrimes.toFinset S ((choicesWith hint side s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choicesWith,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2 ≤ p ∧ p ≤ hi
    omega
  · intro p hp small used
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (old.cover p hp small used)
    have same : q=p := congrArg ElevenRemainingWeight.Entry.p eq
    subst q
    exact List.mem_map.mpr ⟨p,transfer_mem hint r hp hq,eq⟩

inductive Plan where
  | node (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Plan)

def decode (C : Nat) (suff : List Nat) (x : Nat) : Nat :=
  if x==0 then C+1 else
  let v:=x-1
  let p:=suff[v/6]?.getD 0
  let t:=[1,2,4,8,16,23][v%6]?.getD 1
  shifted p t
def getPrices (s : Node) (xs : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  if codes.isEmpty then prices s xs C else s.openPrimes.zip (codes.map (decode C xs))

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

def run (side : Bool) : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=choicesWith hints side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)
end OMA.ElevenParentRapid.GuidedFull
namespace OMA.ElevenParentRapid.GuidedFull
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

private theorem no_failure {side : Bool} {a s S x xs scan rich codes} (r : Realizes side a s S)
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

private theorem take_covers {side : Bool} {a s S hi C p rich codes} (r : Realizes side a s S)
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

theorem run_sound {side : Bool} {a} (ha : 262 ≤ a) (fuel : Nat) (s : Node) (t : Plan) (S : Finset Nat)
    (real : Realizes side a s S) : run side fuel s t≠true := by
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
    let ps:=choicesWith hints side s (floor s) C
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  C+1)
      then false else
        (((match ps.drop kids.length with | []=>true | q::qs=>hi < q || failure s C rich codes q qs) &&
        kids.length ≤ ps.length) && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)))=true at h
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
    have cat:=choices_catalog (present:=side) real.state real.nodup (real.first_two.trans (le_max_left _ _))
      (fun q hq=>low.trans (least q hq)) limit (fun q hq rw lim=>choice_mem real hq rw lim)
    obtain ⟨pair,next⟩:=Bool.and_eq_true_iff.mp h
    have cover:=(Bool.and_eq_true_iff.mp pair).1
    have member := take_covers real ha hp least top wide kids.length ps (transfer_mem hints real hp mem)
      (transfer_catalog hints real (real.first_two.trans (le_max_left _ _)) cat) cover
    obtain ⟨⟨t,q⟩,mq,e⟩:=zip_cover kids ps member
    change q=p at e
    subst q
    exact ih _ t (S.erase p) (after_realizes real hp least short) (List.all_eq_true.mp next _ mq)

end OMA.ElevenParentRapid.GuidedFull

namespace OMA.ElevenGuidedFullChunks
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull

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

abbrev Pool := Bool → Node → Nat → Nat → List Nat

def checkWith (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=pool side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>checkWith pool side refs k (after s p) t)

abbrev check := checkWith (choicesWith hints)

/-- A table or specialized enumerator can prove the same subtree claim by
agreeing with the reference catalogue on every input. -/
theorem useExact {pool : Pool}
    (same : ∀ side s lo hi, pool side s lo hi = choicesWith hints side s lo hi)
    {side refs k s t} (ok : checkWith pool side refs k s t = true) :
    check side refs k s t = true := by
  have eq : pool = choicesWith hints := funext fun side => funext fun s =>
    funext fun lo => funext fun hi => same side s lo hi
  subst pool
  exact ok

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

theorem sound {side : Bool} (refs : List Point) (witness : Nat→Plan)
    (known : ∀i q,refs[i]?=some q → ElevenParentRapid.GuidedFull.run side q.1 q.2 (witness i)=true) :
    ∀k s t,check side refs k s t=true → ElevenParentRapid.GuidedFull.run side k s (fill witness k t)=true := by
  have hit (i k s) (h : refMatch refs i (k,s)=true) :
      ElevenParentRapid.GuidedFull.run side k s (witness i)=true := by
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
    | step => simp [check,checkWith] at h
  | succ k ih =>
    intro s t h
    cases t with
    | ref i => exact hit i (k+1) s h
    | step scale rich codes kids =>
      simp only [check,checkWith] at h
      simp only [fill,ElevenParentRapid.GuidedFull.run,List.length_map]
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
          apply all_zip (fill witness k) (fun t p=>check side refs k (after s p) t)
            (fun t p=>ElevenParentRapid.GuidedFull.run side k (after s p) t) (fun t p=>ih (after s p) t)
          exact h.2

abbrev Closed (side : Bool) (p : Point) := ∃t,ElevenParentRapid.GuidedFull.run side p.1 p.2 t=true

theorem join {side : Bool} (p : Point) (refs : List {q : Point // Closed side q}) (tree : Tree)
    (yes : check side (refs.map Subtype.val) p.1 p.2 tree=true) : Closed side p := by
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

theorem atRoot {side : Bool} {p : Point} {fuel : Nat} {s : Node} (eq : p=(fuel,s)) (done : Closed side p) :
    ∃t,ElevenParentRapid.GuidedFull.run side fuel s t=true := by
  subst p
  exact done

end OMA.ElevenGuidedFullChunks


namespace OMA.ElevenGuidedFullChunks
open Finset ElevenCensusReplay ElevenReplaySound
theorem close {side : Bool} {fuel : Nat} {s : Node} (done : Closed side (fuel,s)) :
    ∀ (a : Nat) (S : Finset Nat), 262 ≤ a → ¬Realizes side a s S := by
  obtain ⟨plan,hplan⟩ := done
  intro a S ha real
  exact ElevenParentRapid.GuidedFull.run_sound ha fuel s plan S real hplan

abbrev Box := Point × Tree
abbrev Ticket (side : Bool) := {x : Box // Closed side x.1}
abbrev good (side : Bool) (x : Box) (rs : List Box) := check side (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
def give {side : Bool} (x : Box) (rs : List (Ticket side)) (ok : good side x (rs.map Subtype.val)) : Ticket side := by
  refine ⟨x,join x.1 (rs.map (fun r=>⟨r.val.1,r.property⟩)) x.2 ?_⟩
  simpa only [good,List.map_map,Function.comp_def] using ok
end OMA.ElevenGuidedFullChunks

/-! The registered 23-and-31 case and its minimum-61 child have the same
valuation multiset. This shares the count and balance transfer from our
two-and-two proof in PR 67114. The public reduction for that split is PR 55301. -/
namespace OMA.ElevenPair211Bridge

open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound ElevenGuidedFullChunks

private abbrev forbidden : Finset ℕ := {3,5,7,11,17,19,37,43,67,83,257,331,661}

private theorem counts211 {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 4)
    (small : ∀ r ∈ R, cost r ≤ 2) (two : count R 2 = 1) (j : ℕ) (hj : 0 < j) :
    ([2,1,1] : List ℕ).count j = count R j := by
  have sum := (partition_value R (fun r hr => (small r hr).trans (by decide))).trans total
  change count R 1 + 2*count R 2 + 3*count R 3 + 4*count R 4 + 5*count R 5 = 4 at sum
  have above (k : ℕ) (hk : 2 < k) : count R k = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨mem, e⟩ := Finset.mem_filter.mp hr
    exact (Nat.not_lt_of_ge (small r mem)) (by simpa only [e] using hk)
  rw [above 3 (by decide), above 4 (by decide), above 5 (by decide)] at sum
  by_cases j1 : j = 1
  · subst j
    have one : count R 1 = 2 := by omega
    rw [one]; decide
  by_cases j2 : j = 2
  · subst j; rw [two]; decide
  have zero := above j (by omega)
  simp [zero, Ne.symm j1, Ne.symm j2]

private def root211 (L : List ℕ) (z m : ℕ) : Node :=
  ⟨L, [2,1,1], denominator 4 L.toFinset, z, m+1⟩

private theorem realize211 {L : List ℕ} {z m a : ℕ} {R : Finset ℕ}
    (min4 : 4 ≤ m) (nd : L.Nodup)
    (old : ∀ r ∈ L.toFinset, r.Prime ∧ 5 ≤ r)
    (known : ∀ r ∈ L.toFinset, r ≤ m ∨ r ∈ forbidden)
    (pr : ∀ r ∈ R, m < r ∧ r.Prime ∧ r ≠ 2 ∧ r ∉ forbidden)
    (bal : (2^a+1)*2^z*(∏ r∈R,(r+1)) = 2^(a+1)*denominator 4 L.toFinset*(∏ r∈R,r))
    (no257 : ∀ r ∈ R, ¬257 ∣ r+1) (total : ∑ r∈R,cost r = 4)
    (small : ∀r∈R,cost r ≤ 2) (two : count R 2 = 1) : Realizes true a (root211 L z m) R := by
  have ds : Disjoint L.toFinset R := by
    apply disjoint_left.mpr
    intro r hr hR
    rcases known r hr with h|h
    · exact (Nat.not_le_of_gt (pr r hR).1) h
    · exact (pr r hR).2.2.2 h
  have st : State a z 4 L.toFinset R :=
    ⟨old,fun r hr => ⟨(pr r hr).2.1, by have := (pr r hr).1; omega⟩,ds,no257,total,bal⟩
  refine ⟨st, rfl, nd, (show 0 ∉ ([2,1,1] : List ℕ) by decide), counts211 total small two,
    (show ([2,1,1] : List ℕ).sum ≤ 5 by decide),
    fun r hr => (pr r hr).1, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro r hr hR
    exact (pr r hR).2.2.2 ((show (excluded true).toFinset ⊆ forbidden by decide) hr)
  · change 2 ≤ m+1; omega

theorem registered {fuel : ℕ}
    (done : Closed true (fuel, ⟨[37,23,31],[2,1,1],549173277,30,32⟩)) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1.H3 := by
  refine ⟨261,?_⟩
  intro a R _ ha _ pr bal blocked total small two
  exfalso
  apply close done a R ha
  change Realizes true a (root211 [37,23,31] 30 31) R
  exact realize211 (by decide) (by decide) (by decide) (by decide) pr
    (by simpa only [show denominator 4 ([37,23,31]:List ℕ).toFinset = 3^4*257*37*23*31 by decide] using bal)
    (fun r hr => (blocked r hr).2.2) total small two

/-- Exact normalized minimum-61 equation in CBaquero's proposed reduction, PR 82796.
The additional valuation constraints in that reduction can be retained as premises. -/
theorem minimum61 {fuel a : ℕ} {S : Finset ℕ}
    (done : Closed true (fuel, ⟨[37,23,61],[2,1,1],1080631287,31,62⟩)) (ha : 262 ≤ a)
    (pr : ∀ r ∈ S, 61 < r ∧ r.Prime ∧ r ≠ 2 ∧ r ∉ forbidden)
    (bal : (2^a+1)*2^31*(∏ r∈S,(r+1)) = 2^(a+1)*1080631287*(∏ r∈S,r))
    (no257 : ∀r∈S, ¬257 ∣ r+1) (total : ∑r∈S,cost r=4)
    (small : ∀r∈S,cost r≤2) (two : count S 2=1) : False := by
  apply close done a S ha
  change Realizes true a (root211 [37,23,61] 31 61) S
  exact realize211 (by decide) (by decide) (by decide) (by decide) pr
    (by simpa only [show denominator 4 ([37,23,61]:List ℕ).toFinset = 1080631287 by decide] using bal)
    no257 total small two

end OMA.ElevenPair211Bridge

namespace OMA.ElevenPresent211PairP61
open ElevenCensusReplay ElevenGuidedFullChunks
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
private def x136 : Box := ⟨(77,⟨[23,61,191,887],[2],549781713963,40,888⟩),unpack2331 112 0x1f50972b8c4b3b4826802090f36ad39a486614a0c0e9208b2f228254c4139c8254c49004100453f248679a004300413990600860082008200826072081e1c86427809a310c0104e7209e4e81222dc8469f299d1e0e80104d45eb873112b8d43f164530dd00209e0c00412cea77abead3f3002099195ea0209e198e09209e9e530330a48607cae0643e61374b0474c7256248a8d4dc61d4f327b72d3ffb4ef219c3a1d9296b212798662a3cee1e63cc341e61a0e09209d54e536df18927320c6893daf04a0c69fb31c25af3104f06c0209311964422cf347a486075396df36de0b229f2c08e1747863fe80846e680e8ca3919c8629add06bf9b58a8dda1356123b6f3104f490c87c6d88986bf53f53f0a0fc4a0cf490cd520dbe904c04950dcc0be09d1a3f6b88b22ff6bfb5⟩
private def x137 : Box := ⟨(74,⟨[37,23,191,16381,17551],[1],36029611722814341,56,17552⟩),unpack2331 99 0xc9d5532c51d48b190b9391a4aedff427443184ba167669f27e1e6f2290f8b7f03c3f790cc39cdb4fe448a7a9f03cfa4d409e0219ec1c7877ec3d061e2d0edfce62e37ced0e7171bcec483047022cc93ec07a9e409ff807f21e043ce3f9653866d96f946437196ba8a188c9d3b233dbf2d36920cb79342459c4a5b8f4637ea9e403663caff80b7a123dfe02dda78b784515acfcb4e2df1a78b75e83ae2d5dd4493ee8e78470f6d8082742e4bac3b6f86dbdbc3f873ec842644abfd061e800413f980104fbe9fb2e16ee5fe81d16a48cac859ccf623cf1a7b7fb4dd1cd481b5a04e650c53d2433986a2e0626f7453795d04e1132c10ec93d0a58b2ebbda731d9279a65f4c3b36a7fae5be4670f8b61fc48200827deff65f11bfc8ff7badaeb7e5fa3e26419cc413e5fc9fa9⟩
private def x138 : Box := ⟨(76,⟨[37,23,191,1097,8191],[1],1126058255506497,51,8192⟩),unpack2331 107 0x3a4564524caeb229e46b429876fd69f41cd4d73274127d80f669f0ff9c0f29cc154861db9be65ce6f69419cdd4f04c42c21d6853039040301b9cdb7f61e30fe4dd60f16893b06b628921da453e0db171bb06db948430ca6c0ba0969f523f836ca61b6e9bb00104c29219cc2adf235a24aeb239b61e470f691487e7f0e90a75bbf5914f06dfcc07b6af02603b7eea2e7347b4e6e47f520fd0f6de1e83b4e800546edb9386a77980e917627da73709f151b6801c3bc8673cc054356ff5204e1f3fc3790cfc05bed316f69de4339fa34ecb61151bb6cff5173980d243790ce6d31518f87f0f5487e34c3b5914ec1ad0a43d408f09bdbd2348a43e30104f4db1519214f3b2e387b6f90dbfc19b6db30452c12cc187105e0474d3148f002ad4852c1368737a9856853649a60252708da6c3b4ffc3b564791f2094c5504812965324948ed7628cdb0a8ca8b066fd2413d2413f98ed398⟩
private def x139 : Box := ⟨(73,⟨[37,61,191,1151,6143,8191,94207,131071],[],79228348168556025128249493649,97,131072⟩),unpack2331 171 0x3532a1bc59a30b16211be61cf1f301efb920c16fff30448a79e01f37ec03dfde4336fa603cfa77edbf21d0f3aa047b0ca4ffdb7f038b70f41ec26036691f45f332df0cc6f368a869c141d1bab00db120d3839e1f228900413e5236c1230f4260370291bd1c0906e08e3180dc8c14f3da07e66e0014d4875b74fe4d8609a24f920dc0cd127e0522c7004100433fe2413fd34d0600827e9a37fe81c7fe600ffe0668d3f4dcc98ff30730104ff890cfd36443fc8904361a60364837023833f99366bd36e6871a19e1f321987918da93419fc5c609a0cff19a6c503f417f0c2ffb0104f9e87e0f219fcc07ff64df5f9404321f16ff9036e7a85e483739a0cfc3cca7c333859ff409a140980dca49c69d04fe1cd7f840cffd80821e0d938208c6036d3a19cdde123e7873e1e3daa43034de2d4df3f1ea9fa55060cd3629b5372a1b98f94d1c63c18369d0ce9b870211bde6e780a8de7cfea43e7d24391fc22410124906d9b459264e3737826b69e120dda2893fc027fdb8873c287f6e0b7f3c36c8fc1e4500413f80df8461f6daa0794fc33739edf08f79e1c787c5a3a375da3d171b5d93a3c27876f3fc3790cfef219e193f0d000867f026054fce6c7da78e460e7f41f0bc8a7b4e460208b769e07f862473e54306d1449f6a69be5038fce2e306d1e873769a194f4a1fe007d260f219fde433b781fdbe98010fe3c8a61db7f0bc8670f8b7876f8343d4fc1a149e3fda450546a48118cda19f4d187df83f31fc5a53866da7d238063637645433e0a14fb06627c4df629a6fe1ff83c8607e1f15196d1b3a40fee6e0a2d3e391229b4f1c9002189bf30527fe938336e6149ff⟩
private def x140 : Box := ⟨(73,⟨[23,61,191,6143,8191,131071,170347],[],77371800848989684616163241,87,170348⟩),unpack2331 218 0x4546edab120cfe59c3bc9676490682653cd0a1c3c23f98e26f694d37cf0104e61b69d669023f69c9bb4e7fe903b21a40c6669ed3ed87bd9241a0785c6e8a86db1838cf0e47bf58914fef229c38b787c4827e6bcff35e91a199b0fe91a18d3f7914b4f9fc3e2412d39f1bc5ec544b43fb122929db027a6f30f4de71b86df64474687da2c72a9fc08a24ec53852df137d0a863d61fc890cf1c39f6fd3982ad87f9341848371fa4268339b920db534d8661f91a92a9c09da4a727c3e24336e1f4b87a6b6e1edb0f3dbfb4d8a7f3fc4dbc8643ef2181e7d83ca7873f629e13609aa7f01318b8c1fd23431a7ef2296994cffa6c6da6538dd48b8df8052783c86692a980dfef2198728f2189bccdaa21e2dba14df94380827e02dfc0ffc1e473f8b7f303ffe2413f380de26fb7fb71b1b3150c18fcdeb9cc746ed920cb8e1a4586a1cda7dfdf0691487fe1a4ffed36dfb4c75a4d0069384eedb4f010c546f0ffb4bc8a7e0787f8f010c0104f781e1fbc8a43e687f1e503e16f6151972b50fe6a42dc19da737bd369ccd1f9e987f7cd4864f8c876e3053fe00dfba903f549d80fb49e1f9f0f9ffb24a77da5e433fc691b824f627b2d3cfad5267fca47f7478683c0a8d043b4cde1fb3b40f284836034ec3d9479a90b3d07a483024361b19a2c73938cc920d03c53e6862c703f7bfa0e26cded69a6ff980827386ddbece900ffb4e21e6eb896c3a9e52dded31bf48007f7914fff0fcdf81ffd81a7ec3637300f26dbf99187e24103d3e6a71829edbb40fdb614ec3c5a2e37cf60e7c171bdb070fa5a180dedadfed5a5433078746eb9b1638c4df9a5bdb0c6e39a1b87936d920d8e0494fb021fe17914f0c3e61ec187e3fdb7e439b4de7ff16d530f23dca6fff29bc3dbcc4237a41c209260363348fd707b8a8dec03c9b6fe6461f8904e7a61e3433db6d218b8df5cab7a8b98c3d4f20074993f69c9ff4ee8000e8d0f98048a9ffd69edbda14f643e6d27e1ef2189bfc3ff0790cff84ff0791469f951fcc06a4fb7fbea2e6787a9e7cf9f5039b9c349edcfed3ce7fa19b23f687f3ed10⟩
private def x141 : Box := ⟨(75,⟨[37,23,61,191,1151,6143,8191],[],147576990810563171591,68,8192⟩),unpack2331 197 0x3270e5e8d2bcda473e06fde17ee1e36fc26fe141b7850ff6f03ebc1b7370489dfd043e6d3fe1379e01eb908f0bf43e800413959b6920cb78f4cd03019f09002ad736a24eb6d87e7f0fe7eebb46ce18fc36ffe8bf06dafd0785a45023f2187e3010cf836c3f8a03f30007f89faecf2181fc87f3a3f0f6e01fa0f0e1e49386d229f06dfc283f0790cfc1e433ffff037914fc0e63f913b618fe9f81cd23f0e0f6cf680dfe11219fb069f8189fe9fc5b458e7c23896fcde0c7ff80780413e17914f84d1f01687ffe6c906ae5bfdbf073e1d07c239cc3f401edcb0906c7d76df35b73216120de90e28d006a908dd9b6defc0b48a62a37031f22a334db438a8dc09fd2604fea34e43e91a67fb4b6c0413db9d91469ea73e999f073b4da453b4e83d240ff49069f05914ed2db9da6dff0ef219d20736dcfb4241bb72478d8d0241b1f87cf239e1bc8a7d40c3fd40f9fb4f9cfef5003c5460f4fe92114b769f47804300413e17914fe600c3d26c1f6da7bcf0ed229f68dbb4fa0298730749a00c6c6e60c0670c546db8b368a7f01a453ea702f059f2f219e1bc867fc3ea9e07e9bf12099bea7000f48103f0790c29c60b7f816dfa7a9c0627748184efec8f171bd6c7b0a7f40cf7f801e3636dcd3bf03790ce2a3703e7f503cf48f0cf69cf9fda712098d8db73241a47e07890c0c6c6db930189069c04908db72c3c18a86ab7db727d7c73d45a1d5d1cc5465b4d271a3342b7211a3d3302868b120de457b7d2115c3ad8a7d64721d6453c1cdf203a8877473d470fc6df43c602081cf1ffe6808607ffcc1b568afb795c0ce1746df037bf6df85b70cdf3fbee8011401040104ede77b86dbfc0cfe1de433b03c69e20c33620be095e99b37e9f304fed87f⟩
private def x142 : Box := ⟨(76,⟨[37,23,61,191,1151,8191],[1],72070807818930411,57,8192⟩),unpack2331 101 0x7ae624cb38350e76cd0b60e24e11fab4241be361b3db4db024edb0f2d0e7dd01e6d8041024837c5386e8e61cdf69fbedb6a1c151b6c3261ff22453f0db9ff0f69fc1e010cf5329cf769b6fda62ded3b4d207a1f87c3d37e6e07b4e7615fc28004300412903e6cb755a1cfe6039d8786603cf187ce3fe839bcef70db7ed0cff9840e1f03f372d0c77d10866d0c950dde95f04c60c3c1d1e6c3fe2d86cfdfb0350e73b66af027f87e1c7cf80b7f36c62a37d8205a7c3fcdb0ff98fe0dbfc03846c3ed86b747c5ffcdc6e4c469cb71d527861b34f57033cd7fb687363f3ad0a43ac8a781a9601f36da6fde01040db82a37ffcd4f45e04f54f1d67831b6474d317f3e3fd4e0cffe5fc283e141f2509b1db4f98e1cc72696540413fa0fe83fa0⟩
private def x143 : Box := ⟨(77,⟨[37,23,61,191,1151],[1],8798780102421,44,1152⟩),unpack2331 196 0xacbaa499d211273a04e1b5e7daea61b5e705914fc94290d2473e5285004130a48607ccdf819a11f7a011cda528300413b449040d266fd245209292081cd4db00860692d9240e413a4a0cf659be10c3f823d3bf5f9e8d5cb2aaa782c8e7e0300e526fb60bc09cd86651e4224f3dab4db4b0cf9b0049ecb429b4f1fc9f1a6d976b5656c1852c13eefcbe72096753a0209c12833d243369b6c3908f05914fb049876ffe1fb04ae522ce7ae8224f5d0cb4ec3f287db7049f63f69f87e9383c867f41e8fea9d6e8abd82575f6e0d8546f8137f53e9209f53c3691c00a9a78609bd385c0ce74b4290eb4283632a798ae9136db281b6f1518a067e9221faed3b4e171a5435a799efc0ff8710e3637c0fb4fa0fc1e43387e0df370e4702769cffdb69a53cdfd502961929a50669a92199bc4d08ebe1e75f94c3308a17cad0a401e0dcd6c1c0ef692c872cb51670e63c26f8768fe141863347eb9ff0c6627dbae07f5c3fc2db5e53f876101f7ef85006df91f86821db5807e5fbc2fc1e7bdc337f029db361bd0f8c04121db7187e64e1f3980e7361fafc05bf83c867af1e433f0790ce7c10db867f6c90e669d83b3442a196fddb6a24e1da30fe5e0104f0de453d1278150d1839a4f01efe11219e6c2912dc36df8687e6d1e433f9b41bf361493609da77bb7cff49f0e7b4f7960e6db7b3406be09e07e4769de43004136151b0fa21f98ac3e568538580082785fa1f41f09b86db0fcc30f6e8d83d9aa3d2a1bb37066be47d9e903f6fe904122d341006ae61cc7a4826dab6⟩
private def x144 : Box := ⟨(75,⟨[37,191,1471,2927,8191],[2],576478407661105437,60,8192⟩),unpack2331 107 0x588b6b533cb291a2eb30c489d4f8118527ffaf8171b5f45169f7fba9acd69f36fd4c468149cdf472316b75a7b4602190fa726f69ba3c1b5770af369ecf2190f6f0fdbf207f987321a678bb4f9415d8779b4e8369e2d49d6328d3ed1d37e3f07e7f80433fa0f836fc2dbe1747c28369b65b5115aa57fca69b75e6d3e62d3e82d3e604d42916008a785b61fcffe1c261fe13fda01ff41fb40ffe83f2512c119cb0c4790fc8c3f1ff41e57ffab6e1edbe43cdeb30c5ed221f3693afe0209d79f44ff30020802080209fcc008258b796b43eff0f7ff038ff0f9831198b2ece02080209afc7351a119398ac8490fa0f2ba0f17a0f2ba00104d64d7c7f7b4fea6ce53be1790ccd4846360323682e37b1b5d87ded180a8dadb28c188d5998ae4b20b0fb43⟩
private def x145 : Box := ⟨(77,⟨[37,61,191,1471],[2,1],4400220971403,43,1472⟩),unpack2331 189 0x151c8499e4b218a74b54df12c33eb22969f3169f9b7846d22853c1b073e9a60104fdb7f3d211f0ba3c340cea077fb495feed36dfedb0e7b7ff4ec747d46fd241170b500aa1ed75412c0fb5fd34ded971b5fd7f01807b60fd8c36fbd26597586a11d8760d861da453a90666e0a8d0e1d8b1d527b6f960209e9208bc6248b24d073990a7fa4a67409e7b5e74091dad7d1eb5afad7e594fb5f96b42a1126296aa35a80867f31afafcbe67961f41f51d6ed0c73ac8809dd6b49db527b58a8dfdb7d4b3d47a98826a68c5086abb6d6852bb550ceb2b4e3bc1d4f79a7da452d3db7b6d3c2a32707a9f098749a1fda5207ed30fed23fe83a4c0fed3bc860082024ea590ebb6e6aadca659f7adff5feff2ff3ffe5fe5b61e6354404f09dfe7ffe8391585fa4822fb2d89a59d77fbfd9b27fdf472d772938c3a32e371b3d785fbc37bd3f2d6390f8feaf219f9151800fc05be17eaf9861ba252108a6ead94f93a44dffd37bc860750a6b46f6d8bc0852243356d315431b491931fbc9ba7330664e22650cfe13d1b37199cca29fdfe5f1f5d7e58b4b713d72ebe63aa16b5f1ab1658b60361b56b829f7406c6c3716a8f3e3ea73de49a81e3ccd1249068be8a769f0ffec01fa9e40f0f53cccd3af187c8300fb30fb0fba93d9359a757e9b5f6d752848e3118d7b5ebe3036de852e99d770f3310bedbf2a9⟩
private def x146 : Box := ⟨(75,⟨[37,191,1951,2207,8191],[2],576510541224736077,60,8192⟩),unpack2331 206 0x662948f2bad8a6bb48e52616914e649c0fa469f32761e30114fabfe83a4863da78fa48507521b48a7ed229b4f918082785fbd13eb401fe3c8a769f0f0104f86c87ff8f0b6fe101fd67eb81f06c6adb356fed87e423ee80fcfea2b3148d2119b6c1449c33e2a326d53887e6d829c36914e1ffcd5033cd86e69c341f833f80fde1c8ff8ab7f0e1ffb014f0db7ce19fa6d5381c235b1469f691c049f401a9ca43049ff862e357c30045004330edbfd82f73c1a453c331fd8030fff08d6853535cb60a52619b649c3f5a4e98ff845b49e9830f6ae067e5703385d1ce1fcc46f6464077672750151bb607d4e60786f219e903e7ed3f3ff890cfd38249a69fe21f0f3b1fc329c3e7691c3ce580413f05bece4a988d119c994316ce883c3f22d87e45b0fa08e4118a343e2dece4588962f70f8b62258bdc3e2dc2387a1238ab5d182727dfe2de591664df03fffd0722598a849c38f877914241b53cc0fa469f627f1a5861ba3eec3e6369f87e6fa7303f81dba0015188c6301b9b6e186c353e77ad3e838580a8df36dea4c2dbf1a79f87c9e1edccff0c6022802080209f1caf5a38bfc3fe1fbbbd5f5d6b6282a36dec5769fffed229481db61151b9fa1fda76e061d4e743efafd70503db00867f41add01cf8c3cedb873f4b47ab9d91d9af96a24951cdb833f067b4e393b4151b1a707a9c0fef2290a4ef2181e53b44862a7a6f39ca7e9873d3693b73f85e4336f381f0f9387d079f030f16873d4e378d06c6e6d6ea3908fc18d2108d5ff5a71bc1f8f9ea77bf6d879d4c3f96410aac88b76f0b315edd16651ad905c3c374e1664fdd6617276b327e588ef96410bb239cd6472db1fffc9⟩
private def x147 : Box := ⟨(74,⟨[23,191,1951,8191,10651],[1],576501127924038873,60,10652⟩),unpack2331 159 0x2c5a94cb3ed48d03f300259022d4ac59a8d8086008243b687cd97456551487292090e798f4904d2d0a649aed7a47e8a4df5c9b988d4b4321614d423ee8d3798faa6f56ef2ec1f27f98f452f7d336f9e9bfbfa0f52808607e63119d362c6c8a597c3e621ca505914b4fd49f8507690c52b1b0dbc98198524330a48257ea1ce023d3a02181ed80433a97d59af274ad19187bffc602d4b44673a9e8cc88990935d3ea4f0ffe1efd56ec3f760f8da1f3faec56d60f23bdc3823d2a8600827e87f5d82ffb41fda0f8507c28144b38bf0a0f97c385e4cbe17c3e30fb6fd730f9fc856ecb6bbc8c2c2f232fd4bd6a488b92ce749bf9b7cf51c3f36c33735d04ea0734427eb60a86a487f5cdf64fca64ff8a86069f4de1fe75da47edbe1b6c0413ec2d3ba369e83c227d008273859f50f9a1fc07e86ff8007e30104b4f984319188c2338adf7478a8c0d439e1bdfcc783a3fb43ca7fdad0a6480219e2140be77dd1c2b229f02c39866f9ec137cb5a17c38cd0fe06bfc7f400209fe9f9cdf74b04ee35f0fa0f6cdb0fa00104fa9219d4f036e59b66d259b422d31c61fc11fa138df028⟩
private def x148 : Box := ⟨(77,⟨[37,23,191,1951],[2,1],2200478270049,42,1952⟩),unpack2331 120 0x33b22423ce55af40155637f9ddd283174a0cae6adab3d29e3267229607490cc29239e920980a68207e04795cc2fa78b839241839ccd829e34c9068f048c5c0ce609209f50333f7296df5211808276e6b819c2e8fb066f061f591cede56c53da683e05d1b150de07fbd829418921ad0a5a76dc69fff306dff92e9c94cb31e587a1604e3180cb6f4ff78e63c546f4e6f785b7cc546f40e5806aadad6f3325291a008261b568535385fa9387fb24f03ff8b7856853c3301fcbdf34d7b87d1461b568900410045004103db6a70bf180da924183fd0d4950de53bb34e6c3e615914f2108e76c3f0e7daf61e3c3d031774f14c97fa0af3b5d2ea04f17fa0fa9fe63c331ad46bf53fcc78660041394d4a0c869419e9219a9f211c2e8e120da8b07fbc21bd72d404100412bce51d90476b8458b8e5baba222caf909bfebab327f2e7742882de426e639091d6b396efc4dcc7946fe264904f28bbf13730ce597e5a9⟩
private def x149 : Box := ⟨(78,⟨[37,23,61,191],[2,1],68800191939,37,192⟩),unpack2331 169 0xb740884e801561505530a50e7391484e4300452d34904a4c1d169f186d29809852413cd2853cd1e8ff2f0a48670b6f9992c33f3bf2dad3b5685153084575914f4f60c70d2413c1d1f80c3f017810f0669dab819fa0150cb629e92190eda2e37c5c0cfd3d4ca734de9209da248a70490ccc534c14a6d3053c5daeba61a99bbe9369a9419f22c385d01b24f1fc69b6f0f1a6fd071a736d406ae34f6b6939040104b4d24130a8ebc221166df36b8990a7a3f3a04e98a459ec16453ec23483632ffd682a34570303d48434f5914b4a4e62d3498fda630fd06a761375a19823856853f691cb4edad3db61fe3c867d6380433e58086784a3e167c8760ffa0fc8761a0209e1a0fef229f980a3d9678120d9900104f8730df0fffa603fa0f0cd1ff366e0cfaa8207ef2181f8c04339b0cc1a9f90ff12c3004303db7258948b3eb43802181f3a0f450cee88182a361ccc47ba3187ffbebfe7ff2ff98d947ff3fd45a16d5be2c04130a48201540750255e541240e921818f1859d008ff5fdd49eb428d3dbaa03dd01f8ffa0ef60bf187edb682a37e28f68fa310c5ee743c9209d5d3fe63b48249b734b04f31b567386dcb8a78798f68e6e33a424314f47ef2d68e3214e64091ea3fb475a3b2f1d47⟩
private def x150 : Box := ⟨(74,⟨[37,367,383,8191,70207],[1],2305888386215873439,62,70208⟩),unpack2331 158 0x845b523cf458a479a8dfa48228ee4bab4fe9c5bd9a7291fd3469bf409d399939142796311990b369b65f98c468b8eb61e6e35350fb047f023c1d1fd0703b6f2cb20b7a48243e60041389be6a6f9a0e4dedfe9be629be83b15d61a4e63f986218cb28570cfe63fa0da6d84a8c9559d50eff31f4d40c4b746db4f98e86c3d87dd1f279920db2f826bdad0114fe603ca4d59798163b75dbc034d9b94fd79993d804118bd1b40413fa0513e561fc0ca07fe0209f7370e8baca3e6b0fd1412cee948b2d3e9b85eb3b4267bda84e88752de80e4df6dd379b120dcb00860082765776020987509993a2562ed6741fa0fe83fa0fe8221e82d3f7f49d347b4fa3d26bf29a9a6614c92c5e140d25b4353cd9758b4df2c3abf53625bc5ed944b04fa11073d2453a6490cfecc0728db5cb5ee8d7e9a3fac94e9985370c03f31dc2f0f4d985fbac394a0865331f2a6d62b98ef9ad079911188d3aac8a7a65914f5980f53d3722a352a28cc36379cd59759ada4c200430349cd8a8dcffb86db0f50a79ef69a0acbac7ec595e8ef22a343e98e2e372363068563b898c8bc57862de895655f9151a18df30c5bf80b7f4be39fec7451d11f7b7d84482685c64b04fe61316e45414f490487b36fa9⟩
private def x151 : Box := ⟨(76,⟨[37,367,383,1097],[1],4398732660759,43,1098⟩),unpack2331 214 0x72b109121a48606c5361e92180209e8249a6ed7e53413c54a5827c54b6e3d190c6a532cf60b22986b42986ad0114ebb7ff08c0433f9d0022802081edb6f06a002af2988ca849c32f51aed6f35309bf611ad7a1d5fd7d69aecd687af0243b687cc43e603f3115e62fad1a576b4f94069311c36a494f2647d84acba3b7f40b276b321207d443ff87d043e8390ea7fda7a0d261fa656f7686a7e1fb40546f9965d1fbd8bab4a2317569eba2b5fd73ffcdaf81bd908809b3b75fb661ea7811e0e80f53c29fcff8a8d55e04e4f44c7aac5ee4371a2b0deb3bebb5fe62848dffaff2dbc31dad866da74f97eb6dfd06b2f0a50a7a48a760a4866128b439e9209e996450041386cdbee8c374008273078e8e108d9b60de80a8dc5456fa5867e77cbd421160766258242b104b2b17a4cfb5be74cdb0fd07a67479a6610ed9733608ad4c700452ce43751c863985245386d785b7c96bd7750104f0cc00825d2390b008207e4d874904f4cd804112ccf4d865331ad4eb2565eeb75ceda9142369b686752dadea726bf7b24411da5873b4610ec3ee8e160022802080209a45c7da6db0fc7fb6fe436bd87c8e1edbc36cdc0546894a7748b1f69b6f9da4a59c1b1a151e85a71e52c48ea63302701cc710d033d910c7004303ced547b22a8e79982dbccd0ff5df4f04904e6208cec5dfe630a58232a37876b876be92081cd2430a661d1a9c29e9439e92181f6bf26ba3324a5a2bb4e397b6a4c1b7e5a61fbe5a0461b00fcc79e8d31fdda76d879e329e9983b7fa6a48606d2956d369419c72c385d1d9242d229db8d39bc69e3f8d39bfac5e1bf4904⟩
private def x152 : Box := ⟨(74,⟨[61,367,383,1151,8191,14207],[],295149754681394596339,69,14208⟩),unpack2331 108 0x391988c68361273024acd658b43198a794cca3eb96dc75cbdf08c3f1fc9db94f447c3edb31f1eb9f5f813f845a1fe1ffe7de0787bcfff8fcbf9404321f0fe532e067a66dda62f7eabf4d591cc3b6f81f6ffa6ba03e8461e639d935b732e2a457ed0297b1cfa6a1f067b60feb82dc3e8b43e56a1f583199a7d96064feb93010c0fc3f5e277e0f2181f9ffb48a7c283f016fc867e1f8f219f80b7e69a7ec0c43e052dbdb029501e9e6a4443c3378a8d829ed0282b0f987e0114f9e6fdb7f3cde1a0fa6bdfb6ff6dff88086008273da99fa1e582bfa6ff9c3343e2d1ff02387ff0f352b01b769613871e43ff577fc5abfc7c1b6d3f9ffe8ff871e4323ce07e1e7fc2821fc4fa1daa3f4f219cd2a1b9596cdf404910fed9ad2b1f873827dc2dbafe35ec7878ffd1ff83c8607cfa150c7a⟩
private def x153 : Box := ⟨(73,⟨[37,61,367,1151,16381,98047],[1],1180598005477832489193,71,98048⟩),unpack2331 118 0xd616624ce051b3234efd35070db74de505bf202e30afe99b7fb6fee8f85066f4509e6f0e3d1a78683b4db8d439e0e80e9219c124330ed7c341fe001ce1ffc1647004500410041004300413e141f6f1bc53e0d229e1a0f85e433e053fb6fc316ff1fdd1f0a0878afb4ac8e7b459140104010c010ce16c02180209ed341ed38d22802180209f69c0ff81790cfe0120c7ae4ac761315b91a416ede66e7f83270fbc8a7c387ff089040f3d6fcd63c3b6f98735d13384b99a7d0b48a07e635f23f836f6c3cffe8683fa0e3c4dfd6ede260c4e484b5f14c12cf0f41c794c1fd35000827e985be1281b0dc66d1ba15d8d3c0a47f4d4151eaffd30b52dd655d7abfc2db8761efb7b5ebe198f6b6f386800412b2e133f879539fe8a44867e6a8f07e83d3e6a3d4394fc4371ab7976fccd59ff41f59fe83fa0f64c45dff41c398ea1df0d070e2d⟩
private def x154 : Box := ⟨(71,⟨[367,383,16381,131071,170347,499711],[1],19807042733944413766359928077,95,499712⟩),unpack2331 108 0x57618c669b17988d3d584b0041195b957ebe612cfe07ff0a0ef4bd6fe83fc28127845a233d77fc06c7e07ff0a0c7a74c7f003fc05bf0a0ff26aee35be0dbfc10fdb7f80b7f6dfe02dff1475f3efe2d564743bf6dc3ed37b5d687cd0e79aa3ab87ff0ffff41fd07cb280822f943f1feafedbfc05bfb6ff016f62b9f68b42802281ed83e6c3dd01ee80fcc7b4bf008a07aa7e1f983f187db61fa0fac3f08c8a651c5f7efda453e1ffe0180860754cdc22cb5ff2b1d79e6f0ffc4e564ffe61f310fa0f97c008276d39a3eaba1166795e0f6dedc1e6672d145c33aa7eda7fd52587b4601ee80f7473d4ae867dd00209aefb7b4c7ced337722f1672d3fea92daa93b7f06e32f331da79a0⟩
private def x155 : Box := ⟨(70,⟨[367,383,16381,131071,170347,524287,7995391],[1],166153511939047323854382132197823219,118,7995392⟩),unpack2331 198 0x23d18dc6311bd0e699e5b3239267dc3afe83e0dbff003ff26fffff869ee8afcfe07a4ffe257581dd4e13432aefdb7f9f87ff0fff00f5c17fc808270b11cd330dbcbe127836e1b6ffa0f0de433fa00104fbc89ccb23c4e504d9f83c867867fe990e3a660209f80b40413f00d37e2dff8904fe1b263de176020802080208020802080209c3cbdfcc07ce3f0c60209d49fcc05bfdf7edb0fe4d88ab3f7fd8fc1b7fe021fdffba5a0b8db7c8eb9e7fce99e45387318082721b73e1e71f0db7ec1ffe53d33200229f27fe137e6eac2d6ab28d958ed4da9e69b1f8ba4ffeb8123abef5f7af857b813ba6f8b4041165cc8dc9119c2dc8d3d5c03f3f600ff0790cfc38374cfcd7cfc22413a3dd78683f6dfc22dfcd47ffff0ff87f87f840433f2fe5010c87c5bfdf7e50ffca01fa63e1fc4822c923472e4752c4f1b07a3444ea19fc5bf540400433fe137e6b394c4613b7930a276d79e272acad37ff13956b15f0a8c9dacce9be2da6f8b5d19e5b1d58e8db6783f43ffc69fb7c5bfcbfb6fe61cb432ba62376fcf00fcae6f42cae95793d0b8c09c99edc3a0f2ca33b3942dc86fc3c5b85cc8857f16ebe7db4c7fb6f0edbc3c7a4f7804330f16d2d93a7a33a0e7dd301ff77fa790cf5dec7b4d98fd97f00edbc000f3c9f0df937c560218020802180209f9404300410a43c0a6f9ffcffc1e433cf83832ba3eff016e369fecda7882ccb4f21e48895ddfc22d⟩
private def x156 : Box := ⟨(72,⟨[61,367,383,16381,131071,170347],[1],2417856734733894670615527,82,170348⟩),unpack2331 140 0x31d312200551325d393a1e00d4b28b04b9267ab0b392656e628761a429d4755eed334095d9fbb4ffa6479c8d3628efa004119f941ffbefc1e433fe2691f3c1c296678efe7ff790cfe1120951db01ff87fc3d476c11fe1fe101045ff61fbc86073f32df7157d0f8b70d214e1a4e584a647aafbb4d08fd5dff16f76986caca3c1ba731727a3ed363fed36cb6a3a203fb4ff1da6847563efc05bed3411da61c349fe1a4c38693fa78dcb2c086fed3a08da716f69d0769c5bc546d83fc2ecbed3418af323bead9fda438ed316fb4d07b4f05bda716d8a3b3f69a0f698b7b4e83b4e83b4e2ded3a0e61198b444ec595e8663869282bd1676fd7433e1a40fc2e958692830d245b5e6648d86922d8693410d262dfd8283e8abf0cac86fd1457ccaf7ed341e9d00208bfad6aea992008a7fc3ca4dd984a63802180209f975af55044c131361f31dda2b614956f0aef6d2d98b1c4ed31e27e16df4818f9b4e387fffb41e432034993fd3feed27ebfb0fde4321f3d37f603fbc8a2ff09fe01c3db61fa0fe11209b4f31ac9d7c5ed398⟩
private def x157 : Box := ⟨(73,⟨[37,61,367,383,1151,16381,131071],[1],604467732112173224873367,80,131072⟩),unpack2331 149 0x551abb90dc6726cb4fa0ea6d191ed31cfcbf1814e0c3e5fa642366578a6d85fa9b9b694db0b40055f816dfa9029faed36914fdb69be7fde1ff0edb54c33726d269a7f69b74311958c8ed3cc7a81cdcb47257a3b527a26e6b0ea7287f171219f0e2473dbc247f0ff08904fe11219e66e0061ffa8e5b23286696e62bdd33b537c7fd04a61a0fe8218b27188dabaec2d67ed3ff5df7f16f69d05477efda683d4861fe41a453c2dbed3bc8a622a37201c23de433af9f5f80b7f0168753cb0fe9211f69fff81bc8600e8c2a378a9c8d512427e51a7790ce9bb4f171ba6dab7edc849e2a37033fa4a6d2d0fbc862a419f10ad69eda37cda47cfed391efc31229b79b0c18e040ff3346867f3ff0790cff89040ff3cf8483787a73dbfccd073e9d87f06ff790cf9e112081211b9a9c98c14e6ea014fd7b4b48a7b4d070e83a4a681f57c9bf3c3fc3ff0790cfc1e453f41fe037a40c1fd20632dc9e55aad8ce3089e3728c3127d4814e6853d243cfda7c1bd269b9a0cf69ee6833ff32189b9e3cd0653739b1291a7813d8d3367d91188c37b510ebd87259d44aecf74d7f576bfb48b6b61d19511ed316fb1d35fd85a847151bc0c6ba248d5d664843cf06c6ec10f0b577b7f06c6301b60c70244e8ac7b5f1ec2dd6c6bbbb3d50f84e3760ba531e618b6c12bdde4ad5e293c63d1b4b41b8d2bf0c5b3719d2b0b08f862dfc85056f297f8116fe078904⟩
private def x158 : Box := ⟨(74,⟨[37,61,367,383,1151,16381],[1],4611757994614927977,63,16382⟩),unpack2331 132 0x988d9295466464d66beb400218caca09743119659368055aea91a757aeaa573a2cc570c85f3b8798f4cdb814747d3348a537b48a7c3fcd4ddbd3fbd8a49064c53824ac8a702937ed21fbd37360a7ae5e5fcaf2fb69baf2f3cc75dd7bc20efd313e3ca16e1f85abfdf5c71635d57dd77d8272b2127eca1802180209e1ff87ff0ffed475963d6124010487d0703e821f41fd07f41fd07f41ebc72ccc8b8891cc5c7fa0ae3af5e5d717f0294025546e4e8ca390f9a8b2dc329985ba62be198b34b5f824d000d5f3600219fcc7988c6056e25291a7289419d324866dc241bd132e867acc64f565334e9ae8f94d6dca076dfa4a066a8d520b229f135d01fb41ecd2c7ee15914e92b819da5d1ed3fe1e63e26c7f7616d8f45a3ce88dc67efe534fe1e9e0239f69c7914fd369c5bfd3b4e387f1687d3c21d5cb93a9824f904ab3230ca6631d5d70da51442dd917843352560f2089e326119963d24131e47e52db1d1a0adfda6bf4b0e522dee227687cc7b8dbede36e2b75f47fe36f06dedf3ffa619bf⟩
private def x159 : Box := ⟨(76,⟨[37,61,367,383,1151],[1],281530919639517,49,1152⟩),unpack2331 200 0x7ab2291a210dc543735b0b39b81c7f29b43f90ea5ef0bf787fe70cc61664fedcd33001e79bed22de0b67e1e2dfac8e7c0ba384a3f7d3507d336fe141f906914a485d0149ba21495d04e108df4d82d3ec512833d243033762937f4d85c6ae067e587e05b7d4f8102930cfda7c87fc4fde0c06c6f36c17ba9f26fe13da7e9e4dfc9be435a1cf05924eaa7cc164734d4904c0a5d1f29afd583db5a3c5823f8120dcd4adfdec05023e532e0674d080104fa60c3e6d06a1cb4ee8010cf06dd48731ed3de45369f887f8348a079ef008261ecfdf560c010c0104f8348a7c230104fc03ed38c3ffed69fa710840a8df16c353e584f4983f7c69ffb4ffe92183f69f8fe93b007f4e1ffd6c53fd7f96dfcfffa7f8a9fe1a5867a5867e77f1b09e131a20054035091d3ad76a1cfdb2d8a34fffe0b229e0e8fe803f937edb2749ab50e69369f824f8f69e3fb60a4f3c36a4c54603a4da07d4f981e1bc866930f9ed3f1219fb4c48614fb4db1da71080f08e7ae067dd1878c04321d4cde1775c2749bd2c276ff3fadf33b43edfd689ccb1c2749b8d57ebfac9e12fdb4fffa2568ff55c3ff62decfd498b1554130b7784e86234f62f0cfaf3162311b3d9fa40afea08eb8da78601ec360151b56fdcdb3b5d76753bc2cac74c25504b3b57c42d968aedade453f82c8a70861e96853fd62a379db7ad3ba3f9869da9a09fb6da76db61861c36ab1c22a1270d96853ced5a14c37400820d8d0f1523ea79a643f8d3c21490d8fc18149eb7cc921593b90d4e1fe8523717033c180a8df60fea4ebc08b6a3aff17c21b78663d24136e198⟩
private def x160 : Box := ⟨(73,⟨[37,61,3061,11743,524287],[2,1],295148055480453144423,69,524288⟩),unpack2331 122 0x1db12a2a43a6983e43192a9a783a2d3cedffa3ff1b7d4fd4fc989a7404119cb54248aeeb537d389619c13012b346151c0413c84ed0104f30c70c546da3010cfe604e4cb061e630a48270e63a8d6c2656b0ca431ca99060086008273ed7d066089b3a0ce6209b668150cbc08c8d75670b5bea3407dafd5b79edbda3fa3d7e0af8741f06dfc234df4edfefc8470e63c39411da18a7214b04f7e951e431c642a192725844314594313c0209cbcef4904e4cc88e29f50890043004100433f98f94b04e7b25826b53e4b08c1ad741213377593d084440c8752413d4684cec75db9836a8e97da47e8d3be1984cf209675188e54c45390a682008600826dc0ed7c8d013c0d924321a48669bb5aedeb5411c01140f9baea790e6f547f2a7b980cde1e62bc378799887cc3156f4d7b4fa16eb3956db5b3ab045440cc753d1ea2023a2d9b6ba9⟩
private def x161 : Box := ⟨(75,⟨[37,61,367,3061],[2,1],17593726661001,45,3062⟩),unpack2331 117 0x2d112126792c8688b6af4ba6619d096440ce069219c0d2c321a58600822cc4534721909c8606721909e8243a920802080156a8249e9209f18867c6419f198273104d76bae77a482759dd54e99350fc5e0469f6be198ed0dc34904ea32045ac484590d24329037478663cc168530db0118dcd82b814dd00209d85c6fbfc5335bf20b229c2e8e902fdcf0febe83915182b470ea7023e5a36f98348a70db61ea733fda6f219f7016ed1b1b98215ba9deac848a3e61a0ec88c465a3b798a5f90e83d2413c330b2328a38b1bd42650892cead6e6d4c26d7a68f2debd241389bdad79c02080209cc55baf951013d24135a9fc4b045d89ac3e621f310fa0010413aaa639f740753e4df6dc271561f410fa0f4784f012a62295310caca11fc99e9f520927995d7e67a7e655fcca3d9c6609675171d3214f68fe9902626409d23e26409d88b⟩
private def x162 : Box := ⟨(75,⟨[37,367,1531,4391],[1],70381868800989,47,4392⟩),unpack2331 107 0xe5a09e781ac8e79830c3c7fd0737012c33e6b429490e6385d19ba9029fdb4f31f490a0fa703983b5285360d28521dd1b24d363b4fcffcd30330ed7e530330a48670cdb048f2996547948b34de639d28dc6c8cc590cde61d6f561fe4330cac3a320e43db7fb6fe0dbfcdb00787a0e1cc7f41fd0736a6fff4d98eaad7a6b60104e9ba00104cd1f168900413503da8738d3fa4276d3e36fe11879ffb4f98a4e9fb69e3da7a0b4f6df2d39bf30591cc35914010c0fb5fdb61cedbcc18079ef7f31ced84dadd1cecb984e651aebebd0dff3b49aa2e867dd1cb4d53febbd65037b174df0cc565197ae62cda13785b91f0a5067ca5067d394e04e4ca20e7b712c53b4128330dd1490e3b4f6dff41f01343353945b14b4edbd33a03edbf85034ed4b04a88dfd4e14904f4904⟩
private def x163 : Box := ⟨(72,⟨[367,1531,4513,16381,131071],[2,1],37779003572839234489989,76,131072⟩),unpack2331 119 0xee948d358ebf4a269e8576bed6fe0300dbcb6fef7f8683916b3afa84f0082786621a602435456ff31ccd3b5e9e14904fa8bf0bafe42ddaba0209d775808200827ef0f918b72745f0d52534cadcc47987803fe0e1fff0c5915fcc2480209f9a02090fa087d070e6e1fff9328afe56c58b23e079b0ffe1ffc2f555fc808261e830f4187a0f0c5bfb6ca61da68c9cac2ff16aaccf55c2320d572d62996756148b21d6453e61002180209f35b14c36c02180209b7215914875a140104010c0104875a14fe63ee80104af8d578461afaa25b0c59a80827c9e16d8798fe62beebc3cc7f3002098798d7b6c2f9830f31e8a77eadb0f989485b4a6c16d298663587594b46de1cc52d1c5d634ff98ac7afdd09bc20041369e63977797a6ce5026d8eac8b⟩
private def x164 : Box := ⟨(73,⟨[367,4513,8191,18371],[2],576470056397850603,60,18372⟩),unpack2331 105 0x9d0c4234567219e2e34e1f30b15af0490486920802080219c36a021969a4827482390f6b0f6bc2470104875914fe8390e6fc54a1cf029209e920986b4281eb429f0398c395d04f03b2e82091cc4a659d7289a690351ed289672f6124eea18913fd7f87fde988f3fd63fd621f187e3fca02090edb83b2f579bfa61f37e70a0f38507c2803f40bf90104efd04293ffcb4ffae3c7f41a40ae826902db1d4ef69cc6d3cc63b4c259da6d22802189bfffcb4a8e9031d25a7fc72ebfcacaffe83da7fd63c0082769d0769d0591d45f69a0ed3a0e1cc70e62c85c5fc5c61d4e73f9ea067c2939fed30d2dd866461e741e765ffcecbfc565ccc7cca82d6e628b1fcc75cc59d086290db6d85d9dd8629bfcc7db6⟩
private def x165 : Box := ⟨(74,⟨[367,1531,4513,8191],[2,1],144125358937201449,58,8192⟩),unpack2331 200 0x8f508f2c8e423400abaa108d3962e80827a904700413d2410041395d214cb3cb35599d42c0209fcc00826bb0927863f3ffb3c845fc3a0e1d07862dc3d07f41cc59ad2cc835da72db873169f31fcc7f31ca24d79616ebfcc00827ac45f965c2edd0104af38041315ce80825753fbd7ee80e53325bee30e521d3393cbd0c6087cc43e61638435af5dc3d057a185c3d057c5fda901abd48449d6510b17422442459360536c021802080218194cdae370d2413b5d6d4730b5022dc8c839b4ed229824ffda7a0824171b81f1a2a67f489b000433e15b85c22d93b2e398bf5b942f5f63234df194a6ed5129a6ff5f8bca6ffd37d074dd074dd07e51dffd07f400209d09664bb4f414956d49afff534300453d2410329cc7ed6b5ad68818bfac3e621f41deec3e62a22d6b4586bc765bcea7378677afa17af546be1a4d065756c7da683da683fa08f315587c5ab7a167e6614be7516fcb88cc4de3d4d448f161f16d651bfa9d44ebf426c4d76fa09209e5bd7d17a67c94c92396a9a92d36d69ed228194ef219ec821fe1c03fe7d7e02d010c0104171bc403f881fe708c3cea0293fea3f074127fe093c61a4e3d23454c7d226b6f9b4c4653d47c37e0104e7ef008661e2d58f8b1ed17c9997b4e800413f2d61d7413f7a7f4bf8210363685c6b686753edefda45369e803482e3686ab3be18eaf0ec3ff13b5ad6ed54122b9d8114bc7a5ad1d47⟩
private def x166 : Box := ⟨(70,⟨[37,61,1531,11743,24571,524287,1048447],[2],1267651416262640421271590137007,101,1048448⟩),unpack2331 101 0x151d8e259f98384fc3b13fe83ed3ff84d5ba74399e46b3a2ba1a66f69c03ce05433e0e07e6fac087e6c06c6e3e0a07a4a0c3c9fc283f6dc3e63f9a38343f790cf336137d236867da4602181f8767cbb32b559453e9d008200822ff15d44930f31872da1cf31ae9ebc4dd3d593a8273ffff415920d48000867fc26fcd5920d48000867fc26fcc9bbffdbb843491b88b9ccb39fe89b35f81ffde433f9ff0db9ff69cffe0660370e120c7afa5404300413e9bffc2efe116fd345b9bca86e00dff003d7ddbaca0209f4d41ad6eeff8b7e9a2dda1f81988d85e581eb08be8eac22fbb7f2e0fc3c7bf844867ed0e0f7c21ff68726c100433dbf10fcc03e1d0076fe44827e02de3a7487b7e44827e02dff8904fe2de4af33bfc31209f86241351b3b9e8ca26e330a⟩
private def x167 : Box := ⟨(72,⟨[37,61,1531,8191,11743,24571],[2],18889532136888758209233,75,24572⟩),unpack2331 121 0x1db11e8cca89fe9c00fd5d7c1b7cc906828c75dfee141f7016fdc77d091e48fc3627b7f421180fcc1e9ec53fe8d381f85a4521db07e7fd470b008257ccc52b6cb090bc5eb8b7d36823aeb92243fa700fef219fcea01fa616e374e520f750e658b96b3ade16dfedb010487538da1d4f3f87cc43e83687fe920ddb48087cda43fb53fdaca3a207b700ff00ffda13010cfc05bf68dbf3da07ad9ddbff267cc06c3691c906e03de1d80ff1010c0104f0c5a0209cfec037aefc9e177c89f601bfc224121f6e0b7c4e5dffc08904ff8112080157333d192ce839541b0e120d96e7c05ae9ee16abc57c0fef4e2381e78b43cfc4827f16ff16ffc4827c22de6dd356d26dd37fdb4dd0fe9a2de9badbf5c8fc2db0e7cde9ad229e9ba6f4dd1fa6efeb3e55f8aee443f91f3c281a7ad0a43e36010413b4c57f6d873db7fb6ff6914da7a0d27016d8b0b152d1b3187d07a6ffce9b4093a6cc7e575b0653fc3299884a4682b7967f4da0⟩
private def x168 : Box := ⟨(68,⟨[37,1531,6143,11743,31231,131071,1048447,1048573],[2],42535327308840429958777087546678890909,126,1048574⟩),unpack2331 107 0x2f8b204935fa208d03fb722c721241be99b3df6e409f0d4f0ffc05bf6e071219fc0d403ce1421fccf079e7fcdb72f7f01b7f09e02084837c383df4fe04d7cf324efe3f0b6ff8b70f790ce1b4a79bc03ffc09a240114f36de407bedc0e2453f490990cf0f9904fe06a01e70a1f6e439a0cfe0752479ec1b870fb0d876fc8d0c0fcfcfe6dbc03f0790cff8112085437e1c9a14fa7c393439f0a86dbe8a3433e13fc37914fe2dff8904f9e1cfc33ffc81f0bc867e11bed9b241831f9be037f8726833f80dfca21f0ba57b4f05bd6d735fe9f8adf08a08b3f2da8234fcd7d7f88086008270f50fdb9e2bc3d061db7f0387d74dc61b27eaf457d17d8746e1431d63f09bc30c4dd3a1308d0849fc5bee164750cd72fffd9a8c9693313a10104ebb0f5d12be1e4482120d8d8d8150dc4c7acd64d7af61af77f26b7d12bb226b28224cc50906e1b470266284831e0dc369e04d95b4d7c59a6bebd7f15b626bd63cffe18904592a8dc1b8cc11⟩
private def x169 : Box := ⟨(71,⟨[37,1531,6143,8191,11743,31231,131071],[2],316914093298409241553008249249,99,131072⟩),unpack2331 119 0xcd743a3a9a7c79c492bf4391e07f9b25a1e9e6d9f833db981ff81151b6c787f33c1f9ff6e4a4a86f8739fd3c383df381ff97f6e5a3db8211aee2cec297cb27e50ca3da7ffca347b4f3fda7cd85bda7941afa03427d00f5bb117a3314f4e1b4706789b6f3018799e1f8b6bb82f5f1f28df62f99f1da675b099638716f85bd8b5b86e1597f8705bff0224116ee2cefc3c16ff16d27a68f7c3c8904da7f39ff08904f7ac11a7649d379e1fc890c4d301bedc8d14f9b0f41ef0f03fce659efef4de743b24f4c96c0546f91bf862413e34fe7c3e241349d347be34fb0f7d4f3048fc3cf6f2a19669af0de433fd839ffb073fef218053d443e870fc890cff601bb4fe73fe11219f3cd0e7fe6c1e3b5964831c00abe5d92b5a9d3c4af27616d410e7d76049137e807fce7f81ffc31feb966bb3d0dfc3f5c1b163e95ede9309904e17a1ff09904e656dd14aea3add2bca7c264135dc329f84c8275e188eb63df2d959af5f0c3222e167b1dd659223cbd8d7af86235d8f71dd5ef8148b7e1790ce4546c1510ea68a43⟩
private def x170 : Box := ⟨(71,⟨[37,61,8191,11743,48991,110573],[],302235911935599361732291,79,110574⟩),unpack2331 96 0x136ce5f854654f96be8e69bde4936b4fa1e91370e9130b8d8a19a913118d8f4918d8d54ae48171b94ec1cf937e96fe112095f7ebf890cf454950d241a16ff39bb423493fbe0e7f16808a7e02dfe112080219ff1209fdf053f8b40433f844827e43e91849fc224b381f9b8f0fe2413cf80f7e1c890cfb730723813f8726433ed301b30727813fe24330fe6413cfc131ffd01f8b404100450041004100430041337fc8c1cedf01bfc22453f844827b7fa04d8200867fe6413ff26bf8448a7fc4827f82600433ff3209f90c7bc3fa011cfe2dfef219e1e5c3fe2413e7800219ff1209c3e691fa42483668e04a4d64f49a81b78d3c685278f30d271e7ecd3ef3f954af3e053c48602a729f3c14d37cf4dfe7fc22413a85353c3a853f9f3d44df9c293f9fb429f3f14dc4867f0891cfcf3048fe2ddbe6c39c3cdd900fc3d937ca8⟩
private def x171 : Box := ⟨(72,⟨[37,61,6143,8191,11743,48991],[2],151119322648236747778329,78,48992⟩),unpack2331 231 0xd8272cca89fb6bf24d4e127f872407fc1eff27f9e98ffe83f99fe1287ffc4d12096893c9fa6de450a74dd90e7a89b990da14ed3d534de5e433e17914fc05bfde43153f9029bdb60209d4f9bde16de9309fb4f790ced0a7669e4f42a9626f6dd66b22c13dc55d7b6483afa383fe258a7e1229bf1b0fdae1b07f4f2adfa74fdd3eb22b07e3a96c20626ff2343f1687e2db22b720fafbf5be0fc5b5a846715b14f848f137edcf0ff3e537c6ebc33ebf7d7dd80826b6415af7de4af08b3a8257b6155bdc156929dbfb4f6dfa6d0562c5622c68f59557eb8ff3f4d16acb164e1f6cb429e0c3a6e6603f8fd0fcbc1f7ef4dca0fdb7f4d36c18e8dc51ea5bf06914e521373aa416fd3bee9586a9515fc7959ba8fd8c3e83171bdb7f7c660fd24f0e24716685153cd1bcaa0e8d920cb3429b4fe6d3639241a9c371506ed9d24f6f3e811639fe0647e18904dbf80b7f0e73439fe07980827e1c7fe1cc04139cdd831ee1da7c906f6e2669e19b6f4e6853f81b4d869b0cdbe6e066a1f16f9c39187e2413c36e670fc39914fcc3cfc39b6a63edf03aa04f6f90e7f68120dce020b8df301bbd26c729bf9c7a6fcc939f3f2602090fbc8661f8904a6fa41ed37a1a6f3f9936dfa65bfc268303ff26833ff39c3f6e73ff811219f0e24120505c6e3990c0231b8a82e37e99b04049f1e7b454fbcf9454af3171b4c53b62431654d314e69129d37691b537f24140fe24329be7ffec0433fe2413f91faf85e453e1790c0ff12081fe46f86f2181fc88df107ed4eb8c43f54e647918daa73269a4f07914e2cd2a9e6c70a4f3fb4e7fd35e430a714d40353f8c90149f03dea9cc87a9030a8c6c326f368e145f9f9fe43e9ce9be736d6ffc05bcf529a8118dd539955bd9a7ee7f06c6aa548171b094edce0a7a6c60a00867cd0f12dff022413c3c48600827ede7a04e067c38904afc301fcfa73ff818e1f6deff2f7c1b61fe060151b8df3048f46db3d020782a3765bf587cbc8a61a9e4ff4908f7959a2a668df6853e7fb4d8904e602a376e3c3e6f219c80a8dd96e3988ce9c339d073c1b18d46e60c7824458c46c73a866cf977db356b87f91209fd0bbee4d45ae1fc4827c6608de4f9916b3579ffb59331f3843⟩
private def x172 : Box := ⟨(73,⟨[37,61,1531,6143,8191,11743],[2],4722575227581606026589,73,11744⟩),unpack2331 121 0x5db32312a0055a8f31227f134c534a96c14e74dff64dca7ea1fc16fe02d01abf2b11a785a4703f16f863f0e50738668669d1907397f7ff41e5b2785d890787f03afd11df0e0b7fc016ff802dff811209e62d61b0f16fc283d72787f9e91a181cfdbcf0fe0d51fb1d0fc87e75b34f9d43ec6bdb3a352bfa0f5a00f76914878a97ee0531fe26ffe0524fcf326d90fa6e1ffcc01ec1ecc3a350fcc4bff8a999f833c3790cdbc0a120d6ff8791208b7cc54533e8d5c3f150387c5bcb6991a1f916fed85c6a0ce3844fb0f8b40aafa18ff7a050d2d522ceb7efeda4fa9d709f4df1e433fbe1d41d1bf2de1b5278f7d44df39ffc4827cb454f9fa44ddbfda7c78a8c3a37c54cf7c2f2199ba83a36052dfb429ede7e9be4486436ca86f23c13fb187ed32a7c0114dc5fa36326e1b833d429b78a7ed229e5a7fedcda61f4db6fb4ef219b7369e5b94d8e8d3188da59d1fae993863f79e3186d1b1b9a65f0587ec1edaffe9677ab6d6dbe86d3ff120c1b71fe86d1fe86c1fc1b6ea9e0cd0f5930233eb2408375e43d7c875ce8cc97⟩
private def x173 : Box := ⟨(68,⟨[37,61,367,16381,195967,524287,6290047],[2],20282411536149265319298479763141,105,6290048⟩),unpack2331 173 0x798a2e8e6c9aba42ce669fb07a3d8e7c1a45329828f9c16fc2d2481f8b229f137ff4c9209e1c7ef836c0413fc03f87ffc23ea982dfc381f871b7db8710fd83d1ec73d203f7e04c3edb010401040104f8348a7c147e08785a473c38fdf06d80827f80780827c23fc16fe1c0fe1df5b783f43b6db9d7413ed3d10ffe3f7c1a4521f31f807f9a02180209f69e807c057f5914877470e821f41cdc2d1cf69366e1c9e5436d873fa86375d635864e1f691c879b87cdcdc1b853e0d239fd000827f1687ba387feb598e279f2c4e9d190b3ba76bb160104f3e30104f694c9004730b2c041004130d6453e1f80827cdb6b82f52fdb26e1ba387ff6f9fd6ce37b23a9a47a56bb940412b93ff0ff836c0411d3c94ca38021984ceff0bdf807cf06df9e087f95f836ff00f9fb4dfe6c1ff7f4cc8e669de12f87b48a61db60209878b6bf71afc57bc22bf3028f86c7ff1fedbfc05bebbb59a560c0104fd8147a82f86d37ec1983f75dffd02fe4dfa616f7d30b79f3028e7e6241822c73fc4c87fc4d8ffe0d8c9b1f370e28f06da8e11fbf0ffd3bfcc188d51e11d093935cc8efec99a7ed2bf97e140bf3f3e985bdf4c2dfc03fa57fa0fe83f8b751dc957f807d70856fc05bf28d8⟩
private def x174 : Box := ⟨(69,⟨[37,61,367,16381,49141,195967,524287],[2],158456365317764882687783826423,98,524288⟩),unpack2331 116 0x11aeb1cd9002aa6794c917b96fecd010cf5c808207e623d4efaa5f3c146a3b7ed982078687010401040104121799733ce4707efca1e2a2bd5ffffe30114f5cfd5fa8f9d1ccf26237a8dc6f4331d5bb43db7863c16f9ffff7f62ac5ffffe2dff89b9fadd81c3f564f47a82fc9ff1307f5de1f997efcfa616ebb641cfa6fc045004103db7d3507e01ebea3fd07f16ba322b8dc67424fbec9adf980d371a199c2272f203fcab2fea3affafdfae1b6af4f0bb6604fb6f93d615afb285f05a6fb7e0209c2cabe55f2f17cd1f6983fb5dfc2d3f5b7f535059da2f5e765bc396ff19fd02dffb4c4fedccdfde4503edb87c5bff16eb72c6af67231199833c43ffc05b5a1768fc283f016c3cdcffaec399a787280906fb660f4c7f0d078663d75e6234576d78683f6cc18904f0d07f31ed45f0caeda⟩
private def x175 : Box := ⟨(71,⟨[37,61,367,1531,16381,49141],[2],2361200394308544058797,72,49142⟩),unpack2331 99 0x39e46c8a2ca68b750962548eb1590b2623248d50ca4802180209f06dfe01fdd10fa0f26b267d9560041004303f37fec1b668e1c03b770030ed229c2c03d87f31cc2a9fe3a8c46b00156bd3d78a604835b0529bda6e9bed35626ab8e35d937e47e0b8d8478652301048c38dabd93687e617d387cc6a57b1da7b6c3f2dbca42dbe6290dbfa1fbff29bfe929b6d8a64a0209af994aa424f4d2987a694b23de57b1f87cbc8679c24ffe790cff84ffb87e6c3f0ffc00010c0104f8c064d8421a38308c6fd35c8c14e26f920c9687334906f44e29e6ec07d366f9fc399b241bd23430a79bd839d37f03873d26031b0c5435bc5c6c3e84836ce01f9a0ac32bf5e8c774d293ff534ffe2d1b180c46286032a72db06530f8aef6232e8ba569bd069bd062b08b20f1522e3410d7aae1e835ede053c5b0f8b50c6e6d198b2bee9bc5bf0a0ac4b⟩
private def x176 : Box := ⟨(70,⟨[37,61,367,1531,16381,24571,73727,131071],[],1267658739856251787682671894891,101,131072⟩),unpack2331 119 0x3e55214b5a7f79e93241bd022c73fc4c7e2a37027da741da7c16ffc4dcf211a90355023453a4c0fe9b9a6ed3f224124837db9346867c33712df241b604b7fc0891cfc906f404c7e02d0104ff306d3439fc22413f0e3fe01fc38f219f029fc3923fec13619fd480dfc33727013a9094f9875394e6833b5269b9a0cd94db7c990cebe6e4d8e7f08904ffb04c8607cc6c6421b34d8e07f8924fe11219fcec15687f935fc698dfe5a69887f9cffc69cc8243f53c9b04fd2025bf4811829ff022453f94873f3063813fec134299bf3b270e7e68150d3c09fa40b7ffd934d0a7f94379fcd09b04fe9027013c22a31e0db4e067fa8603727033f4848304d067f48483055827fd8264303ce2a3210c5434d9207f892cf69e24121fe470243fc9af49ac7fa4d4d8243fce7fd4f484e02438d8df26c13f68522893f11325bc3d91cdb7d3901c3e1eda6c33f4c3da6833f36c06f3f0c7fda707bf6073e7e0e1fd609a0ce7f09c04fda14e7fd64d3419cfe13609fda144c61f50f061d1a7453f686032a4d0e7ed0a86da6853f740e4d8a7f60120d56280209fc336190ff321987cc6edff026833cfcc11c09fcc460e55866dff815429e7f304f0279f9a13c09fb42a19526833f988c052ac33d3e9037326af04fed0c0654aa04ea23690c06cd3a19fb4241b69a0cf451b684836d5809c3d43c187469b0cfd2180d9a6c33f684836d3419fda120db5502705468552b66833c15188c6030195356⟩
private def x177 : Box := ⟨(72,⟨[37,61,367,1531,16381,24571],[2],1180624221903405223107,71,24572⟩),unpack2331 180 0x4f27318951762a459d71af028ba09e1ca0e1cc6198a546bd750e523f9a6ffd7bfe537f8e88b3c329fe2bd9f0f310bddb5e8b2167cc3f5c3a01fe8f43e2ded171b51a863644623759c53af63a1f3f0f16fd5d3fc5b5fcf804121f0d9113a74ae1d07159641e4383fe0b8c1e9fdaf78f52dcfec56787d0cdc6c886358a543e2de2b295f30a0d658055da18af0dd01d4ca47d25347e19b0f7914b449db99a782a30d8c154c6fb8d6a6f9d02dec275cac59d1fbb4f3fed3ffd484a4fda93cc9b8f657a01f8d733151a1a92418a65991dd776476830f282d5995e82acf95f5eebf9b7fbcb62b1f3353fcfffd21e5f0530ed229c2523e6a9a60c3ca41ff4dcf219d509064dcb60357d21e46423734746827753c2a1a0fc29b4f16ed69fdcffb422453fa68a24fe2dfe11209fc22433fc07a24fc03f6c387af8709fb7a6e7b7e123819bec1f8683f0e73f0c5bfc22433f907a2cfc05bf807e1d9a7c3b13c3c5c689040104f876e602081ea7c8db2e9ca82993d1203845abc1da4863ebfbc8657eac04300413fbc867e02de64e37e8a34305c6fec03cbfbda6f944b69bd0d37e400827f4dcff80db22b2518f2e0f4b44c03f619a8e94e2007ad9808607f2b60219fde433307cd6ea80cf887b1590d9a53180d94e308904c3c5b0f8b7ab62ccfee0f2180208b2f0c7dfc5bed316d915e075b1da66233970cf9da7643da62de7698b71dd33e6d38b7b4f85bfc5b151bcaa2c0786f219cc54685531eb7ac9f8a9bf687f5b114334918f466604e7514f9b08dba648b39d413cdc236b44505fe2d⟩
private def x178 : Box := ⟨(73,⟨[37,61,367,1531,6143,16381],[2],295168067850417902631,69,16382⟩),unpack2331 117 0x54188cb64635400abf36b58e7d82fd171be9c1fa4e1bc8a7f790c171964ddb95be45c6980de8bcca4694920cb3479654fc0a5a5386d8b1cfc23df0231b33878120dcd23fb7022473fc03fe1e48fc05bfe0b8c1cffcc27013fdb8098171a9bf3354dfc482553c2374dfe60209614c36cd0e8d84df31829295e362e37b0e3fc9be475ef6c2986de7171a0a7d031c09231937d39b79e6aa26f21f82d0a7e58783a03edc51fcc7f06de9381fa4f3034f0e63211bcc1cade22598c469d91cc469e1bc86014171bf4d4c482785b61fca1fc2df06dfe07ff16a6fa85bf283fc3890c0ea7e698e5ba66310fe624121fcc4827f16ff0fc327f08c546fe2a016929cff529bc0fe18df0b6fe10fb13014e0c29be3ea14ffdfb6fb4ef2190ea7c0fe25116f16153e7fdeb591dfacc8089c9cb2992595a35bfc7f0bc8606a7f38ffa7a9fc9937ba05464df3716717f87fccdfc6df96df0b311a7cd051d66307edfe94f56f241bb02dffff5a2694fb4dffffda1ffef5fe7ffcb6fb601fe7fea165504⟩
private def x179 : Box := ⟨(71,⟨[37,61,1531,8191,26423,49141],[],9445020693230765092447,74,49142⟩),unpack2331 112 0x7c1b5a873aad0e6a9c2e32e0a74d59140ffe1f98008274d5914e98a36f4c523f52808661ffd53d7eea4a53f6d3d06929b27dad3d43f69c5aa9e5a796f3a9f87bc864a439f4df3c0413494db4c54694aa378674db6f498a627a4afeb9b4e2d4dfbc867e02df2d39fe8a9cb4da7f9806a99b918dc1b6f78849c546aa764fd7a6de473a4a6bc8a591b1ab89c52ce07d363e3c8a0086703fffd801e9aca67804330f41cfc224505c6e09e12252ce116380219c0f87fb8458e7f4c3404303f0fd35ca4686008661e2dd347e5bfd6fa1f8b79b09938d0c7d2536f219b7f812dfa4a5bf00f9fff372418c06687a171b9ebd2305005c6e7dbd2305329c09f89b8a8cfe198787d373c041194dfc4b63e1236ff87a1f0fb7fa34321fda34703f790c86dfc70ffdb0fc5a020802180209e9ff234339be18fa6fe3863e1cc906c7847825503f1e433281cfd379e0209cdb211abd24439ef2181f3d43f8690ff60d23487a92827a63fd5e43398a8d54448363f08468b8c3a30180cb7231bc1b50⟩
private def x180 : Box := ⟨(72,⟨[37,61,1531,8191,24571,26423],[],4722606447841377446257,73,26424⟩),unpack2331 142 0x59b7a5ac93cdc16d14f902e35ac7127a6bc8a7e0f229a4e02d54ff405bb4fe138a8de07fc24c3f524ff7e010cfc03fdb7878b760f98a7fcfe0f21853d3c16f876c2bf85007f84ff07914c3f1a7f01687f87fe02de1b48a70db61e53603cf03f687e2df382a43fc8c9f8749e930fd6d3f1a43fe448614fc2dffc246df9a986f3a9d644293f9f21d4fd1c22a37c5481e1bc86722a360a9c7fd3b6b78e0b8dc05ac7354f047caa56f43ba032961ea6b00104489bef23902a3229fa3f06148a6e7fe0f219b7e409ede1270f987e7846c3e3ec1f4cdfde6a9a8f0b8c129ed1eaa537ccd1a29fc22453fcae7fde4521f16c3f8904cdc3a9d359bc38f829cdbc570e7fe1edbc39ec879ffafef229c38b787c4827f790ce1f12090f9ff4dfc1e171bfc01bfc224118534dc7a534ded6ffe11209614a6f4ed560e0d8ca9e6f30f054654fd24560d429e691d226f691da7378e00920746b29db4fa7c5c61b18a5538a55309f4d29cff4d9f9aa90c394d915e9bb48a69bb6c3f790c0e58a9a0194e1d37b6c253650fb25a14e1cb229e0b2280219e99b07ef7d34602180209b70e98546fc8bdf06914a4e11ed3de453b4e87a6de430a74d87cea7043ccb98fecc09e02a37b607a9f207c2f219cf5308d00abf48e047e061f37028⟩
private def x181 : Box := ⟨(62,⟨[37,367,31231,48991,524221,4194271,12580093,16777183],[2],22300747033385248055933732159904290025585243,145,16777184⟩),unpack2331 130 0x745a9993b06781fe268539bc906e5bf0f16ff4835323e59d093bd89c8f21ca86d9f853f03ffcc037fec02080219fc5b66b287434ff8f639fd0008a7f400209f81ffec18f1ed8ce295eae1e6010cfd3fe794e1edfdfb15ffdec022802080209ebc7d430f9bec6c7c799ff7ff81ff7edfcb61cf9fb43c7e7c7876df0e1f6fe0d65faf0fa0e07b0387c5b0f8b5d16ea89b8d0448247ba2823487f68a24fe11229fe60e7f80b7f920c098e7e4f81f3e1e7d5a1f790cc3e37ff07bcfd9f4530fc0ffbc867db0c8f6e6170fe11219e6f82603f3ff800219ff1209d937211badfc0fe61e87f61e0fedf5edf8fc29f9807f83c8670f1be6fc4efc1e433edc31ffd4e73fd2044867241ba404c703e043e7ffc03fbc867f08904db314f683729e05bcc53e06f314f81be5e23bf487fed1e433b7da0dd379fca6f5b529e1e9bc5a0208bf8d4485cce08b392179957fa16aff3e8633238dc64b3b12079e87f16af3c35fbe1fe241004117f1aad14cf7c75328600825667a13a8a07e2d0104ff8904⟩
private def x182 : Box := ⟨(63,⟨[37,367,31231,48991,524221,524287,4194271,12580093],[2],696898386331748991919640420738078645541627,140,12580094⟩),unpack2331 101 0x326391b8ccc1a669bc9c3e2dfef21998a07ad8055b7e1c9b1ce07e3c53f8c7cc1f8e70f241b68e140fcfff8904fef82802080219ff12083a373fb04e867f064c867314f2d1a270330fd92dcfc9f03e7c3cfc787de4330f8dffc1ef3f67d14c3f03fef219f9879f0f98904fe11219e6f82603f3ff800219ff1209e7f609b0cc3e39e1e1b04f25b1de8d63b22cbb17624ff8f4481f8ff8b7f0790cf3e18ffb28a008200867e02dfc1e433f80de6281c07c24185c60d65beaa06c0f0f16e1e2dc3c5be65463b0f16e1e2dfe2dfe2dfe2dfe2d3d196f2748c18e71e11608936754477f16ff16ff16afdf01040104ff890488ca8e3780820082008244e4b630449b396cf642eec020802080209aca19ddb0104fe2d010401040104ad5c246d9e45010489e4b433010401040104⟩
private def x183 : Box := ⟨(66,⟨[37,367,31231,48991,49141,131071,524221,524287],[2],85070644369796675220940851540809961699,127,524288⟩),unpack2331 116 0x1c8631e8d5a9d20cb21ca712289bfe4d7fc4822a7e123fb48904c22a314ed6ff4980f7b4e1c3ed3e7fde4334de07f3b1e83927185c6ea120dcd37f9b46127e1890cc3cc9fc24ffa0fc05be18c0413f84d73f6837f682de26f9ea81e903fe1cffe2433fbc8a7e02dfe11209190c46f5090859c2cbb2218d0889b7c3914590fe4460e739bd73876f31e1eddefcffb871f872b7fa0ff00e1fc5160737e21fc22413fe2413fbc8a70e3f0f16f53fc400433f87b729bcc9d0fbc8a7e727c39fe7c06f0e7f87b0d94f043cfd82461f9e7f80b7cf873c3cff81948055aa04a50f1d62832ccda6fcda74536e69bcd20746e07ece1e7e1341987f93419a6fc48233f2b3c74cef939951df0e2db32790855d3e502447af2cd711665715f9632bc4f261589e5057f507d2534de69a0ced29a68d1351d675b5def5ab842a25473a15fa2b288ebacb5fae615a8ead95fe8a2ba8e58a30185c60aa52150d8f86522d4f1a1d3c22671a1430a86aa652d09064c55394b4cc82443119d23cb4192150c1c2d185c6ea120c3524659d3275320c730ca45b3d1b209d4c88241b8d8c52d33263e52d33209878b774c91e58410f498904⟩
private def x184 : Box := ⟨(69,⟨[37,367,8191,31231,48991,49141,131071],[2],2535322113953773316539210132767,102,131072⟩),unpack2331 118 0x64ee15ccb045971732cda762a36dcfd529022430a0e8da6f30f4a0b8d4d81b5314e3171b9a6dee26f5128a9a686b476b2000ab69dcf1d1b68a94996151a9130e8da0149e2dc76a1c8c8e3d1ab0659dad3b15187b8a8d4dda47b4de4321f790c029db9fc393fd3a7f41fe9ef3f00008661fd120987a4890c541d1b94b491282e369b91b5314e7f9a6cfd8a69b3fc4def219b43d3b6e7dfc33c0fb348a8de94898a46920d22d3aa791228a9e5212364dfe460a43e1c3f8914cca9e84837070a6fbc8678633c1fe16ed23632a796ff1518a4246dd2603d0f9e1fbc8678607e02d1d1b9da76914df790cf0ed9e0fc5a1a4fe7fa408914e36314b4cd6ffa89b3fda5b70f6d814f6de9be47f08f9f6e0cfdb787862e3754a40c762f3a72441127bd650239ed153c1b90450b58623463f698904fe2dff8904ed3b8ded3e2410c4662e74c218c20b397921afda78904e9b8b7a6e2dea14d7cc3a853f3419cf4ea26c846cd86769dea66853e52d3321850746e9bcd34184831454e9b363f27192a52120d3618a9e52d3321954e52d3d27033f872687394dfb5bca7e6c4d7f01ef0e37c3f1314df43fc26833fc26413fc26833e9920d85592dde30459094f8904f054654d46f82a32a6a376e0a8dac6f565c5afcb2e2f7f8b7ea2d⟩
private def x185 : Box := ⟨(72,⟨[37,367,1531,8191,24571,31231],[2],302248573600669558845867,79,31232⟩),unpack2331 142 0x38ef5b11645b596f990c8694df7914029171bd4c48640a0b8dea120d1c19ca6d330f74de6da6b37f8116381cf8030f1808661e2d54e7c39ca0783d7e0f219fdf6e9bc43a6f36dcf6e9bc0f82e326231a3631b0d9694d5fb94b46df29691f4dc7cf64cbc08129e007dc9f94b4790cf29687fa6cfe73764dfdfef219171b29687ea94d9fd36db171b9a6f429f694c722b35ea67ac09ecde9b98fe6396a657f322abe534d8f4de34d67b4de8311971fa68b7e9a2dfe83caff0fcc65357ba6e4e1f790c0f35487d14d05eebe129ffb73a9bb5956eac99c02a746278d8e661482a7a18f9161d3b51a1f16ff61fd964ff64da19f0e274954c3ea934d9fb4f3e1f16e934d8f6d3fcd37f1bda7f387f1209cd4fa91049fe61a4fe7da4a2a79fd314c48600827ecbc7f58ff6543ac9df6462be0b0fd83e22c8b14e9e590465248e8de0feb171a87466c14e52af2396954ec029d4a6c3ea69a509d2536c3ff410ea4a6b48fe9e80a8d94d539ec03634bc6291719c3aa7af71718a5bc33d35b7cea8a7aa07295bc5c6af23aa7be7ea4a791e9bc48607a846314938d9b04fc18f171ab03aa7a784546aa6856af5d98c9dbc795feab08a8d54b4f22decfea9e0d71961f0f5abc392a22c36261660cb5ac8ee1f8dfd23981fd239fdf1cffe48e5504⟩
private def x186 : Box := ⟨(73,⟨[37,61,367,1531,8191,24571],[2],590348147342090970177,70,24572⟩),unpack2331 104 0x1599a624400a806ae3badfc21a895a19adfebf6a4a6a4e3631442e376034d54f1e432a99487d537d0ff80b40411529bf32d94a6cfe9b8f0f401a929f202931c7b1518a254e6b49a6ed23f84486736871719c1534d29c4865534c539adf4dfe0f6df80dfe1cf326fa78e7e26f0fe3454fcf09454e2431522e35314948d1a194d29e3de9b8f26fca48fe9a47ff3010cf03f1209e9b618b8ce03a3534a64635582a9e68b8da08fa6914e9b6914ea514de29d35b729a6ff70ffe4546a54a72a07293e53a6be0a7861808270546aa690ad6742ae99198eed0aa70f8f22c7d5ee1f16ffa1af14ffa0f9bb37cdd37f2cb7f063fe087231b1c56dd327212fe39ffc71b4f466218c22c89b8de311999123fbbde9dfafe252dd7d4a36362e355a712969ff7681eb91f1d1ab887eed375a789517f10fff5dfedfc601e3ab75b66d0ff8ebbe399b66d807c73ff8e58bd9b43fba320c46dbb36c03⟩
private def x187 : Box := ⟨(74,⟨[37,61,367,1531,6143,8191],[2],147593043389461756941,68,8192⟩),unpack2331 102 0x745b2698932b376b24d6b239f20b819c38dbe056453e6c98238731b7ccc9bfa1f3373996c3a37f4846cddb0e8dbe0e52764c54353b49cdb007f21bc8a6d69cf1ef22a307d368e0487f1218a90f9e99b1c3a9ce7f4819fda733ffbc867f302dfc0ef229151b80a99e1211bc1d1bb0f7fa168dc08d14fb4bc867ed237fcd93be6bc09c5460f9cfea660968d1c19ed349cff864834546e02a72349b5363dda73da6bf5301b9bea07923920de60c7e93326ed56f6c2e36d639ae77bc3270f8b7f8b70ed238d3e853b36867d236c3f8d229ed187c83a3ce11e1b64dec21f26f029b6f9d367c3f8807c54c3d45c171b8c353c171b00292a993da6629be0a7ed1e4339f0790c4dfb470ede4df64d48070f8070fd3ebd81b01ceb629fe83b4299ff29ba87f30ef219c0f9b6021fc0fedb8fdb9dee1b6c3db98601500d40556c243c8fc58c06094c485a95d9c6232ede300ff77d9da01d6e62ebb393bfbbff9e4593c6311951fe83fa0⟩
private def x188 : Box := ⟨(69,⟨[61,8191,11743,28411,48991,131071,524287],[2],1298075584013335077441139275913593,111,524288⟩),unpack2331 123 0x8adda7234855be723c67d50e469c74e289f83c8a7f029dfd06a79b05b5f1ce2390fe3c867ec198ffe06c07c3ff21dbfa89d9210f99b6fd7a74817f0cfc1e4330f16fea702e1c3bc8a78721f8731bf9a8ebba57e67fc39e61e2a373691ff1209b2bd7abf790caf9c6f8e9ec767207ff81ff7c04139f03f81fb2df452cc83d7590ae1e830f41fc5bfd03a42f32c7e9fe6d3ed18289bf49ce9be7ff3ffbc86787890487f6b7fdbf39e04237d399a400827bd472dcb6403e9bc34b76c8abfe67f86f2190e36373373fda1c8d0cfe2d84a70c3f16c5c6b4f8b6c5bae8b23b06736f00ff016f96307ed387ced30e2bdf7fc5bb4fc16f69f05a2425bd2a96fd20e34fd9f05137ef2194dcf1e1ef6de7bdfb6c04121fb2760483150db5f8330f790cf019b969fb460a14fa7cc1ce9bce7f0e7ede781fde433e43c482436fe9cb7f983db230fcc4867c287d640ffa7d5bb23217762123bdf4dc5ac13acbb01040104d77ef9b4e1ed3f05b0d429c3f2a9a3f029de432a90299f5415180a796f1a2a70c4e62d6ed2dccfdc3e2d⟩
private def x189 : Box := ⟨(71,⟨[61,8191,11743,28411,48991],[2],18889666004193101535609,75,48992⟩),unpack2331 144 0x3d4c52348af98cd044ced9453271cbb7c1b7c2527f863fe83fff0d0a7f805569f9b7d378dbeda71fefd879b7ffb6e1f4f364ee1de453e1ff6c3c43cb6bb7d3092008607ff60993b0ad4759ad1aeb11a2daeaffe7ff3ffe82bfdffc0d8be595fe3fdb70f3787fed03f9a1f00f6e01ca2f37b0965fe2f307bffaffd7e7df4199534de21aec2bd74bea50104d7627d474ae951c258a8eb27f6bdfe62ca5fa68b7e9a2ddb6853fadc55f969fff08ca0ed8120b8da8824e3fac78bb4f4169f401e456873872d122f9a9bdb69bc742f2fa6f1f97efd37853e89e1cb6281f6a1cfe83fa00fc7af8a6e7ffe9d010c0e0a4df3a87e87b48a61f47f4dbe05366dc7980a37067d34dc80e8d82987b6f908e8d0a16af6b786d239e19b540f14862e37c079aa52de2bd59acd8eacaab3e55fe9b410ffffa087d07d557af8e74c8999d9e1167c95e9b5abcbec8d2b1e5a950104fe803f41662950fd07d67fa0b3d4af1a2ad8c953d9ea9e3a3730c6f0ce1e8f9f49d0f9e1f9ff4d16fd4ec6bd47cc34115e663e43a0⟩
private def x190 : Box := ⟨(66,⟨[61,1531,11743,524221,29092351,67108351],[2],2596148436998790280074463524234549,112,67108352⟩),unpack2331 122 0x3371b099093590c6e4c868c1234915aba6bce0db8731652db78726fe5863345fd70f980e7cc75c26444eb25f0fca0f6890fcc07db75f3f873ff4cb1fab583edbaffff98e1e4df45e787ff0a0f0d0008270f282bb77a8740412a3ab17c340cad09daea7a1203ab59840eb1ee21fff6fe2fa87a8f84f0fc0010401045fe381f400209f90991ccb17f9c491d3ab3151ad85650cfb4af5f00208194e821fc0e1f41c0f816fd2f01040104fc507e0180827d5d9371a1d151f54be28be769b3492770d9a893ebbc04103fa6ff013010c01040fe5403c2dbf87ff0691487b48a785b7dbc0cdfdc3ccc736e1fd71cfef07407ba00413cda04603efe0c79bced23f9da21e769b0625d2b97fb5d7e97ab3e2d7e1feb8f8507ae70bd2fb5e3e434002181f5b2ece2c3e63ab2ecad45988d163a27d8d798556e4491b93e898ad457f6d⟩
private def x191 : Box := ⟨(66,⟨[61,1531,11743,262111,524287,29092351,67108351],[2],680564736032039849825732030868588106233,130,67108352⟩),unpack2331 132 0xe7a358bd1c4b1399e7d73fd33ae479fb74df9b6e400413eb3f0848edb86f2290ffc39fb0187e1ff80b7fa0e4acb980e1f86037a3e0a008a00827c2831e01ecf2caad8f7746e32c7a3475adbe6e87fe8b40413244e5964542dcc877078ac0412bf3f3157fe62edf0a0f8507f41fd056e6282fcc513c3b6d64ce57fd400209fea0fea6774e4f2ca0c73acc915946036ff1c3e596311d304f35ff089040104ffd12091ea1fe42648334fe668b71eac8224f751de1e2d87c5b0fe2413f8b7d7bb0104010401040104fb4ff275a8adbd2667c1ce0fd9e893c3415fc0ff8624303f379560fde4321fb21fa7dfa3fe10ebe3935cfc2443fe7f879fd83e63ffc123f5e7f0e2433f0c4867f21e70fe0b765fc3ff0790ce76fd016f6e7691f81e0fe43cf87f03f3da3c867cf683726623793a0e475862327ed7d921d0722269957ead51dbd6ceededf39816fee133ec3b7ebe116d7f03fabee3620f30f643d039f642acfbbc3c5bead50361e2df8b9bbc08aaebec33c3c0b70f410f8b56e5812c6365773d1a36188c84113744919742067dda06cd6f58⟩
private def x192 : Box := ⟨(69,⟨[61,1531,11743,56821,131071,262111],[2],4951769861824392237847048269,93,262112⟩),unpack2331 153 0x3946b6b774c6234eaa249b2bafa27c517badfd236010cf1b0114f490401045e5b38744c6680155a62a3723e768c21e3f62e1d010ce76836afbaf69e2d0a0749040fc08ef60afd602181f8d804303f353faf4f5efa8dea8e927c749361b4dd1cb48a8cadfe616d43a647ce8ab647a97d61d7ef5e7cdf3db6de93ffa4ff6f49feb77f98fe83e1fc0219f59f54d797de1fad5c92343212737c09bd576386630b84dbe1a0fe07f5f17fe4e489894c651cf14a87f7f07b7ffc515f49ffd27ecf06232733401aad38d8c900e7b48e1f790ce43ecd369c546e13e7b48e1f790ce43f4d9a7ed38f238be24ffa43987bfc84d00827c3cc7fe61cc04103f790cedf40e120c076f90fac3b6c0413e43b1ffd07ed0ffed06fed38358bc5ebf15188dd115c13fa05ba874f47b9156f47a97f4e9fef21802081fe0b7d623b58b28673ffedf481fe903dbe903d72ff41fc5bf82766fb75a03fcfacdf6eb47f7f759ff000e780a8cf829eb8be75187db7c0ede929fb48fe11f3d98adff000dbc3d33debaeb6b93c687424e6fc0436cdc27f9b60a3dadfdd67fc00fd3f801ed499a9946934d41e515a7⟩
private def x193 : Box := ⟨(66,⟨[1531,11743,56821,131071,499711,524287,2096893],[2],170141257611616523252440702086324552339,128,2096894⟩),unpack2331 106 0xc42648988ddb661708b3a1672fc83fded7f388e477a1bc69e1fbd33f7627dda787b4f0f0bf07e5a6fc181f93fabffc5abbe19af7ba696eb23bc825639d433fc86fefd76c80d76c80f42ec0f36ed31ed40e7e3050127f340229ff1209ff9904f1a7f1c3fc48a7fc42ff8e1049f70d839fe7b721fcfc0ff3c3f1219ffce1fd890cfb7604f822d1ea63b0e7cda4fda2a372d2d3f3693f68a8dcb4b4f57b38e596c1b6f2187e438b7b524c3ed4930eba35a411af5ccd3ac848907e9e64cd3fd07fd0030104fca2ffe34ceeb1d0fd40e1fa81b217d07fda3c8e7fc2dfda1fffa2413fb41a6e372da63ee1f503f2665e1d0736f00ff0790c0ff16ff0790c0ff16d47e8db07f03d7700fcebd87a1fe0f527c07b6e34f1b1b1fc69e2a3730104e0a8c1fb38120dcd7b47027af33f5eefd4af10f5e07d7ddf5f03cc5384df41b92ba16bef5d677eb169b8cba045aea08e9d0c5b91f75d1bef4938904⟩
private def x194 : Box := ⟨(70,⟨[61,1531,8191,11743,56821,131071],[2],154743398553298399610108589,88,131072⟩),unpack2331 167 0x5b4ce623c4f1b22aa8dccc49b45460e65bdb1d7bf5814db7bedd76914ca60db5fc8550a7fe3f175d5d72f34dd0e69b8b71eca92343384599c117d387cc61f7f69b7cfdea262a1b8dc18d3496df951948c603794520155274d0f23918727b2a4f367a1f26093f301e34fb21cd40f3d148a6f31ffdf008273171ba8a24241b15197b459243f8b70ff4e8d140fd2638082707fcf8bfb7387f9cff80f7f2896fac6ffccf2f3c9f0f81d799bcb7f4d1219dbd3698f8756e6a4e03cd3b52687b5a7ce7d4f2d3ab0e8c1eca86cd16394dfc27f807f83c8607f50394fcc1cffe00f7f091fc80b79f0da6bf687ffe1bf86780453f8b7fe2410429a6f61ea6ff246a7e18f59372a1b91a19a9ef0b7da7de43369e794b4f690e7c5b0fe24303cea71ba4cd4d07ed36f8ffe51e3a3754afa029f4129e0f218129b7430caeeccf46bb7081518a7d00edb4f00f9c09c3f509fed09fed00fc23c02081fe47fc4827f698ffb47914fda1fffa2413fb41b87bc867686a3dac1c06ad7174c647462dc6233a8a52c27459ea19def6d366f71f4dfb1209e6617bca709b1209d316856f64595daecf272c22df616b3b6751ed9e9bd8b74df71209e9b16adc22f215a4d3503a304e176e1a9e928c5be16f20713d14b3a0e6da4cd4c9d0f993fd409387de453e13d7ee9aff7ff1219f9c06d7ef43f16f9b4cf490f3ed3f207c36cf2fc2a9c33e534d875976c67d26d4c1ecac766234dc662c15d26985b983a9e9281fd14b77d26985b85be5ded49d30b7fa0⟩
private def x195 : Box := ⟨(71,⟨[61,1531,8191,11743,56821],[2],1180607445989565957459,71,56822⟩),unpack2331 100 0x1c644a658015750a459d72d0e7d64538731e0e8f699d1fda1ede15f687bf83cf31cdf1470fb3350e618400827c1b7f029fa66914fa69bdd314fb2e5d0485b5adfcaa0afd6b8f5e1cc5465af1c3f8c87ff30d052d1dfd75f2b226b6c194b6e1edbc3b6ffbaefd61cf310e798ed0f4de5b28af2dd1879d02ed92c39e83f98f316a54451d5950fcfffd007e83d55fa8fc37914d7f7fc5b5feff8b43f790ce079b0b7e9d5e8d587d02ff15e8df84c951461f41cc0b8d5b1487591cc2516853f136636fc4dfc3ba3ec9ba3e9bcbcd3db07db7e9b9b7f64dca21eba3687a70b8ca3b38d7f7efda453e99b7cb219fcd727fc30f9e093e078d3d00fb4a07fb6c3cd2901ff3acc7b6c4b3b6f8171826⟩
private def x196 : Box := ⟨(72,⟨[61,1531,8191,11743,28411],[2],590314111825021707069,70,28412⟩),unpack2331 108 0x256148f002a01abaad0a0d8de605c615f505460f0aff6dff70a4d4e4fb5a24c9fb4de433b6d33d769c5a19a9353cf7f790c87c3e1b48a70db7a4d4d313f3a8d3fada149e58a43c3ed393fef22987870f9e1f3ccd25369ec7ae45461b182a887cc300f6cdf35782b211bb583a303e8a7521ea1f68a9f07a4ebeb9b454e37b4ef219ed0a4ffba89a18527c0f4290746e2dfed682e37a4611518a761efe1cfff22c703f790cf0e6de7b70171b8b7fc07be6fd006f09b0c6036c5434e827f4c906e478247a44d1efa44db7fda6e18e91363810349e39f68a9f73e2a314d4854e9be73e4dfe3c546231b95459f453c37914f52128006054629fa470207a83a3652476d20b8d4dcfda7c9019bfc8d0c873c54691fda25bff44866df873f0db346ffe890c0fe8543798fffd32181fe8543793609c3bc8607508c6ca32473520e8d4d16ffa89be9cb7e6fd248edf69cfdbed131ed60461eddefe6f785b7cf0a15acf076cc25fb799608c36f36f7c8a8db5ec3e36f6c22a3716d72459dbcf3410aad19fed60079b5e7fd668be73601c4a816eb8db5e36⟩
private def x197 : Box := ⟨(72,⟨[1531,7103,8191,11743,31231],[2],75560446448859116323827,77,31232⟩),unpack2331 142 0x15da9167ea91a2629f41eb5ba6f30bc9010c0ca732fab0f9977940432b1e63abab4f6914d37a0da14ffe5fdf904ee154cee323c4df78a07ff076e6c7f3b6f61e63f60f2d3b14a6e1d47d8e9bd0537d069bd02cc74ee3b7e506231b8cc772cc984279ccb394dfe70fc688b7999176fa6e1ec51e66020802080209a6f0fe8d330104fe2d0104d8a69b8dd47ddbd378b78e5aaac0410041004129be2db217d56020802090d429c3b327705527503968a9e3577d9c12786bdfdd77879c5878a9af0643ba03f7a129d02f9b0f51fdbfe80affabf53d14276929e67e0ce5a79ffdb87ff807fed08d0d4f94e619b523a3652dfb494f347067369fcf0f9b6e7f37c01efb611ef879914dbe9b1229fd4d70fc1bc3f224121f0ff4dcc8a7fc4d4c07f91be1c87fb619a0cf87237fdfc02280209fde43004103d5261b1ba8b8c9dd4fd03fbc8a6d3de4303d429f980820693c6f535f8583bfcbf9151b8fe87b48a42938c3f790c4df861d267fb4de433da62d4b47650ce9381fde4303a4f8fff079e3186c36362e34cbe587c3f42db7537d5b75abeb8edd66ebff5df0⟩
private def x198 : Box := ⟨(72,⟨[61,367,1531,16381,28411],[2],36895521493144132551,66,28412⟩),unpack2331 119 0x7d6291a59c29166bc6bc256459582a692821f40930cdfa27f235c59c6ba6f1b439924dfe4eff1a507a6b6f29db33427e1ccc007ffca76ccd32c99311ba19c321ca7ff3bf24f4d790ca454fa261519a786dbe70d0e3e56263d8fa9e687e70f6636b348449e8ad63535b4f6df4de36c0413daaf824f7a36371a2a669b5f85fe2b1e59c25649f8731f96d8b10c73d36635cb6bf5ae3c3c32bceaa94de3f008265308fa6e3a4d34a6bb80e598a3cfde69ba743e8590ba56da53807597333e2bd8ea94de0b6a9a6f05be439bfaad8bed3cc7edb0ea66ca06a3f161f41f46fe5f8301b1bda0a30cdde192f92242b0e762d6fdd169cedbf836fc1645385d1f7443ab7c2dbfdb7fb6fc337c1fbfa00231b6fc040a0b8ca9e9fde9b82bf828e785e281f3643119246f319453a9e9f89dfde430349b71b62df58f87ffa7f9fffb6fe6c03d0906bc2e8f0ffc3c8fc3c0fa1227fcb6fcff⟩
private def x199 : Box := ⟨(74,⟨[61,367,1531,7103,8191],[2],4612384067980460553,63,8192⟩),unpack2331 210 0x3231794cf14795a2484a5647390f66dede17a1f918086008600824252c30db6052c302999741359afead0e34aa738fa6e800433a6e63171b95d0ce1746d8b8c19bf6fd48a8b6d0ce5a2a64832df53cef7edb0ea118dcf2df7d43d7431a7ac8a5a14e6f8d2a9a8d4171bb5e04f82b429f8379a71bf7f55e9315b4d27ffedbf69bc8600860086733782dfab6c127539fc0d48a8db487e349f8ff6d8520a8d5487a9e0af027d0c7a9e854433d523cf4a258b622523c0f99b357b3bd2412beeb0fcc00827836f2608a639fcc6b91fd2413c331e198e6d30cdda0dbd37507aa7de8b647b263e0f40b7858ff22f3d3500054035576a249fb37d3bf537eedfdeb91fd710d731df505f5cff5d65f606cdb606dff0ce115813cc88a6681e66ad0e70e2d0a768b8c0b829f6836f9a7c75f8a1fd1fd3f7ed1fbf98fd0b7ed1f8041004303f3710c359140104faa0edc23c3b48a69038f9b4e1852783fb4f9e433f478e8df992df82d127b057413c16c53d33a03f41fb6e93d33c865a7ccff845be011fb6c353ca07f09b86cba19fc5d0cf0747f180860527860556a045414ff5ff1ff8fe1fb1581386d9b50b5ad48a19e137c366dafaf0b6e1fffcc6dcdc0601c5b5a14c19b2d8a7a5a1cfeead38a9fff3ae06008661e83d30151bf22f7c1a453e0dbda7bc8a769de453fc0790cfdb9839ff022dfef218053e87a6c5bcea7043ed5ffe05a14fc011fd57a9cdefefda45369e7fdb69e430151baa4dfc13438cf45d04accad6ec8f5dd2324dfd77fb3f1d77c73fec85af81bfc37fc5ec847d95378ddfd2eb30f465e11211b8de1c247⟩
private def x200 : Box := ⟨(72,⟨[1531,8191,8783,11743,14207],[],4722473874986417267051,73,14208⟩),unpack2331 96 0x3f02d1270ac8e7385b7029e30104e1746520d83b7937d5647004138146c1f36d87e2a36e1f153fbdb515c846e605c66c1cf53942bdb48193f6987da70fb4db61d24a786d239a40fa368a07c50008a43e3e43da1373ffc5460948c3f791ce769870d276cb140f85b0c546da500f494c7ff16ea108c1e171af0241b1b36a8fa29ccd35329f5f2d3faf6b4f16f6c2921f69c9fb703f37d36c16fda62dfa34151b6947d14e903e8fa39da7c2d0d2701808a43e787ef2190f336b69b9f0f9ba9ca6036f1a727e43bc8a79da49ff5bfefa6e7c9e1ef2181f8b70f790cfef219fcffef219f862413c87790c290f3e9bf87fe02df9c478d8dcedfdc36d862a36de01e9207fa481e9bf0da6d656853e616853f2b628930ac8a5a7960020969f2fd0ffc0430041385d1ce1ff0f3a36151a1e9b8d3347465e04⟩
private def x201 : Box := ⟨(72,⟨[37,1531,8783,11743,16381],[1],73789343551508051793,67,16382⟩),unpack2331 112 0xe65548b3a995324eeac2594987f5d91d2b439967a72a9982794db0d0ffc5b87a1ff016ff7914fe6e3e0a7f603ffc80d010cfe2dff87808600827f790c87db31ff06dfb615ba6e7d80e1f0ffc05be70bc862a439e63e530ec9df807d9a7e79e129e24305c6c0a6db87188cb0962abaf46ce35dba4394d074dc5bfd00898b7bdfc282b96130ea09498682930d07c22dfe522cc69d5de9fa482008674dc602189bf8529823a619473fa0fe82154e8008200827db42d8263fd070b0d4e537ad36e7314f0ad0a527bf6d3b6f49a693fc1e433a6f8870104ff00ffd3699bebf2a6f9affd3f807fda667b1cfabfd5feae1cf376261f93d78b781f996d53f209d4df260209fb416ed3b6c22a324ed41a6a708d26b81892d3080c746d927f515aafe657b2b7afd862d57ed275399742de467049e2d824fc4827f75b2799c7ffffbea3bae6099ba8bbfaefc9⟩
private def x202 : Box := ⟨(74,⟨[37,367,1531,8191,8783],[1],1153127065494282987,61,8784⟩),unpack2331 102 0xeac29166160ae0a7dd1c0a5b7aa71363e9b6df30ffa8e568539aab62836376cdd15da7b48a74db6ffa0e9b6da6fe47f08fe99a4500413a6f81f0da453a90e63dad05c6f27c3a8530fd48727e9309fda0b8dcd8ff940790c4dfe130104fc03f6ead0a7e6cba28d3dd1f74728011d37020041385d1cd5037ba6e83e2ba0353ce3e7521bd049e3fda453d37234dee80114fe63c3401ca6ca3f06349ae3b4e31f2d39b328599532c00a806ad77aea6ab429d4d6f693115fa89399b451a7da472d1279b66949e603ea6910d9a52734da469c61a4e7f36da67fb4f03d4b4f63e6a0a8da9f98126a73c33526a67fb344981f2d3a87f30d4c0281fb2db4d4b2c38d0546e6faecdf47afe97f44bf93cc2e8fb6ad8a755a14fad0a24e1fc0413fe1a7db36b908f0c6906c6c253427bab4b3c56ba08bdb7f98⟩
private def x203 : Box := ⟨(75,⟨[37,61,367,1531,8191],[2,1],72078647268172761,57,8192⟩),unpack2331 111 0x2c5c623291a0055ae58d711314c73c8ce5514fd35adb183dba8f6e6ff9fff8dbaca6ff7371ac1395073d1afcbff4ffffc9f08fba08a6fc9ea1dd6673bd9c5dd172de0caec9adad62d6ec8114c93f2d6f62551cfb0008200860653b43fe63d4171b840010ccd86e7b0470e4a86f3b7d026c33d39a1e120d23d390e6d96ff8b7f900d6f1c79fb7fd54c73e17b505c6f28d3fab8fc79fff9ffd9d2b027cde4dd6e53fe61af506bfdbfe28f513fcbfffe396ebfc6dfcfffc6db168ebe18ef86786c5a0bd8b27762cb6d61188b3d1bb22594c93609ca649fa6ab7c230753fffb6feff2ed3b6f036271e9e29dfefacceeb5b0bae4fde1f477ece2e623274e60f08fd4bfa98d2ced2c246df644c2d98aebe58541ccddb80dbe4e9e1f2f4f866314e9d56d649bc3985bca5f5a7c398⟩
private def x204 : Box := ⟨(76,⟨[37,61,367,1531],[2,1],8799737183271,44,1532⟩),unpack2331 278 0x2e8a1325790493d1432c51a1126286c04100413da66004121a4860652c3ca6b65f75b8a9ae052db094ff162ed87cc43e821f31f53c02080209e988e6997ae8a431c51da9965474d7e5f5ebd77a808200827408bb70496de5a7ff69cc726615453694937cb877f98da798ae8df69cc7f3185243019dd1c244ce8d7d7eb2285386603a46ca9aaf0270950c14b79dc3d043e83e320cf87409ce4116c948a29ac291a753c4b04fcb6ebd7acaaff30d07ac13621f16f0e618e9eac91f30cc73576fe396f6f96e0bf33b70b7b6f04904d76cc73904ba2f17652112076a70a614a14010c0ca5b6a6521169db79a3d2c13e5fb4224f4124ff5f8db49454cdff7fcef97cc4319c22026c5a0bf682b7e76b5b8cc1311218a784dfa3fb41b00540352e991a08c4b211661721127a482774a459a6dd1f80b438a985b008270ba3d2411234ec00433b739bb4f98a4540ab69917769e63e737d50b7587cc43e638587cf1f0db7a4867ed0a6d9fd226ecb65214a0ca6ec3eb229a40e603a9e7fc29219290cdd68b1dd9d0efff8155506439f190e7311cfcefcb6e72194ddb6bb211ff36bf0e812b2330cf47fa95b986449e990e54c473a9a58214151a760962591fd1f9d025906619f19067a3ba338cc33278dc13cc320451310ce7209a310ce72098aa89601d586b229eed5a14db982b8290f6d80a8df1529dcc93b2681f1a7b01b60930e1d6451a65337c8553fdd6ef5cc5160ecdba64b79044c531c988cb3395053c2ebfbd7fbfcbfeee964216fe7fd6aebc51afc9f08ffdfe4c459d14df931216e775a38be45930b8eac9d78731e5617c3984cf20920254b2e52832ce025066a9239e8239c12413e6c3856452d0a6c29136100219e0e8f87e149e3ed36df489bfb4eddaf04914f061f5a14da79869ee8f469a99a51b43369cfa368a7c1b61fc7efe9a0219f59e1600229fcc7f41d226b6c0433fc79be6dfd498260275c6d5b90daf96b4b306f4cf4d791eb490405aab411cf4904642a7bd2413d2413ab5222e31186fe553aea9⟩
private def x205 : Box := ⟨(75,⟨[37,367,1951,2297],[2],140754304664469,48,2298⟩),unpack2331 112 0xb7c8459c2413cc2310ce40e4119917544b16ae486244c52d935b69e634906de82a35a6a3d0c06151ad3cb6b24383636a6da29824e629b4ef70dfba4b6fdffd9a7a6fb2487fb322c62b628c46a3c3a0c8cba2e0ef95ffe536fe83d683d13e55ab4e9229da248607490ced124321a50673a506008226e92181f24866d29229ca250674c9219e9b301d24330a48676825067cd93033824867836d2024825242331490e63f98f2a11a2f504722c421ac39b811ced164530f310f12c114304a98e7d81b008278663daa7fcc434904869209f81804546f7fa02181ed97a2a6395e1bc292090f9887cc68c41004123c96bf74079b732e867ac3e621f31ecce4dfa3f4533afa91ff98c25908d3f12c1385d1e1ff824867836fac35e1cc70e63f336fa4827a4822dda1127a48a43b250634fc56e1d9b7836fdad6e3204f4904f4904⟩
private def x206 : Box := ⟨(71,⟨[37,383,6143,11743,15607,16381],[2],604498945633649480244609,80,16382⟩),unpack2331 101 0x56ee3599512188f21f92787c81fa6a5bdbca8f7c8768f70f91ef3e9b9920df6f02dfcd87b4d7cf539ee1de4300413e79fc3bc867878904ede052461f890cfa40790c010c029f3725436d0fa55bf03b79f3ec1e3c2538b74dfb1209cf879c05c6e5323fbc8674dcd0f3aa5ec328dbe61aa2dfbad6562df0d69db28b7c877e8728fde709ffa63fd3c906043e9a803e509fe985bfa616e1ef229c39e1f94910dbe72036fe21cc3c6fdac57dc33f30c3afe0f57f7e438b724278dadcec49c87b49f836307681cc546c31829db494d8b1cfb0a8dc5e7f9a81f3e7d85460b861f8f219e193e1c30f3c3fd6243153cde2e3f49a68f61ef21853ed03e9be607c2787e61f99a76ee3ec03637e79f9151b0f3c35090694dbfda6f219e9022dea73dee1b6f9ea061c6c6e7db2315183e79ed8d8c0603799d0489db1770c230893c6f2d8d0e19e45460d506e6da1f4fff98ed0f307f087f0ff6764131ffffff⟩
private def x207 : Box := ⟨(76,⟨[37,367,383,1951],[2,1],70407791057673,47,1952⟩),unpack2331 195 0x1022e443400ab54134ec1ad0a76e663c197c33e0574303f41cdcaa63f60296d846c6da520748193fd934f171b241b64d69f9699fc38b7b1f5f7747d983ff848ed4c48366e260674c9219a6e4c04b15185296e5afb084480209ccc13d1fd1c04117343168819d162ca8295df5f9a95fed3e61745613b40546fb63d37f84ff043f027e783c8634db9e6fc10d7a15eea3be535b7feb41eb95959daace5a8092704a140104010ce616de92294904914d2025067695a1487cc008273a905d04211b53c17182348174046c649548fea34291f494d1fb4b6e1edb4dcf6dfc1fbfa0e6f21fda860df5dd59d758609f76f38507a16efe19867a2fc282a192fea7547e58f5e4e5931d64371964c80ead92392f01ab859579b8c273301de6c050f36026d8bb2177462ec81f8087f01fff16d681392fe18aea9be4a7e8b17fec10ff60ff93d024ffb043f87ffd07f16d6891cad37d05674123af31184628edad1e57748f76d937d3951e4e371963e1e07fd02d982d37d0444cc2ab6615a6fa0a6fa00104ea5ac2ff415cb31dd320b85e347a1646bd65bfdd7119c9804b3aa639c2594c7386fdfde010cf0de4339a98a6d3fe614eff003151be90aa2dfeb0475edcd4fbd0f6d8693b4fed3cbc867d371e433f3520b7d4e143c331fac2f8683f38e3a366f368f09dc95b0ac7f03fd8b73bc8c5bbc3fbaf62ddd61f1b6c5bb6ff30be9ff31c9cc537519bb6b8dab99775b6f2a3a86775bd5f5d7a7a6417e4b30b62e81183b5ebaf4f582fd4c2d3c685cb7831479df54fe622ea3962eba9⟩
private def x208 : Box := ⟨(74,⟨[61,733,56701],[2,1],17592251110407,45,56702⟩),unpack2331 121 0x4519262f96abad61ed61ed7d241288453210c8e2214a2104a2114a988a0082698e412884128841174c432a6219f188254c85346219ad4fece010451e424ceb3bcd2c330a48670b6b3a16b5b95eac5d7af92d43f26c04103f300209c21b0fcc7f31aecef0cc5632d0f7443e3688b1d61e7315a3ceecf1787988e46238020953214010cf2320c0104c0e4139c82338448449a330c01048ae4224679218e2e8debc54a0cfe63c14b0cf07470e62b2e63bf0731ce0db8248233a90c721188dc8a395e3443cdad7aa6beeb87c6cb213c5d79c0209d096f4f42adb7d553ed13d54f7a482579cbe77a48228ead75347a48272f397606c04121a48257190668c4300412bc36bdce010485d475988e71a4e4321c390c0ce412b8c833687409693904d1986290825790c716621953604c2920981c82722104⟩
private def x209 : Box := ⟨(76,⟨[61,443,733],[2,1],137446733601,38,734⟩),unpack2331 184 0x14b1916317188e5682581d24521a486769747b0609bdb6e06a665a6f86d755af093cb8f587cc43e83acdd87cc6a37d66ec3e63bc3bfcc73904e720959191a0055e988e524f8112dd5ac3490487cc00827b413c8d89831a53248984a45915cc3512b06be60dbacec37461490c0104e1e7e02080209e9209d35d1f29b34794c04c4c2bf836010c5da9e08bf1ad72e17775975cbaf5d88bdb7f218a34ce4303289808021802091e330c8ea4314da79d1e987dd1e699d10ec004121786f694904fa9609f56abeb034fce8f34c3ee80fcc43effe9208bdf587cc43e8004134c4134e1548b3d480424f513c13f672889cec3c507e9711684aa18b5baac3e821f16f7246587d0188ce948809c19027a3f086fb8bb5c98ade76be2791649eed124134640899c6259e5422cee944d2d3e62a3a5b12d1ed6e751371c1276df69cc7e16de1f1fbf570f41fd07c23f9dbfdfcc4350a70f1cb7402181e6dbabafd8a537328944dff94a6e83a6e834de8369e62d3e81a24f98b4f98b4fa00e9219c0edb86d755af7f587cc43e6004122ac9bfcc264190a2dca8649d40a6026ab5eb16aa8a240f9887cc008272d19ac3e621f310f980104e72098ea112771bf3b6311848ec8aa29e0dbf2763a961f41d23d68ef4c664094ce47adc640974e84504⟩
private def x210 : Box := ⟨(73,⟨[443,1097,6143,8191,11743],[],73797216151264733773,67,11744⟩),unpack2331 139 0x1f89687385687137e30b38479b53e6f7c1b7ec9303fe34e7f0d4e73c9bf3c0413eb439dc023ee8f907461e080104fac8a5375914fba385b72bfe3630b8dec137dd1ed87fe011fb047d87cc1b7b2487a733e8a5261d8fda79e0209e34f6e5beb229298ccb62908f2c8a7aa6a02081d27fd7343c200430041023db48a423bfef6e515f5f601040fde010ce1b48e787fe1d07861f5c61f6df03db370198ff7ae2d0a6b601fbd5a473489b6914011c010cfca0219eb0f69ff0d26a03f791c010cfca1ffa6790cfc530ded3870d2607b4c3f50a547ec91364f9bc6917e14c3de4529be7d37de430a066fa6b74dd24ff137adf9ea2fd14879f4df0f0f790cfb4bc8661e2df8d234e2986a69d4df3e9bef2189bcf3e9b99a48372c194ef219b07a0a8c530c2a8ce3c546291bdd375b618a8c522878061c8b8d09b94c58537ac248326f7a284df2e84c48359c5c0cfdebd56853f96853e26da453669f6f449b4f790c010cff8ffd3c867e7086da7c5aa9c69ed3e6a5601487bc86537c9fce21808273520cc7049e3ed36d808626ca7ffb14b0fba03d8a7ff5fe3a309e5e04⟩
private def x211 : Box := ⟨(71,⟨[61,367,4603,6143,8191,28351,131071],[],4951792453135392791114853121,93,131072⟩),unpack2331 111 0xaddb60878a8d01acf449b4f327549d008f99e5310de4335e7f40209e19f0fbc8a7e0f219e7c06c3ff8045004100412d3f90fa4e0f219db4e1ed39fe1211b37c075ecf2295487c271c34394dff054f9a1b5a7d3e8b1c8753f39f769ed8fe5a6da01b49c6f4fa383074687bcc3d54c3e25a3c39aad94ed84d07e7ff16f4df20041394de188a90f39129c3e923e1c48607f890cffd8086008269171f69c61f6da6fb6c04122a342e67864151a3ce343033753bcd769e696e927c7fb0e241038f3e653c07cfd739a0104f87ce1fc48a66e1ec96f3211b0b7ff90247f0891cfc84df08b43cdcd0e6c3da47ccb46c27033f988c13619fc5464d3439fc5a02081ff9f03db0f9b87b4d82786dfaf85e473e17914fe2dff8904f85e433e6c16ab7e18904ff207c2f219f862413d989176ff90d3f30f902a376fff89140c906ca86e5bfc3790cf86343fe0d0b3cf12290151a3c9fcc5468081d22c9fb4c9ff1687e7a6fde4300413b4e7f3b4da86c04232dcf20d⟩
private def x212 : Box := ⟨(65,⟨[4603,11743,16381,131071,499711,1048573,1814431],[1],85070595836587111118284812494888614137,127,1814432⟩),unpack2331 97 0x4e34e46802087a3408b724919d0930f27cd0f36cb7343e6d1c09672d84e479fc5bc3ca1cf9bd2fa290f93c3b66ade1ed9ae10f9f87b78ff60d3bf381e1bc867c31a242679607ad0bccabd9da88c7c22df0ace6b0104f0d056ec53257e18b4dc6add0623260838741b3b0bbc485e6447c22dba33963d1a1082b42b323a1a730dfbc341e187ec531c8d137e1f0e4fc343c3e3f0ef229e19fff1209e1c6fda8ab74e4462363a1851674e4f9420a008200820082758eec04135eb2231eb1d2b010401040104311bd14cb5b61d0f60e87d830fec1860209da7c03f0790ccd0aa6f8290fa0f3ef7edbe1c5bed33c3f3ff016f098a603f188cc371a228e87de43387791cf30cde619f87f06f9871a6e3721308633a1261e7fc3d04c464b78f461bb3917fa0d2d1c5fe821f410fe0b61f0eb7aa02c110c6371ae88a⟩
private def x213 : Box := ⟨(69,⟨[61,4603,11743,16381,56701,131071],[1],309486700105720542705916149,89,131072⟩),unpack2331 122 0x477b11e61db7b1469e7f8986c6cd8053864e9bd3db99efef944df3e9be2dc3b48a45207fddad3f13d2705bf3d1ea90fc3f937c9d36df96afbe0fde4321db81c39ffc224339f80dc3b48a79a76debc6a962e66f34f04e5230d8dcd4f828522e343b7d534a7fd34a73fd36f2181f8b7f683c8a46921faf30de433bc1b75f88086785f80413fa087c5a24546ed03f9d48737d4293fe149cff969800209d94906f0046379f4a3d118de7a763c22e379b4f4b2a7cfd60a61fad78387241bb2d80867f90ffbc8643cde21ca6f021f3f684906f2d8614840e589b810c73f0f791487cfff207c27ffc482790e7a6e737d2061ed03fc9ff0bc867ce11be5c3a6547d20fb5037e0ced3b713bf0790c0fde4323c1b7ec31eb570c0104847ce2433afc9a0104fe112091327329d87002a8adea07948862d94c422d94c062dfe2df6ca67da70d613aca0ed3c5ba40ffda7a0d20716f42d8b47690383f69f8ffda0f229c3e9c7c24fe83f300fe6c03f43618a86f30201ec2a372d3049e0386a70c06d8e11c8dc6b16b587a00104⟩
private def x214 : Box := ⟨(74,⟨[61,367,443,4603,8191],[1],288291544173765903,59,8192⟩),unpack2331 122 0x35e522c28cc16c53eb4391c16453a6ba3c1af02734db48e439b0fba3f4fee80104866f8d439fea05fe3fbf30c570f9887d0736e64d9be1002181ca66cd871783120150dc284d8d6853f5803dac8a75b50e43ff010487d070315d04cda847ab48a52076914f4d6da6fb6ffa0e7a69e503e787e2de0a8db4746543eec11af18108de99a20da19151b6e566e14fc0b48a7a9c0ded24e7f69cf0fcfe07da732dd4e053b148181af16fc0db7a40e1e453481c3f067e0f229fc5a1d261f352061a61f17833eec11f7400822f5124656e8d6fe6d37ec25124ead48d002afb6f06de0dbd59b15898c3e821797fa0fba0846d45b09a258b97ff41fe7fa0fe6176192dfba3a9c3fad62e5ffd07f41fd000827db710609b8cc11ebafa5914f21591401040fd006de6dbcc1b79ff5b354cb28faaccf09d715ebeb4fd7fe4811327fd2cdc65022db69982f6575f060a9c15bd91d2a6b172f5e36⟩
private def x215 : Box := ⟨(76,⟨[61,367,443,1151],[1],8800945409661,44,1152⟩),unpack2331 216 0xf2590cd3aab5e59218c8a490d24335471174548f3ee80f3b4df90e30f3d48fe1180867f6ae3948d3b13000822f53ed331cc1283039a586008233e5ad13a986b876b878daca8db0d24121f31f9175e63a020802098a9ae148e8010cf9b6e174730ab563d3445e67861e635c4904ae798f052413d0e63d9176e1c4a148e75a14f07a4206c6ae6ff4546f6dfef0b48a6921ffa484fed3bc8676d25a1ebc1490cf82db86d76f025864075a1ce1591cf0cc6df81ff30cdfe423e6b819c2e8f0c7fd0268e11f611e959ab819d72d229d4e422bf85004546fc0c0546dbe4fda2a37213fcd40e7e0939fed33ff0790cf845abb08259af16873bed449b33f1b491a7f8f8a8de0f218bfeffe1fd83f0fc3ffe706a24c3e6a240104facfe85a02180209877e0104fef2195f2bce1fdfa7df83c862fc3e43c010f8f0f41e460fd877187e4e1f030f16f019eb7b43b667bcd7fb0f187ce301048776ded0ee859c1f802ae64f4c26af4f3786c6c66853ba9e7faf0de453490c3e921f3ed3a4e7fda4486008270ef2181d4f31b19c2bba35f3ff05a144ded997853b60c054680d615da7c61f6d9408f36cd3f89f8d3fe1b108df80c3de452a81f87f53793ff21ff790cf84ffc38e0a9e743b60c353cffdc36d85279fe5a70d37d823fd7cc337ffea9c1d02e32a60ba080356a92098524122b86f54904ec05d15eecfdeb8fdf07e299b0de80da1898906ca86d9b453e7b462a3603e1e02a363f2dfa4ae3db4ff30fe7cca78712194dfc80104f8d3f987cf890c17183e76b87c1a45332a7c11b053c4dba368766b60a787f87d07629836fd8a6007c4dc0f59329c421fe85e433f8287e0194f098a7846a852b41475e462e36bc997b06b0f731e439862f46d⟩
private def x216 : Box := ⟨(77,⟨[61,367,443],[2,1],68817123099,37,444⟩),unpack2331 109 0x2cc8323c00ab988c8d2d27439dda9439c2b22969f41cd4855b5ca48a008207cb0e6d08443ccdfca50661490c0f96da813d04ec074090918092195ead0e00d5f1568515355c0c4ca9d80998a6b829c6b4289217691cb4d27313fb4d80fd69faf5cc9de6c3643d7807f9b70f6d80827b4c7fcc7e1fe9178f969e3e07c6a81f31ca5503fec918b9a9bb7472bbf073db3360a7c23fe830f37bc38a21edbc3cc7e16d80867d247f4d41e335a14c236df503d93e6495fd6d3db87eda4843ed3bc8607ced3d53872f219fc5b49acfd2566e5b0dd1ccdb06a137ba0a26ed6dd5826f74144c2e32d6d81c8607a9219d0dfe726fb5e4ca20e4124248279a809208cae5ae1db5c8c5c8a09ce4130390402a968e3314f23114ea85ad47218a7468fcee28fd23f59dd23d786f508fe46408c813bd31e310ce7209cc412c83204⟩
private def x217 : Box := ⟨(75,⟨[37,487,4397],[2,1],549773798877,40,4398⟩),unpack2331 101 0x3b06288a4258023802080209e46208a42380208020802180208a4228b310ca990a0082074904a2204e5321c011401040104010c01045988654c412a6209f191273291870043137e6d69ed6bf5c3ba137ba004123d54d68ea5604d188e00867f3002180208bb1b869209e8fcc81346459d2d7b146b0f3fe1ed79915b40413b310ce4b53d0f98d188e7690492b5a80826d0e412d34904b4d2412d3e63e53011779d0d241327c862967cef5612b187c5b899827847ab2f5e36d3f31e36d3dd1494dc769edbe5a76cca04f137edaa6239cc433d2432d3e6398860086024db6d8c6ff6be6190663cb5f97e8ff19067437f2ebc37ab0b⟩
private def x218 : Box := ⟨(74,⟨[37,733,6143,15583],[2,1],18014996089470411,55,15584⟩),unpack2331 125 0xba25908d3148449a3204f968b429cf4d1c3e83094080fcc2f614c735ed6f0ad0a61e66390db2e8238b15afd4f7a4820082456f40209e653df7d3852412b153dd7585e5b5eeb790f31c87fff98c3cc7eb075ebfcc07e83f985a17d3ea97ebaece577aba62757a63aa5c3ce63acef523aec2d6b9dac2e3304e4115813148d9ba8bc28936e99a453a94dc9bb4e2a77b81460536d336f4914e092081dbc6dacc556b639d5904c7630fb705b062356678687c5bf8d09ba50670ac8a71a762a197413324da16e0cea079e9fdf4e60e7f71aa71efc7f41c258863851345464a14f68b249489b6dac5462968b4299b6494cdb49a6691ced2e8c36d0f6de1db7f0ffb71a71fc0ba0a66d83d023e05861b6f68e8d2699a45399b61b18023e0564529bac8a7f31e198940dabe180209d9a738fe41814c2db83632a6d3fa69d0673a0c010c0fb5d9e35fcb5fe30f074066f53936cef4e9bd4ff678ba8320cd352413aa374e919b13964f7847f2431dec47⟩
private def x219 : Box := ⟨(72,⟨[733,36037,49141],[2,1],9007276234302279,54,49142⟩),unpack2331 111 0x474c892b9884590bc86291ca9e0104f2e7756a79610c73c16473d2d0a7a4827cd4dcf0b4298798db9a58643490cc399bfeea02081d30129b490cf490ccc1ca7824a34a482708b2bd57904d3968448ba112008247ab5c29209e9208b28666fabd7c341c3988692090f6be8fe9208cea5afd4c3151e3a91092bd7ab3d7a010c0104c51a16642958d808254d0138adb1e330cd1886748faa3b045f4af86eb47aea715e9e8d1514404ac6fc6fd1f51b010cf490c87cc6b91fcb21bfe62a3a4f573a397d3ae758a06ec508f85bd456a45893d29ab629e54203e6fcda98721b0f97cd281bdd371808242533714cf5f57ac04135d2c0413cc59a02099404904ca0731ca286391e4b5c389209e5cef923d4745b0e731e547ae3104⟩
private def x220 : Box := ⟨(73,⟨[733,24571,36037],[2,1],4503729764413449,53,36038⟩),unpack2331 108 0x398920054b471992794d1d55aaec2d63468e0692190f12833825867489c180209e9209e92095e700824a06ad5a1510904e6454c90293747699b427323910da2a372da189bf180822d1d557b4e6662dca255a19cb7ed69cc3e5b24231199c316c2eabe1a0e1d034f74769746db4e4deba7da741cc51b5947583af5d77d6b2890c1ed29165376dc4ddb7137ff4df31ed16020985d27a93f2bbae9f69cc25ba2a839d8a35af33afca3af9ecd0203d645369b0010cfc061c211f16010cfe83cda3a004303db937f553c33913b4a4cc577d7b449cc6d3cc5a7cc7a17afe52f5f1ced3411e52f85d2fd0a5fe818b724404f92d7e76b1abbe1988e9902568e4f7d9af2d4243b503e5b749d4847b449b6fb4482e37f69993afdc353c8787a087cc5bf8198b3ddbfb3b5a38b⟩
private def x221 : Box := ⟨(71,⟨[37,733,46751,49141,131071],[2],18889603374994039559853,75,131072⟩),unpack2331 104 0xc91ad6b396a479ea18493fc8ff17ffefd743bb171f1dc7eaa09ac9d7efcbf06df243f2a3cab0c37453761fcc72c9432c4243118729a91243328d12830041364da47478a968c30d807e62bc37db449048692285214a0ca6d243386d790ed61a48643c490c948250669a960951411cb14238e703490c84a2506614904f92d59e48c19b65026f940cc63c37c124130a48263b52bb347814904a8a38526c3e344a0cc29209e5f5d25336adcbd34914d98b3923e156b1c8b94c7191e4a4694da49bf575ba6f9faf61f7443b7020045004100413d5137da4dfb4cc6c9b49ffb69cc53527318f2f0e6d699b6769dc2acc1e8b183281cc59d8f0e1cc052524122a314da47ea26ca13e6dabf61db74da4cca05c6e6d551a48d32714da6c029b49a04b770be129d00899d905b0f310fa0⟩
private def x222 : Box := ⟨(75,⟨[37,487,733,6143],[2,1],563004754897779,50,6144⟩),unpack2331 159 0x20c46e48689e82498f228e00822f96f330b558e431c0fc61fcc7c96bd23eb9d5e7614904010ceaa7d4b5af2d7c0235cae0678630104010ced23ed4906d69db5625fb47473dad26fba3e6d691f06c686d9ecf06914f5a6d229e9ad228a98791ca708f4df23fe8031518a6d36b9548fc2db0171be2a7f8490b6fe68a9bdd4a47fc4cdb94e99b729ec9ad1e92194d9ba9375998da0157ac423cee68f94a0cc37426f74537c5688bac560c8fe57c874181327ac00d484f219233e4234a6ca30a6d2450041004129b490cd36c004303db01558a411cd188a74c9209f25af03da89e48e09aa522e8242dd5361f31e9906653b5f48da1f187da11c6c6f3a97bc1d01a4e3f69a086921986d6dad4eecc3be11eb0844974513ae2e3402394b46d80a8d94aa019bd1248c64d7a194bf14e9b1808207a9291f494d780410f46e4ead4445b1dbf4d1f9da994cdd613a5ba0949e3d1b22d816d9c37f6d37199e77651feddf37937c46fd1ff23eb7ac4c8517276181e52833d24721ed70ed781ed544c4335347e6d7bc3b0f988e8fcfb5a990e73214e6229f73babbcd4d66b228f8d2c11884330cf588fe8fd0dff1b42b16be7b36fa9ea0b⟩
private def x223 : Box := ⟨(74,⟨[733,7103,15583],[2,1],562981012110063,50,15584⟩),unpack2331 117 0x2963324ecc47399060086074904a83214d41a3d4b551d1bc29609ad4ad51e9ee06e1a4825446fb8bb0f9858322ce5321c4b4311092bc8849f24514e6209cc413a3407490401040fcc008257af4bd4224c2a11273304e6219cc812b42440cf47fa90104a99025791f94de634d4904b3a1105326391033acefe616ae1b8654ba647a566239a320c0e9218921daf2988e2cc433d3214e7209cd012a64181d2433d24134d4904a9902579da847f328639e9219c2e8ca055a9d3a2ae39a81f185260c368a95c0cf4ce8010c0f7470b0f3ae06008670e83c86d9abddb852413d321c5cc9a16114218a42de5ad47218a729bcc69a92094da4827ea9b4d2413e52c330a48607384781b65ba68098595ebe64d7d4e66fa22655f30d079862de1cc7d478f2d77d526cf0dfd4f85a94e941929a78278478cc83313304⟩
private def x224 : Box := ⟨(71,⟨[733,14207,15583,524287,1048447],[2,1],618970404147782316735003183,90,1048448⟩),unpack2331 141 0xaa342e1150b322d14a4695c9b3a948d22caeb7f31ec6bfcca80ef9598e0104c5707f0cf0104fbd9fcbba63ab22c23e80820082331dcafbfbb23b87f300fae3bd9580f36d0e4de1ca0fdb7f908b4a7dbfff41d166aff3f94fb7fff3d50c550cc3cc699cee1e6216e437e5cee092095d0c2fcb25332188ce9d8f574d9ca162c04100412cd175f292645794913d53f85994e1f80827f3154da2b6a9b456af9de920802095f2922782f067a2826b522ce09209f46c0433c331f7d7ee8f8507db7c9fa9f85000827f31ed26faa3d20209ebae23a312a0a008278660041193d193c64a659c474591b3085bf69fdde76d5b0eadef0988f3e1f808200820082008257c5fc283e1400259c0eda1f3310f9985d147fe639625d56e74041189d3dd79633bd2410041233118f4658edced0a78ad6808200827b4cc7b4cc00827a256e8bf1dd565139830db61e60041262333a15073eaebe9d0fd07f40e912385bd53fe816d73b0cd6fea66d⟩
private def x225 : Box := ⟨(73,⟨[733,8191,14207,15583],[2,1],9223404155855191377,64,15584⟩),unpack2331 110 0x2ed04f3d1a94e0dbf98f68d9475d154b048f53a5bb9044ce49feb80827c2803f94187a0adea2fed05bfb416f648b35ace9b8c8583f418f9dfedb62c6d311ba2cda01542e88a638274a4595e98749044cfbaf03490485cb2282267e5781f31d5d38e5960209ed17f60d7d3bfd07f3a0209af13ac178559d74311958aa08bd43240e920959a396361f98e59a2b1b0fcc7f315e4124fcb5f92d404103f3002091f5e80413d4b50104fe6004112d84314d73abce0104869209aa3f946fab9d5d4d750c5385807e6617a3758df9a5067814a0c0104aefa808a3147950503f400209f27af5ebd711391afdf5eaef859fe61b00827da507f13d69ff13cb1be59a3c964f27486220663de985d911d33a375d47⟩
private def x226 : Box := ⟨(74,⟨[487,733,8191,14207],[2,1],288249876397450953,59,14208⟩),unpack2331 184 0x3a3423c00abd6211a26446f1da965614cb30f311dd6b7da40ff435f321dfd061cff8d65e1d0576165e26a38ff683873185268387418e655da7cb087cc768d15d861ba3c1d00208c5c20dd7b5e1ff5ad75cb54786f0b9da8dfcc1bfc8e0219c8b2853240fcc07e80041004122b2f462195310458b35abef5d46eeba622862ced4316f0af4b62c218a7b5d6b57085eba7ea58be85ce85c6e37a6bd956371908cd862e0beaa3e8c433148ec11508b3e4250e34f36169e57813e24a14e1591c0fcc439b0010487740082008607cdaf04914e09219b7c06dcf304dd4504b3d2433824860082473154c9385758b42aa822ec6c259b4ed2290a4e3ed38ffa0824ffed3cde453e613ca61cf0104f0cf4dfbc867f16f2cb175e15d7cb75b4f41da8aa0209ed3ff69d07f40ce15fb2987f94c3ff8683c341da72dbf90b6ca61b6e9a538c0433ed1fbf03c0413e0db0fcc31642768ed3cffb4f41cb19769ce8369e8292ada935fff6b854314f6b55e67ac3e621f400209d85a2d0f98867aef5cc749419f90c006c6920db2b70b2f5db59bf93ad4af504735bd7560d4fd15da7b48a06c2a314e18527fff6914b4fa00a4171ba1fae86654d7c13acd584c4597bb0fff54787ae8c3dfebd2fc256ba67af577d6fd337fbe9f4099bfa5fd47⟩
private def x227 : Box := ⟨(71,⟨[37,733,16381,93497,524287],[2,1],151115760758993634464121,78,524288⟩),unpack2331 96 0x8e4c3d1954d0c46564299e2f2798933ac98004100413e9bffe621f1b7f4b404321f26fd7580820082008243e821f310d24121f40acf298e43d987f023c1d1f0fc04100413904e4a649c45adfba2d3bffc70dfed7e5ff31da5bc3d6b7c187dd0104f4cc3d32e8243a1b8d4aa29d8b35b5e347ed70bdb7e5fcbfe62b475ae95b7e553f93bc398d6a74041217b37f98f08bf52deb94c73f8dbc1b0082784ef0e60041143391093e57a0104f50daf51033d1fa146fd24138d3b0877426f745375d04ae8470cda52412d34904112dce8a639d0e95976aeb215c3d075a6b457170fa0c2b1dad098aa0959764f08ad85c5597f930b⟩
private def x228 : Box := ⟨(70,⟨[16381,131071,216967,1994623],[2,1,1],19342814728481217295629147,85,1994624⟩),unpack2331 99 0x8e624224af548b1473a08a849d4307a9bf0996d8bab16d3bf0feb6c57e9685f5b9172457c311e079db7c38c04100413e1400209fd07f41fd07c3ffc03d64f1595ee9b38a623726163f80b50c6311a9689f5675ecea7fcc00826ba7ac9ff5b3d89b0ee8f035d04f93c2265819ef5aca8311a68082797d7af311a323ac8ff41fd0008200827d2f0104010401048959399870041004100413a139fa02080209e89adae9eb28edc2fafcbd7b162ca80820082752fe597a8decf7c19e8f5c2ecdf98a5fc1ff1e5b7617afe5b1cca77ca1d38ea39deb9d67c9d0104c796d672a8dbd0bb75d2fca16baecee664488091e48809e84371e5e964724404⟩
private def x229 : Box := ⟨(71,⟨[37,733,15583,16381,131071,294911],[1,1],618971135622192065826801099,90,294912⟩),unpack2331 104 0x2756a75b30b5804139d3a48fcd861b0f850436e6e1f310ffe03f3f0104010401048ec8b255193c67434f5942391e6144f39a678782df845bfc09b3d190c68e48f6260e709bf84de1a0f07478663a6231b8ca1d78683e116fc282ab09d7f0d02fd06b157c341fd07f16ff41fd043f3fe9b8d889c8d3ce11e1c5ef36ffdec1f8b746236b77a30fc0fe61b2de4491b9d346fe1c389c9a2b0f16c3f82df386c1988dc8631b8da2a1f9410fa087c5beb284b51b39245733f6fe3fa7c1718a70f1f3f6bd0f6de1f81f481a0f85078683c3411f2b1c8d2530d04a438b750a61a094c316ca438b6521c5bfd07f16ff41eb11afe5d7bfafbaebf745d7c5ea5fb45fa2b6de8abb5d877ad3e1cc32a39831e5d7ea77940cc4795de503318ae2fcb3117672d456⟩
private def x230 : Box := ⟨(68,⟨[37,733,393143,524287,1994623,4194271],[2,1],324518554660911312497417434660707,109,4194272⟩),unpack2331 126 0xe5a044f1932a22d8c8637508c889c9ad4e2f993f91bff00fb748087d47419600862efcafdf72fcfe60e6ade9d3ad7f08904d7a50fe506a3d7d0e7b7a6642b4317b7cb5e02081fa0010401046218d92b53a266cedd7ab9ff6fd01040fd07adfb5df642aa02080209eb9fb14cff903fce1fdebd7a5bd11ccf0041171e61240104fe800413f016ff16fe02df0a501045abdb00209d7965d22bb7ae7af3d77ff450785955aca32b6c85bfaf0020802098d95dfe01fad51c0208ce41171580413f016ebe56b2bafaf7fee9ff74587e50008a796587e62b2fb10104f96aebeefe1d007ce83fa0c4d3aebe3c341f590104eb55ff55faf2e912b256b1b8d0aa3727724fb26a40bbfbf5e82808257713f0dbff0e838716f0e2df965bff41fd072218d5958f8455785d1e61a09b8de114ad44e2f513838ba771f9b6fb05b1472cee3c985e1d07098863755f5ecfdc8a1⟩
private def x231 : Box := ⟨(68,⟨[37,16381,131071,562943,1048573,1994623],[2,1],649037143050416266993797342381921,110,1994624⟩),unpack2331 172 0x46256b6362d6c328d439fd07ce989f0f21f0ef218bedb0104f6029fe88cd4311a61ac8a008270e2f0259dd391a6bb256723cf850793140fe187f0e2413c316c565ed6affeb935f9afcd7dfc4ec3af8507c283e141fd07f168082008270ffe05253f1b8d92aafa59850104ed56bf0b90a02091e5deb41e8d4c839c2dbec95dba63a0209da58be15d0104c3cc612998c745fa8bf81747e07fe45f33b7ad1a07f0d078d77fcafd9cafc3a0e12941c8bcc2f0e60f468c9b1399a61ca21fe74c87ff031219f0e79ffc48270f21f0ef218bedb0104f9e987b87c8de1f1218bfc790c0104f6094e5be42d229f818ff033fc316fe421f22f98e659ad1d411a767188d50659fc07bfe24100413f810f371bc22a8ca14519895037bc03ef2532d7c213bf845b1f9081e1948df0c5bf60940fc74d7fd41ecea0eb46a3b84a43f0d078d77fcafd9caf86522de1d07094a0ba091a5a0cb3c8b4248d50649c3299b1fc316f5a0dc6a840cfe84cfeb3fc5a7a36b42e7dfe59c394cc378716f0ca0b6ce308c4f19428dd0c097412296ede194cc2de1d062452c54394cc2df1b8c8632c9fa90c63719824247b142ac8fcfdf2f7fb45b23b56bb145d0c6988dcc491f1dd7e5ebe394bf94bf59e3917c795413c2ebb3a26faa7fcafe0dbd417fd8fd17f419e8cc506e363ea27ea197a11666daad05d56e64facb13ba2d6e7437194f8d657⟩
private def x232 : Box := ⟨(67,⟨[37,15583,16381,131071,1048573,18014167],[2,1],162259286045112278366998766994729,108,18014168⟩),unpack2331 113 0x371b92226234c443d19319a7a6b48e79c23c3cc76d35fb0db9f45b87b6f85d1f8174139b6d343faeffd97f70ef219c3c8ffa0f6e83ff501140fcc7f41cdbccaded94def4d6dfca6ec84354fe7a3756371a28fcb671b8d11246873448ee9d188d89c7a347a3c3406e364b38c464e849f819fe1cfec8ae5ffe0215a3a99813e141fc0e2412233cb22bedc807136758c3b6fb6857413cc9bc51e593f4db3c8e7369bc7c1cc36e6861b79f47087de453f2053f8129e6db4d3fe07c48a2fe6c1f0edc4ef84f0104fa66e9b61bfa74fb747fe7b073e70de4323cc1c81f0bc8670e0008279bd0ded0e6fee6df336867edbc399bb21db9481f4d790cfcd346f0aa43e1ff6709491a1d411732e901dc32a8879ffe1cd5d66dba248cb31077278c8464321e7aebef340433af3e0ba09d73bd76dea3b1fe45fe832708a15453ba9b5ddd7b75976ded42c5f542d63a8e2f51d3d2464b474fac9d64e474d64589b117f98f90457⟩
private def x233 : Box := ⟨(65,⟨[37,15583,1048573,2251771,18874367,33548287,67108351],[1],44601491049057434462618536932980732814616737,146,67108352⟩),unpack2331 128 0x77129c913b863a27354f4c88efa3ecab09dc7c75fbe1a00104d765e1c3f90c3f843f0c5b74e968823cf2f71245584eeafc7586ff0c5a0209fc5bc3bc8624c36da7ca3f7c3c6f0f8904c7740fc393010401045fb7124ff20379c30ebeb3bfe2dfe2de1f1209f21c6f3b61e3fcc31be1e24126233a696811eb96740209fd07387fe1d07e607f85b7e18da7e3010cd373fffa0ede96d8be85f5f3fecbf265fa0b5f3415f4be1a0fe2dfe2d67cb0e4b80208020802098d79ccd35f641208f2b6741f81f687f862413f016808277d4743e1c3e2d677c03fbef219e18b7dad8abe34fb72d0b5bddfbe03404121f16f7a63301040104010401040104fa962b00827634ca195f766b8466040104c699e833cd63acc3f16808200822f6c807af878be1d7c3f6bd808233aeb30104fe2d0104ff8904c796e02090cf916bf38aedf51db808243f3f87d043e2df565c7a1e821f16c3e2d⟩
private def x234 : Box := ⟨(68,⟨[37,15583,16381,131071,1048573,2251771],[2,1],20282411881553475116042566972677,105,2251772⟩),unpack2331 197 0x39cc6506233194d3bd61f959abf06914fe83f8b7cbdb4cf95e1ff705c6f609b597f0a000abe984b03ed23987b0aff6dfa66df06dfe6086154c7e9ad229f06dfe036fb53660e1aa544dc65990923d134c479dc5311a7a5991de5d8493d7bfc76880827f41c36df8683ca32f0f83e1c5bf2187f087e18b6bcb4d0104fdb7e0e8f07434f74008669b96dfcc2ee05abe36fe832619491010401040104b35e8ee2969c0413acd635f70104ea4c3cb687cc43e821f410fa0644586334311b972424404103f41fe6dffc1ff3dd132270dd7affcc7f31fcc7f41fd04f46e563216008200820082008200820082008264ad625722dc256b457320e70e638731c3a0fe6223308bfcc625645988c256456e412b2bdd392229073e0f239e1d89ff790c87cda3f07914fcc10fb70c7e15493fca6ffe9b67914fb53663fe60dbcc7f9a9bcc7e1de453e99b7fa60fe53301f4db3c867e9b61b887a32cc4e658035327a308b0e6787a321324c46e7244fe2d01040fc5bff13ff8ffe1cc3fc16ffe1bfc6010c0104988c96e4eabdd3232228c762e95fd3dd8bd79b8c6232c25d14af597603fd0d565d8bff41fd0008200827b52afe4041393c65938743cfe80041004100413d5f65fc808200820082008200823a44d64cdd04ec4cd2d0e9f3a1670e838741c38b699de3e1a0e1c5bfd008e8b248d621bfa0371bc911762188d5ac4cc04100410c4674e48882c5f43f7dd77c7b45f542cca19addebb7ed5d91ae2fdae3fa0aba64e2988d513a7⟩
private def x235 : Box := ⟨(70,⟨[37,15583,16381,131071,524287,562943],[2,1],2535305028968526794339259460779,102,562944⟩),unpack2331 110 0x42cbd623c5b231799073e6a93616e5280827369cd1e62e3a2bb92ea290f3a05bb158e1e6299d192e849f571c0229cf82a0df29301a23c33e9af219fa68debba7da5996ec5321ed3870cf25a56dd2078fa8e10dc6750cf698b7b4e2df617dedd20637d2071209d1165623c00a806ae3b57f917e1ff0e823e562345baacedead5d7cebf05e37215ad1b4a430fda35f5adfe60041004323a9be12b82770bc3290cc6d2987feab1d6bd5fcd371c3db7d3741cd373e1fc3f6ca601f5ebf570af6940ffea1227eaf0cfb4a421fab920a5bd4c9fdaab94868329845ac8f2c93b23e590afdf1c777ab21df1ceff314b3238e9919d246e84b218cca39d4232a88cc91d7ef8a57f62fff1f2ff297d2045b0b1b8cce311994516e8aab6754bd85b3bf612ccb4c5ba32212d7b0a58f6981d6258fde31f6fafc3351bb235efafe1951e5d1919167f2f7f2f7⟩
private def x236 : Box := ⟨(67,⟨[16381,524287,786431,867871,1994623,4194271],[2,1],340282408734416243071993591720839489489,129,4194272⟩),unpack2331 129 0x15aa398913aa357ec1ffec18e1edbfdb6930d46bbc3f0d475d175e85b6163d6234afa5d7b3ebdb88e140fbc864a06dd6e25733dfc21ff16d9ea5ec5b027247d7bebf21fa08f2d84b386d2280209e1adba72640991609d51acbfae268020802080208020802080209fd07a16a5e02080209fd00082008256eac480041385f03808200820082008200820082787fd79850104c795589d50b55fe01ec5c760209f0a0c793320df08b7c341fb2ff67c79895e3cb1fd5eff41e3cc45188cc5b1c56fca0be1c29fd0a74b43a759073d4cf6c3b6fc37bb14edc19fb6f0f16f30ffc52dcfdf81ffc3a0c73167af77af62fc7964787790cfb061fe84fd5fe2bedfc3411e62bf78741c3a0fe817b1b3ebd74aba58270387e67fe7faf21c3fef219f0e2413aca191d87ca1e18b70f90f11650c0c3e2d8ac84e614bd85bdc3164e5afb878b765776eb30bb57b17af79ebcc2d672ed5df35f90104⟩
private def x237 : Box := ⟨(68,⟨[37,733,16381,131071,786431,1048573,1994623],[2,1],664614369987946637388847351655553981,120,1994624⟩),unpack2331 111 0x573a2ccc83b8626234faac468ce12165ad1f29635e7efb145aee0bf0a0e1cde171fd96cfb3d9d0b2576742c7c2ef7fa7f85ccf7f57ece5a117672d0ad59c242c8a6090b75231e5abebdf8d6e02090f6d80827dd567be3d65e2b0ecee7b3a157e4f42f6ade5c7657dec8a95d77df15878e52cf46311a396d6ce852b1cc5578e52e247295748e629562d1db00229fb6f9ffe010cc3c5bd77f4264ba5ba5599e8abe1fec8f67c312dd89b8c6237648547ae671fd059cb2cf8598b97f3b66b49fec1cc9edf2127e3cfd00827f05e433fc11be619a9dfef7e1bc86076f90fe433ff03cb56e6422fe5a507b4d059f257d20506dcda400d9dc22fc283f971f4802d6778418d6e57234fd0b1db4a618dca610fb397bc467295c8b74294623409e591d453290c5b94c389048ec962edd429850750a7016c76bef290c5b8f97bca61c4824775bdd6123a1d08c88594b0917⟩
private def x238 : Box := ⟨(70,⟨[37,733,15583,16381,131071,524287,786431],[2,1],2596153660229429825270907195010719,112,786432⟩),unpack2331 107 0xcc9d12a3a130f4674ec8ec85b988f147b75aefb75f7f85b7fd075df873fc39db7cc38e1f31f86f43e823d557b073ff1cc5b10e7a000aae91cc591d90b9d433d4afa2a5e98b2ffe85ffc95faba7f8b7f01680827f337f7e98b32867f9fff9f5e3e141cf6b49f0f99fcf09fc3bc867da5e4300432d3e67ff16d98e58fda507b4d02dc9d099452b59c994339f6693e1f9003f3f3076c6c669e8b1651abb0c58666bd1db16a311ba2d62742a3b7a400e3f907f425fc3ca0fe45fa4016fe02dd638acaca3a713867175b1d3f8675dd12c2334604b3bda99d157694c21ea3b3ca61a013c9663aac8464328e6c51b1b04516362d1c5f1dbd65cccf5964e65fe58cd41b8d93ac2dc9231b8ca3e801a9d211b8d93bb2c25321d62cedeca8deca5a2f654767fc988d0c74e5741cff5fd7ceb8bffdff3162cfac7bf517fa16ff741⟩
private def x239 : Box := ⟨(71,⟨[37,733,15583,16381,131071,524287],[2,1,1],9903552861838215273574822947,94,524288⟩),unpack2331 101 0xe6561220155762be04ec8b2fa146b79c470dc6741191c9d0b3e780eced4391a6bb6399a08b7ba823c5fa0020802098eb307fabf93962ced87e2d010401040104010401040104010ccdd603e7d010fa1d7d560209fa280413f41c3f3c8670fc3787cf219e1f0d67ce1a767188d5111e1e24138716eb472f6c0413f00d9adcbd808200827e02ddb9b4e65b5943a64f15e18b62cf2c75521cc3aa61c86b76158cf290c5b94c22d94c316e1e2d5b3aafaf7a8f598fd505ec5327fa16febc58b42deb2e66c00d50baceabae91d7084598195835c2de60adcc4aa18bfdf58f163f255756d7f3863878bc021987481eacab0252ccedc3fffce1e81955a5c3d07f028395919fea2f0b7a6c7a8bf689e44b33c1d18b273bc884e2f0bb2784744a2e39d167⟩
private def x240 : Box := ⟨(72,⟨[37,733,15583,16381,131071],[2,1,1],18889564039997587721181,75,131072⟩),unpack2331 135 0x19ea523c5ac57a00aa19caf5e4c4324e904900a756d79de920802191547f523f5615072be350fcc7aa6bebabc95f9d5dd803f31df98f29ac3c0db57ceafd4e17c5d74218a7468af3971bf637fe98ea4704d77a75c37eaf4fa10db3d0b6ad0ce5e1cb3213de647a406ac2f291647cbade118ae80aa58671af1cba87cdf8a61a8f0b6e1f1faf1e750fe5a6c85b917b34e93fb4d266195a14bd02564583dd6fff7bfb0b4f9da683966571a6f8b565123aa8e13ade130d7aeebca431e9bd063a9de3917ca6dbfeb4266d85cb08a829d022acca299b94db5445758ae1e81685d65865746d85dad8e9bd0533962f5616b23d1a190ec33cef1e2d6859762748cf5c9e596a829feb5f7aeb778731c4dfff1d2d637577ebaedde537fe9be835d77d5dbf57b7991eb8e5ea1f8c3edbfe7ed398fe63a897f4fbc9ea81bf57a40eae657ad456ebf1a6fd9b0d4e280fcd06baef6a5d772c45cb6c7ab4e3d5bad15e2c33a8b⟩
private def x241 : Box := ⟨(73,⟨[37,487,16381,26387],[1,1],18015102831057309,55,26388⟩),unpack2331 103 0xceef50a62390994324a672d4045004503e2482786603ed7e4b55d84404eaa572d1914cb3ac85d7b00a8dc6cc51d76c51de11d566b66ea438a2159e48d7dd6d37bc020994c2f00827330abfa6ef008257f7ae3aa8082008200827264650104ca61fd8a3d3d503e7f54879415487940cec51729850792cc8ed87a0e1d043e830f418a675e1c6052a906d15eebf45535bd08be1cc2c8ce5958316c264dc2f75f0bb6ff318af5b350ec32b85bd145ad84c2eb411cda6e8f4ce8e513546d29209ad4d7ebda798c2e93846419d55ac3c4904879cc476378efa70ab5d66be8cd7ee80f3b48a26fcd0f353314af7c3f69b6f0edbc3e350e7c3ff8507c2821e8936241ad3c228effcc7cbe67961f41ec6fd1f5cee14b⟩
private def x242 : Box := ⟨(75,⟨[37,487,733,8191],[2,1,1],2252110669396569,52,8192⟩),unpack2331 109 0x12a10cb002a50c37191092b2e423c5e9a17c82390ec9419f53de92181cf6be052412bc8f4ca3f6904b006afa8239f311033509e0e526e1ced71d47aea3d2ccbb5933d30a640805533068298f218a7c96ab8ed6ff31c0eda1f310f98f06dd8aeb096e31198fda8c827077f2750f6df838ac041004303fcb7c3ff8507c283fa00104f3214a02090b7645e1f19062b393de9dee8bd8bd78f302fac5fa81f3ff9ed6883144edbfcc7714ac2fa5ea07c8b7277145565c8a191679505217b4f0f31ec4b656a759d8bb6760b6556b0b2a28608a16aa0a69b6dfbd56b3b37abbd599961f4167bb6ca97f45d5bd1dae8a04f48950845807561632148e988a79313dfdd6cfa6fdb31613caa08e91cb220244e67a57c823951d7751d9f2742de9a67642ec85db8a4774597d2993204⟩
private def x243 : Box := ⟨(73,⟨[487,3547,8191,11743],[2,1],1152930223078029423,61,11744⟩),unpack2331 151 0x14ca2227556b0f6bdd1afcbd7c2db0d8783a3c3418f94c73f98b3a88191e623026413ef087cc6a8249dd75d761dfe63f98e15914f0cc07e2e8600826a36a3cb58afa6b0b5e1b5d19022e06ea3e9d6f4be5b0fa051df5a8f75c3cc43e600411772c04303ed7aedd504d396a6782e68010401048aad59d48849e19884f012b4314d19060082008261190208be60ebb5bf2fe4af27c3300208a3d53248e5aa22751d7f2fe48082434c04aea65802080208022802081f6a02080209e0dbc1b7946c04100411d396d2faf96641cfeffe7fe3e0dbff003c3d07cc28109f1ae45162a0a7b44ebd4ffa0e5cbaf8b3d19772786151f152f5d35e66b91f385076e127f807f807c99c320e7d4cedf0ffe1fd476ae17cae1e8387400208991f17e140bfc577bf0ba3985b75ccd1ea18a2ee6b0ec03d8008243e30fb6c043387328ee6c72dd8e5edd6a7aa2a6395eb061cb6ed5daf5df2676d7b370f3fd7d2f752addacf5147⟩
private def x244 : Box := ⟨(71,⟨[367,3547,8191,93497,131071],[2],302234543783985815287029,79,131072⟩),unpack2331 109 0x1a67291a7533757853eb229b4e66f6da72a348ac036a4ef76e5a63f03a98d37cff116f2522cf0b48e07db69bedb0104d26c151da737914ed38b7b6d3969d8b94493b4e6219ca6ba9e34b0f68b22802081f2bc19e708010c0104f42bbed331da730232395909353372d31e1b52368a7f90f9b68643d43393a4dc66424e3982311a70db7cf4ec1b4785cc469fd007cff0fcc3fd4bfc3400209e1a0fe800413da5b7ed337e85b1fe83fa00104f969ffe5a7f5a109978741672d5fb4a012ce5bfb4d07866349b57433ee8db99a73375dd71219c978a8da4d823a4c3194b4f1d37feb3176bec8aabed39f896423118adda7341da7341116e857f0cc7aeef87e5056608baf151bd3b6b7067a8b98c33753c801da932787bc8626fde4300413db9693fe07527f862d89d08d7ad3e7a8b32ade85f0f9a0f22a32dbfed650574e116513ff31fa5c6474e62a30fa0⟩
private def x245 : Box := ⟨(73,⟨[367,3547,8191,15583],[2,1],1152954415327257783,61,15584⟩),unpack2331 120 0xdc651910cd2b433add72b4390f98e174071535d0ce9ac0041036f98f99b61d1837b0f40b188cce8b20e6c2a37818c329de45369edc0ca69b814df3f9ed0ade3cabebf0fd37790c29a6e86a3a5f5e3aca8bea3d75e122c74248653c48614e9bc8a6ff9f3e1c7f0bd1dd85e3bda61acbcc883f36ed287da43646bbd80827b4c5bed316f1d6207e07cff70d9ec703f9fff0891cfcdd81c3f0439fd81c35f87fc1b7cf051e9137f67947bfb48b5913a322ab94a6e2df4d8b7f8b714ce12af5f5d3f4d790c873c3eb2b28ed65867bbacb0ce0f68530f14cf77da14c3f53c08696c7b570151bb79e79a036376e71e18b1b8dcafab7457d9e8cb746446233a827db6c8bbb23e184c4234a68a58a7d6453986db281edba6fc8fe13024f980ed4d0c011401040f6c0155369219ca6a5822b22f5e26cd9be396b876bc723fa4825346db099e91322a7ac5a3d7edab431d15832ce8baab747187e45bc25b5baca3afdb7ffeb2ed5116675a116667ab25eb4337e44b7a7547⟩
private def x246 : Box := ⟨(75,⟨[367,487,3547],[2,1],4398991283457,43,3548⟩),unpack2331 214 0x2dc8c8d174c4f2a6439cc45004100410041004139d067390ce092180209e69419f9df6d53114e6609a591f9d0273a04aea3ba2e44324e5b086590d24303d843e6045d8532cf0b6d37e66d9206ad5bab0c478bb2587a3319a34f35337f054687f876dfc23f0e36fea4380f8461f6d808678683b14e9ad290e62bcc35ca05b6bcef34dffa6f41281e83da10ba6f916d37c5bfcc572d936a4ccd3daf769ff1f9309a785b7e19b8e6081df4bffa0ed7debbeb4045004100412bf5010c0104010c0104aeddeb280825779e1e71ff8d8381fca0f87ff06dfe0180827f31fd024b4db6d3e7fb4ffe485a8f469f481ff84b795ed398ed3a0da798da7a0b22baea5205b568a2f8731e7b5f36db79ed7cd1e92181e6d6df36b6f97fb5672a11a005403542e4422ce3908d00433f9862d5ca63969db7576124a8e608eb0d4e547ca19db6d242859e513f4908b751cb4fe34ed9bc69ff621232e1e829306d1e484480209c398010c010cf036ab7d51d7503e4dd639db164edbe8ff96de8f5b3afe5b2db3147f3ffe65ebf3927cd988cca860f97ffff535e756566daeadd75617ad974cd0c5398241934321d4a0ceaefeb008a8dda6e11dac2ca37e46db152f988a68c493990645981d022ed0cb3da3fa0922e37aa3fa482771ba6d24300433d6a020802180209e920985441cf4904da53013be72629a4825a6920969a4827390c0f36dac3490c0f336cdbc9d027a58273204d648fe9982264190a61190e68c833d1e99f4add06419ce81398827310ce53104⟩
private def x247 : Box := ⟨(71,⟨[887,8191,11743,15583,24571],[2],75559511588293269623979,77,24572⟩),unpack2331 359 0x3385949117e5334f05c0cf09bff5808643b6fba02181fa01170a858b62ba889674e532c877407e3a3e6a030ec092ba1802180209c2dc98cd3ac4fc2e8f06df98bb7af7ebee03ffaf7b8992baca2962de5db85eb86dba97f452be155f2fc730e2df5bb3d14560104c3cc2e3afdfcaafb4c60218d3e7ff597d6787a9cffea97f2141ccc1d823a407461b069cf37ead3f941787731fcc2f27c235fe36e10dfd4f7e4c045f2387e63bddaedd0fcd1d307b877cb96e1ba3e6db5d3c3cc69bcc00825796eb2fc331acbae4f28d48d191dbb0f98e1c60209d6c469fb48a008270e387d02ef6124ea8dd7a2ac669ebac04103f30b62bb1ece4bfe117d6e0209f4d4188bccf47e99e453eb81b4fdbc865a7fffb6fcda7ffe5df8d4a0218bef3f0a0eca8efe1c0f0f31b790ff8798fe2dae38a1fa00104011cfe83f8b7eb2c5dec57339d72ccd98912cc8ec439dfb8741c39a0d7eff6155fa14bfc5bfc5b1cc5ab8e597f8b404135f88b3955c794be18b7c316808e70e30104afe191ef10104afce1cfff577f036ae82576eaefd58bb9bd69b30a5d733b7b5ebd839cc7aa5940e164529bcad0e008207e8385807e639ed4fd0f37ec39de0fbf61fffdb7e078f0ed229c38ff016f0e1f3863f3b04a61e6dbda1e66871c691c6853f627d4f03f36c93b403b71a7d1469bde430a537ade1b78fdf907ee55381fb69b48079ed0ff6c387fdb0e3870f23e9bfc3f3b13f0f09e129a1d37790c0104f84fe9b8b7343d31c4137ac8a7306de6a1cf90b49272d3c7da6db87b6f0ed439fea0ff85a02096853bf6d3b6ff69140f9dbffe8369e836b429fea149cffef229fc5b0f870a4e1e9038fb4298c0433f6d87ce30114fe07f0f8b62a306debc1d4f327d2064fe06a67fb4c5b87bc86769c5bcf4cda9081f1a727ed3790c87de433e7683e0e61e764ef9a6a0e1cc0fb4ff879c8fda07824e8706c6cdda93a02a36dccfdb151b813e148a993f68524c04330f790c0f6f27f86f249fa8901e433d2349ff693c3f790c69f3b4fe1e5e4339e1b1f0f6f0fff00ff85e433ce10fe116f86f219fd4481cfe91a647ed3cc3fc48634f9f6e7c3f224336c3f31fe1c4827a44d3d379e87b4cf010c4df87c4d9bd3366e3464f31907390b2d229e4336cfd01b1bb71fbea438f449e6d327cf6901e1ef21802181e7a1e5a72785261e1ef218530e879b4cfc3c5bd2607fb4c0fb48b78a8dc08fea072f7f41cc6c6ec04e18a8dcdbebcdd40e3e0a70a487fde453ed21a6fa40fe900ffb4a108a8de6c7fa481fed30fd385a30120ccd90d33cbf87c7914c6c60dbc3f98d8dda16ffd40f07be6d3e7c3e24313736fe3fa4c39fda5248fda624136c8460cde0de44cf1544e8b19e4422dd81ab26474aa599d12b9d32432bbf6412283f366c1e6daad946c761b79bf⟩
private def x248 : Box := ⟨(70,⟨[367,887,15583,16381,49141],[2],9444974457976420354911,74,49142⟩),unpack2331 158 0x335a148b19d591aadd83d198cc4969f35a7bf7f90104ebdac1fa1fc4db90f93b701d6f11ff8624317c67d32dfe7a67320e7d70bf7faef87d02e7fe02180209c695fb5c2fe7a92232b2751d74c0413e52fd562f8d79d07e4fc906db900fde4321f3434fba5faf55d95cbff8fe1410f37c68bffebf767ab2a3fd000827aca2ade66453890b2f4f9ba81cd0f9593f89bb6fe26ed3f08f207c27ff790ce537a799051c7a3316651484a7410fa029ec3529bcbf07ef228539a1d8ff9c09f0e4ffbc867c41e433fa811cfc312080219fc5a1ff63f84a70f3c04330f30706c6cdb796a4886f6d3c7540f341fcc794ec1790c8a8d4de6d1ee6483a344335d37c48a2a69bce691c3e241031518a6d8df8d153f38b8d01b18a6d1b498c23da454c3cfd378914ca7521e7e9cc9a93b7f6f137e785276241a3053f8448a79f0c7f3f09b04f69e7a5bfc3c48e07e2df879cffc27413e1f13052a984546e74c48314fd35247cc9b49cff1378914171b90d4f42a1b229bf337a460a7e18924f81c9068c14fe11209e1f06ffc0890cea79c246d3fcc0413241bd30e73e1cf13a49fe13209f0f934181ff1fc39c68600827fa920cff0990c0104c906f4e1c9b04ff9b4d7e18914fc39cfd4f30cd067490f3419ed3e68300413e6e1c4c7e1890cfcd87131a99bc0cfa4da19fb4e7b1fe1e1fb79b03fce6db4ec3e5e433876e46e905c68f40d5bee8a654ffe22338bfe43⟩
private def x249 : Box := ⟨(74,⟨[367,487,887,6143,8191],[2],18450652071023223687,65,8192⟩),unpack2331 123 0x2b756b7258a6a863431d12a1a7ad6f982e8263e2f1a60fb0efabd75e77f4fee8f03da3c3b6fe1fff31fcc76277f9800ab5d96c9062a1bde8a153f4df5c25ff4bfddff5b62aa458c3d192d5734ed54c729be6f70e8044e9eb20e07e5a4521cdb9bc31fedbe1594617557fbc3f4158b0b58b2faf962faab3b5280826be787310bcb439d685390e6ff70d861ce63c0edb0f3c0f219b5b51dcb0bbcea9cec1226fbd69b7351e7b63151a1f2786a0e8df99af1a2a668d8d9180a8c536f9a6ff200413c68a9e37ee81b1936de6c6ce3b79cdffefaff7fb6f97fdfedac5baa638e90c5531c371b27445bfb37e97fbb9e8ce90cf87c9d8a6bf4645424fa91a79ecc1a7ce3f0d000d5febf9e31b1bb739ab7c6cbfdb7fffdb07b0f40920d997410c469b8dc22b827c9c4560e6c4cc218b02418746f97033d3a4e37d05c6241928d9deb74c64dbf27d3662c5f5d7d764d2956988d574f0e9b985edda6f98⟩
private def x250 : Box := ⟨(74,⟨[37,367,4603,5843],[1],281578199490561,49,5844⟩),unpack2331 148 0x1d148659c9bad0a61da4730ed239f3bf7b066d261de4338d39b6f8fc2c386d22949866a4c369f69f93ff609ea9f813ff8b7870fd20a86c0a49068cd8368a573b50e553bb50e69b9b494def229c151abe4140fdb1219281f6cd6ffc39cc906fec16ff3d200931cf54049c906cb653ded376d865387c05685352516d4394987fa4a6ef008a26ffe1a4e6a4a6ed27ccd31ca1f49843f984f54171a1e40d3787d86c6f05f8330f9791494873c0412a90f27ca709fa6e900fefda63c9ff09e515385e4334de1855308e52b819d35d1e9b1808607ffe039e154f3fd429c0e9bbc8607a8538de6effdd580d8deca535cd7033f4fec3ee81519539e682904e0cfac925795a1cfb6069f29faa86008607e8380ad8a34fb48a70546e10137e4ff682d010cfef219fc22410127b7f0f6af86008a008207ffe21bc1a9f7b49ffbf6df369c3f035c0ce7b08774721ffc06c35ad0a791ad8a34e7cd86b22986c30f401f8e1e768e6d97f8339b6aeb35a529b614dcc236f9be5a1550703d64539bcad8a70b0fda452921ffb34fc87fa7f9fffaef37abc095df5e8119ebfa7f3fff2f85b546efc9d80a6dbcb0eac22f6da6d24121746f4d4904⟩
private def x251 : Box := ⟨(73,⟨[367,487,4603,6143,7103],[],9225532724001940211,64,7104⟩),unpack2331 108 0xe5cd58bf235eaebc7fb6cffe67f53e67ad78780efc1eed2290e77ec3b6c04103e77e0c87c5bb066ee8731df86c60cddb64e921c9f86f219fdfda7e1ff80b40546ede63dea7218f07649e96f871219ff1209f8d38f73da7cfb79e3d87bc8670e71bb7373a1c1279aadf8d36f9f0d4e637481fcfb4fe7b769f06ede82a3781c8824f8f769f83dfc22413f84482769f9cffc8448614f0f9ca7342d21b7a66e687bf73efd0f99207cfe34fc6fedbf3b70d3339e3f4cddc563a36cbde1b185c6e474eca077914ea140e0735e6d87937f3707bfe28939e60ec1ff802dfc1e433fb7006fe1c890cf2a1b36c1c9c04a6fd9a61fe448645c60fb739d53f81cf29c3cfa6e18750a7c8e9137e7ebf34dff224329bfc890cfe1cffb48914fe6f46837ff4d9a4d82765e3f91cfea79c0e1de4339d4cc1f1ebf5fac8a70ad0a6dcec1261bf5a7d0008626ffff08fd3ca6dfe1f369bdd1c4de6ebba52b9b⟩
private def x252 : Box := ⟨(72,⟨[37,487,4603,6143,8191,8807],[],9446049587619193254359,74,8808⟩),unpack2331 106 0x999f9ac729a38aff8c546ede6866fb15ec19bb7e879b50e008207f82de1c7f0a00e76e4e1cdb81ce193f30df833f8b7cec1f4cb660e76d0171bd2bbdeb7914d373bc8a5a75537c1429d4a6d0d25364d37e186939fb796987b6a53992ca81151bf24536938f760fcd1c19fc247f511cd86920d98a8609c04f137bc8a1487ccd3c879f0f9fe7cffc03f22a353761e4dfc7b0fe448261ef2181dab68730753e4d6de6d39b9f0ef219e1f06f6d2616fc3f91219cfc39c3fd6fffdff16f9d371219c1d1b6d3730de0d8ca998a465b879b4da29fb50e6dcf8d207c0b4f3adedcec1207bf73ec9a794e1930fc5b2987d1a6d3db7a40db61f6d87b791fe423e1c7e9178300413fe253e1fe5cdb7d2ba19e76b069cf8e930fe9b1dfa9a3c7fbd7aad0a45c6dbab629e2efc9927fea9c5ed1940ac8a6502c36f171a6fb6e9bffe5031fb26e3fc58d37db7b26f989c6231bd332a8eb4fecbff13599b⟩
private def x253 : Box := ⟨(72,⟨[37,487,4603,6143,8191,11743],[1],37785270912028677092973,76,11744⟩),unpack2331 156 0x102274eb21a063b50e737bbdf4acdbc363737b681f90bc8a753c84f0ff3121853e1e74dfcf30104f53c879e921f9f69fcfda78904fcbff1fcc3863bdcdeef75c7aa7b3c0546aa75be4ceebab63acb92ce75c87fc45ba90c6641c5a34c5fe43fecea8543f41fd07f41fcc00827c0ed35931d3edcde66efc75e73f82a32edf1f53f314fcd89ccbaf57ef56914a6e6dbf57aa02080209cafb13fc13b8982dec1fc5b029b66ef219e80536cda1eda87d787eb8fd61aa118ded4759443fbbfefffddffcadd1159093162eb76f15873ad0a07e7fc399b29f8f51373d0d6a248233d522c68a9cd866940c57a6edbdfb6f37824146d9937d37bc31ff415b148d3b26db71376d14de6133b8d6f03b6c3373b6f7c85fbb07cfec3d070e30104edc5cf171bc0db4398b2619c530f40b5330ae1e838741fd0547d7d3798d37a0b3bbad539ffaa73ffb2317670f98b61f3c4827f41f27e48a8de9b6b819d4e6c125a77ed9a73c3b4f6d87cdb1aa61cff4a61992d6775e3d5ff9fff3fff9fff27a67679f8e1f1e1e1f968d5feffdffbfe50f9b51fac3b6876dfe572d922ce394d8e30f0c0a460301b0bc09d4c126d62ee116d4d67ffd5f93377f98⟩
private def x254 : Box := ⟨(73,⟨[367,487,4603,7103,8191],[1],36903632691990831321,66,8192⟩),unpack2331 120 0x3ca3ad295ad0a533395a14e15b14c0a5b73d861e8038b0fd08eac06c6ed9bb7b86d229d48731ed69ce7f915183013738a8dcf34ede7f39be9043d48727e93684fed399ff09e53d343a6e6c03d87ddfd3f9ff8c8bca639c9689ac699adf847e9fffaead1ade1548b03f311d5b096526c1ff0930d02e656c483d390cd9e2e37a014db3e9b9ff5fc5bc39e0209d9a73c7b6e921e70f87f219be62e360536f9ca6d872387c4822c3a33ddbdd396aedafccf29c3790c94da18187bc8a76241b307a72ddb307d2fc39c38ffd410e7a1f86d438020802080209873b53804130e7b5c30e6d229c398fe13c04138730d6d33d57171a1b61c5c6c3687c38b7ad3c374f648aef0f16d8a3e67db4e2dda78b769e2da4c341e18b7edbedb998cbfd07dd03636a739b326f74536dffadc257fcff9e16dc2dbee80f136b2c7ad62efe97f244e6644c1e9aaf0232bdd760edb1a77e5f52e04e59be5bbd76e4e515604⟩
private def x255 : Box := ⟨(77,⟨[37,367,487],[2,1,1],137662258941,38,488⟩),unpack2331 252 0x25a0cc9172c64780157519122dd3434a9882434914c29219caa066f90db7a662826391873a4124e1b5ee448829567a6a6408b320401040d22482008261490ce619b0da7419a90a70263b7a8a8dca5827cd870ba398a8c1996677d3cc413a8c492a624958db17e9e7609dd6be0524116e65141213904f28d988de5f0c9cc3304f2c88e2299825611c06a65198e0155e46429d990e067229cc8300433ea61ed71330ce6219e8fcc8139c822d938cc523330cf4c833e52c1346419b17a40eaea311485320cf23304f231046283204c2322404a978c452b72bd3a615eb1d423c5b108b3c331b734b0c869219c873622fb5bd4c168703f341a4836a4c1b45460f97b49c1e4721f3a82df2d3b50da79ffde430a7843f074722a360a12d1f2bc6bbfaf8ebcd91abd4777db9cdb5f3d9b7c90893f811fa7f9ffd0dfddf93fb5e4f2f0e1b5e16df46ff6bfb5fdae18af55ba06ff8bfa9fd2e264e47b156b92a9ee69b6bd324826b9de9209531045f208e02d55e75d177a6a391d323af5ca28e195ecee86fa47594727b159d5a12388a3bd3628422c642e462c06aba16a4580f5188d0ba2319a045413572bbf43da4530f1fedbf39b6c34de339bc5ffbd5c2f13964c3f6b2f95f847fdeaa66fa2e82595a8bf0fffa05c2705a6fa00104f556561d0c4655a8ca7537d5e3558b29d7ea9d0b611745836f41b2cc5d5704f43988e5bd0555e824827973991c91fa172298e7544d732a720da3aaef96ef4dcc79476acba2c10caeeace8c8a6e175de1cc7a29dfe623aaee394b62e8bac85df0647245046545ea30ba020a78fe4dc7ae591ffc26f89b82486718a906dd1aeb0f9885dbb814e61985ca638c8f01d1c64437a11db68675abd78a6fcc619b920dfc3a36d241b99b43253836c090654361b3787a29acb37456bc5c6e443f88bb157e443f598bb927f221a0f7cc33086fa2bd7c886616e8adacc2e1664796d609064198e310cf4904⟩
private def x256 : Box := ⟨(70,⟨[61,733,1151,6143,56767,131071,262111],[],158456688483836478667484581751,98,262112⟩),unpack2331 138 0x8a8dc0ec23d927e06f219fc83c967fd032dfd921ffbf3c27c3f9e0104fc0f69f9bd3879ec73ce1fe6dbf009ff790c87dbc8904f03c693e2bb4f7ef836c3f1f8663f0790c0fcf0104b4f6ded3f03fdb7fe47f06de53807f06d87f23010c010cfe836fc8212d1bd337df5a4ec0d4381a4840082769bf7d17e0d2280209f80602181f9bb4e63f8461fa054866988dc7a24f0da3010c0104efcc9ec73e17be0dbfc03afcfefdb74de70ebf89cd3f1ffde92a9e64d54ea36290aca253e603f4db387f4df1e83f78924e93b03d127c38fe7866403a4de0104f6993fd77f83c8e7f400219ff1209fc2241004303f43da727fe0787e2d54c334c46e45967c27fe98ffce99c3bf99458e7e007f2abf89c53b74c7d379f12181fc8b6bc5c6e5bda7e7ff74a4fcfd373869aa9e8537ce6da2c903fcfafd159be087fc04b7ebd247e02dfe18e4837c0a8691e7834f856e4d7c3d6ffc102a1b878d868c14f386c879e07a6ff05bf0f39920dfc85bfcf00f6298565b94fcc1cf4dd9c91fd0636f8e8c9c21f31687242366da62363e90361fda707fe0f229fe00b43d243⟩
private def x257 : Box := ⟨(68,⟨[733,1151,6143,56767,131071,499711,524287,1048447],[],2722262328928838045433302129447997430499,132,1048448⟩),unpack2331 114 0x749c228b36781c4867f908a2cf3180d920c11c09fec92dc387cf6c3cfc33735f83c8e7e01fe01ff01bfda923433e1c4867e1a63f87369f9a1e9e1e8b1cf36e01e6dbd3f007bf698924862a37807e01f90e6ed6fe62a3436fae930260209da73fe0db69ffe1a4ffc3e2433e439bb4e0276f9f4699931e06dcfd4c337d1f052d3ef239b4f3b13f0f10f8798fb4f3b1ff0f06ed3e761b49edcc9db4f790ced3ced8ffde43387b1f1d1bcde01aa7903faa7901bf81e1fe1e0219b7f2f7c1b7f380b76fe431f0fcc4862a76703229bee6da6bebc9afe11219fc39ff8dfe1cc36ff24781f321f5cf3fc39cc3fe73f9e1cfd05c60fb71fe31a6da5bed3c3df03e2453c6c6ed9826853e6030733819f8148904f151bcd826c33d261cff8448a008224fc31f80a8db700ff00f5cf698c7fda815b9f493da47da7a407fd239b7c07b37ede63c39e06a43e602d3f8d3c3e3c8626fefd00867c2f229e6f0287cde071ff437f16fcb4db1ec18363731bc3bc8614f803e9bf6c7febb010c0e7c3f2d3b7cfe2cd336d96⟩
private def x258 : Box := ⟨(72,⟨[61,733,1151,6143,8191,56767],[],37779450885454098342761,76,56768⟩),unpack2331 111 0xad241a0fdccb6e6f4580157c85a4539699bb49ff80874909ff0e1fcf83c860b8dcfe80d3cea077a149b6f7b4cc2a30d8db780fd6893de8b3cb4cdb73dc546e05f053a485f053f87f80b7a48498086079b5443e127fe43fc16ed36f2062a37214ed2612602181f3a1f093fe803fc16f9699bb13e1e303e406c6cdd9a7cb4e4f0f16e1ef2182e3721b6d3d9a24e6e5b9a82a306fd049a98afb449b0afed147b4e5ef697eff20209da24daf7b4e461f539fc126a71f68931fb4c61f6d940fffdbc0bc8a7a4546e43b458e00d5a4f04b7e1890c54d9c871f869ce3ded3ee7ced38c7f85e43137ec0fa8dfc5bac93b423813a40fcfe5a6df3e1da98dcd211b6e0500211b376e5d39e63618846db81748e0cf05460f6107b049d83ded381efe11229ff00687d246f8d8db7ade53fb048a6ff39ffc4827b4fb9ff6ae62e37aed22137f4e668e0cafdb98f86a7c5a47a48448f6974eb7ff510053e018736db50e7b7211c2e80f6e66f36dc61e0e8c546db811fa9c0c7d2063f698c0413cdb731cc46cdb7368⟩
private def x259 : Box := ⟨(72,⟨[733,1951,3547,6143,8191],[2],590358073060994308569,70,8192⟩),unpack2331 154 0x32742d522c675548d3fa5be198f564ac181fa00104cd5cd96c53b4381186e8f219bcdb61c15e1da473e1ffc23f85043e63f0e4d0f6914edc3ff87fe2f1fc5c354cddab7b7736923339d16c7247558d17a3adf836ff20a360f2ad67cae9764a78cc641cd914ebc3fe1b79ff8a2ff202dfe405b87a0c3e502fb0967c1b7f4aff31fb6d37b6e194ebd7311a7c1b7fcda6fc1e433fcd80fef219f872241004300470041004100413f6dc3e66fae004100413c341fd07862da5b8e3fa00104fe83873fe325097d74bf9b5870e3a30edbf6871f80433f6dfe07808270e83f4ff36fffccdf96df96c6e32ca2a649f4168535ac8e537c5914dab9defdb7fd073198174321e58786629bcac8a7b682d8a7dd14df30cdca2e867a674527994dc2b429f243f2e8266f6d06e1487b6e9bf47f282bfba3e6a3f836c3db7d336fa9d8983f308affce1f47f57e2a150cb37a4de6e84dcdd840b8d5e9081b1953d9b7b4de5a4534de5b7cd7b21c5c6da7cf829ff01ffff406df03e053c61e78f87790ce1de433f016c293d8387f1e43005c6e7d8308a8c53b1e0d96c729afd0c7fa10f8e66f93965f272cfc79ffe4fc9⟩
private def x260 : Box := ⟨(76,⟨[61,733,887],[2,1],275203730709,39,888⟩),unpack2331 212 0xe0c8f144c89033a14e6429cc4500433d2413e76bcc433db9b5e6419cc433f36ba6a48a2a5352c33d245211cba38363603fdea2e5fbb4da453fa0e7b34cda485b7cda71f9b4f4fec39490cdbd0399bf13528321a50678dfe77db73904f2a08e61352833f386c6edccdd6b55d62d5667908931da9162f6a459f59144df8b819e198da6e8ed69c56da736cdac74d78731daf5a371ba150500413e8a0209290e6163aef0e62d3e618ba25f53b5d04fd7404546e47f427335f0f23410f2316c3e83f98f68249e9609f3b551df587cc43e800413ea7ea758a6b6ce77e4c551e18a8fd2096746862f21167613a2a12783601145ea7e59c02090d24121f3301d24303a582660f13033c8248261e0478663cbe9cc461117b4a0260256b5a6d2833c6ff38546dbcab7f3ba18223f82c8a2fb48a00555fc0ca5520dbea75d3c7a32f0ec190e57188e75188a42dc904b2b9934335ac8a5260ba081a9f91f3a9847049ef769cd51422cd66f45c14eb691ca4ed08fc2d229f0691cfe63f608ff21980fe04dfd80354e62819ba9cc1cfc0546fcd8fe4546c2f2190d4e6f0fe93b01fda2a7207ca01e53d350fd61fc08f0747f023f0d07c09419fbd7a9f04008a6d3cc0490649dbfa02a379be175be11aff3a1ea66d56c30422a3769a1db7f7febb7b252d361ffff9988ca11433a47d51fd830fb09b1e26025433d66e32862a86752f593506408cf2bd00d58624f2c46e9b4904e628dfa4827c96bc21bfcefa931199c91012a621896e81ba6723f2c67547baf51ceea3b6d4338be6219f1902638c8723340ce6409f1902459de9e6419cc413e3204⟩
private def x261 : Box := ⟨(78,⟨[37,61,367],[2,1,1],17243116623,35,368⟩),unpack2331 168 0x15c64798e59097002a01a80aa03a973284581e6c96281f8b638916b2d0a6ab50f0887cc008607dada64f4b23e7e9647e9f730af9806c6db375da3cdf427197643dd6853efab4fd07e680867f41a8dfeba1a9d5beec35b5878e6f753e5b832930c6149e7f969d01b1a1c4d0cea412c3369490ced2da9b9490ce61610ec3f4f49ba3a40ffa31144c1390c5384b5859896b5c25ebb4ba3da7fed12432536937d2cef69cc7c9fa37e92080219f6a746409d4cf5ec9b96d5d1775c2174dca48272c997a8789219cdb0610e6d08e20c31387465f0cf4eff8b49f780430293c380f2e8d981e7a4dd628eb8798f3146dfa8ff316b1f2da3e6d56f190647c8ecc776ad8e4704a816a84219160355d8320cae320cfa9512110919abd63d7a8f2bd769ae80eeddeb179bde18ff7ec3bf717c69bf1c3dbf8a8ca90ed3fb6fda187da6490c0eec35e30f07407e4dae8faf9a6cc5744b894db44a76ac8f218a433abac7535d011def56e5e3ae529f45a85d1d5f229bfd7473b23a8808b32863256045be4314c3b56686fbcbfcb5e6418c8998233437ded98a6608228320c62c8cc116e46a090e88cc53b310cf30c41159bd2dc2d6cf2d7846866a9c5f0486790b79a6cc32a9e36599e1b6553c6de0524129827a404118e88447⟩
private def x262 : Box := ⟨(74,⟨[23,383,443,1151,1951,8191],[],18447307133641649069,65,8192⟩),unpack2331 103 0x1c1cdd9a873c04836c5e3360a71e9981b070546fc093e6a70f4b87530f09fe0f229da743eafbfbc86073c5464293c00da781fd075cb48e787ff5cbdf8130e7d6c04103f93f60fca1f6e457f06914fe07ffe01ff08b7c2dbfe04ff0f0ff85a78e6093938dedb99f053c3c791cfa9029f5fa7c9bf790ce26f6d6c3ea7dcd37f8914a6f9ed6fff890ccdf6d355b89bedb8636343c3f9b4f03df9aa00d87f3c8614fa3e9bef2181fc9fb07e72dc6c6879238a8dec123da7c3c1f9ffc5a1e938904f5c543c3151be2a73db8a8d029cfcf534dcf0d2639fed3cffe24330fcf3fc3ce1ede468168d241b6e64ec6c6e6e2a277c0a3c867a62a37602923ea794d23da7c3df3c39ffc48a7c38904fc39904fb4f4702780a86db7b67d036271b1bdb7f5e1bc8e7490bc8a769c3dbb4e37c3790cf4d2611efa9c224338790fcfa07b48f0cf0fe430c546f3e98feb9790ce62a356dc70271bb66980d9ec6c6f36e7b151be01e18a8ddb991db49003da61a58dc060366db96⟩
private def x263 : Box := ⟨(76,⟨[23,61,383,443,1151],[],70415556869849,47,1152⟩),unpack2331 101 0x18f968724836c15b1ca6f21d1a6f2e8261da4b29137656c5462819bea14065f991b1b4dfed2d1bcc990fe4632fd66c355009067c14f836fce6c03fb4a4df68dbf28c3d30461e80a78664ef86cf649ca86d4f100c846f0e4603c16453b4b6fd83ff9202081c8a8dec4f340525b433cda7ff078c0433da5b7fc690e2a3140fa47984f043920dc607b67a1efc0219cfb26fe87e9c9e83f41d983635347d65fdb70fa054e2dd31f4dee3ebc404122a314089e87f51378b4fff013fcafd0b8c4837503a1ef2195fc3fb781ebcedfd70f23e1e7f6de1fc022987a0c3c5bc36df0e63f0c7fde010cfe2df836c3b690a4a46fe0cb79d6890045004103f26f0a48a70490c0f9b0f99bc35914e1747edbf847f2c3e47f13ce65f04d78b4280157dd1f80c3989060ae067cc23ee8fb791fc1b61151bdb8860906ef45e04⟩
private def x264 : Box := ⟨(71,⟨[61,1471,1531,16381,127583,131071],[],9671429156401630651643341,84,131072⟩),unpack2331 105 0xd4ca41a4723e53f07dfbd314691cfe63d314bdf90a1d3736c87f9fa6ef7e0104d78f6af3fdf3571a893c69cdf3334ed4390e6e8e61747cd68530d5bc2e8f0d0439e3e61c7c3fe010486df5ee61c7c3c8fe17bf69140104fc05a2e376c1fb0f91f7685b432bd4defba0219fd05373b51261f2838731c3a0e1d007db7c02418546daa39920d5a8f449a4863da7a8a09068d8dcd69f50fe3f9f0790cff9f05004300413f07924f987e0209f80b7fcc18fe34f7a24e43cd7a1f1ff1fedbfc05b878c3ffe1e787e1e1edc9c1fe0646307d349f5c9be87fa487f081f493fe1790c02a1bb7942bef219cf0a743ea5f833d3da5a63a379ad1f4534df8f659f1b18030fd00082008200824a605a30a8cfc39fb48a43ea47f697bf6a0f81c5468fed2f7e83a6f50a74df533dfc5a1cfbc867202a3769fe00a8ddb96⟩
private def x265 : Box := ⟨(71,⟨[61,443,1471,16381,131071,195967],[2],38685822435719091839931093,86,195968⟩),unpack2331 115 0x6413a75a4e02dacce44bf56717eb8facb3988dc9c8f1664b8dda763cf6ca0afd3ca694fd336ff34c1f7dd43cff5e5b01dfd044e13a0104fc507e283f141c8e9c28e69e53f0104fe05bfc0b7b079bccf3f9c3fed918c1c27f3d2053fa55026f85063b563db14fe9027ff16c3db653c23a6fbc02099b9f647aa43e5e43015337e1f94db03f4dce7f4dcf2d5fdf0b304f2b5487941862de9f0f4062346e898ce5236d241b92096ec967b8acb259df98b098efe62d82bb7e41f69d06bf115f5d3ec2e3b49381ed33c3f3c39ed87af463b6aa4fea1f43e1f65b0fc9fe909fed1e453f681ff6837eda4cb438b8db07c871b1b2de7690390f0381dba700826daa4e30521fa5b87db1c3f8f7cc1ea47067dba48e0cfed22433fcda4e0243cc746cc343fc48643ce2a363f9ed32390fc8e07cdc8010466b2eb3f70bdaf63ee35ef78a5bb215ccad5ed65167bbc3c5bd7a1f750316e6f75031a2452dd09b8c22d74aab85263f3119909e309557cda622ded3a0⟩
private def x266 : Box := ⟨(73,⟨[61,443,1471,1531,16381],[2],2305884063170053719,62,16382⟩),unpack2331 109 0x75ca479f5914a4a6e62929b6dda7d8ff163e61b6fcda18e1cf7b87ffed239ca41a453f6914f0cca03f9fe9b34906e3e8e7d24ff21d07e0f449f1b181001040104fe2dfb7a41f833e1c16f4db6c253de4503fb2dec0b14cda01aa2de07ce0b6380157289a19e9219ce99b767170500453d13f5c7f3fc0219f08b7ee8f808fc8730af0db61ff311ae9ac8f596e929bffd54d2d122a88bb0c0ec6b97f3b6d27c3ce073869dfe50fb45fcb4a0f69a0dbd200b6b2e122c7432aafa2b8ed2984394e116fd5e23d5b80d51b19086171b241fc33fbc8a7494d790cd96da66f48241b8cc6c6d948299b18630530fa5bfe2433f866413fe2433f0f264103ff387f1209f17cd70fe7ff1219fc22433b7e9e4274130ff387f1219fc22433ce1db341987f247f0e6020818a8d54138379227b1e3cc9fa5afad4045004103fffbf4f836f5d7881c51eb6f873f⟩
private def x267 : Box := ⟨(69,⟨[1471,1531,28351,31231,131071,524287,1048447],[2],332307353719027123599806356567133907,119,1048448⟩),unpack2331 157 0x30bf7a13c667188d46e33b0e2d9159eabe60955bb7ae671ea25e1ffdbe9f2dd433d3fa173f2d3da1f369ed1acec9d0389d0cc974751cafb1e88faedffc3ff0790cfe112090f51812b91d413f8b7f8b790fb2159747db5b0b99abe7b5a7ce1e7c8e70fce1f8d8f57dfe34c3d8336931b6577dfb4c5baeefbda78904f42d92c7624ebd72345bb146afbfe1e7ff6d230d4e1faf477c21fc2180826de10fe116fc22d0104d456ef47e51732c62dd6aff487316d7bd765d733603fe73dbf0e7e7d73ffd8086008247ac77e07f3e8ffec7e07f3e8ffec323a8dccde01fe02df69e07ed3c0dd3e8aabe769da37b4f22de769e2413b4e2dd745607ebb0cf68693986ad92ba2543a4e24135d158a371bcc311a2ee09d0cf22c6fae8d607d770cf6814f986895dc15029f8904ae8d628f46e8371ac4319dc13ee99f23a72d46f562ddc770c4b5d093be81fe1790cfc237ec6cff87fc3fefc75d66acfc0ff83c8a00827f0890487c5b0fe078d74a0f9fcf987dadfe1f22453e10fe1f130b3a74265d8338716f862c77aeb88e07f3e61fe241216d7306628fccf247a2237e1e1e1e2dfe2db35d01e5376fce1f3f3da1e7ab2dc3108359e84b0de18b7c31435e8fbe537e24129bf8904899133195613a2ceb0cef7b439a92361fc4823323a76ad2c64988dc333eba21b0e8b916197b1599d7b8ef094f1209094f8904⟩
private def x268 : Box := ⟨(72,⟨[1471,1531,8191,28351,31231],[2],37779368520807854736723,76,31232⟩),unpack2331 136 0x3ef5acc2e59909238c46a3719987163d1abccc39f07eede57413cec21e5b732ab077c2f7da47fa0eb77eefcba8f6df87fcb4f68769f34169fd39f0533753a5bf53a27f087a4f603fb4f807dbe0d9d5c4779a9d21e1fc0fb4f21a6fe49e1f9f5fcffbf7edbe1cc0209fa610c02a85fd57ef4ce272daabec751d5d919175248ec5ddf15603fc21ede143c30c3e7270f9b9b4248366cf7c38f23802080209f870687cf1ef843e619bdadff872249004100413f0e730104fe1c4c75e2fd71eeb35ee0fca6ed9fe26ed2418f5ca6edf9c3e7e7b43ccdd5a17ac58a94f016ec539b80db31f33eb30b08ea190f8b7f016ac2774528c9ba70cb7baef1d6e67d8ec1a129c5bf80b6ceac07a9e4da0e14d7b5eb5fbafa3587cbc098d0b73a56f3a6de89ef587f31d0c464ca39f35fd878c0413e6a3c3b6c3f18082547c563bed5ef1e43c387c5bf541f541f9463ebc4e1f790ce43d6ff4528f6ac3efebf78a8f32fc77afeda453f26b6f9f4f2290fbc867360f43cfb24e87e4ffc05a1e0a310663bb7672a66⟩
private def x269 : Box := ⟨(68,⟨[1471,48991,56701,499711,524287,1048447],[2],2596150160658511319347328872156347,112,1048448⟩),unpack2331 106 0x7b625e23239590b190bec8ff90fd0797612487b6f872fdfd07f790cf84f0104f2e3b7e7fff9010401040fd06bd6124f9e1c72eaf70abfd4c97d550104f8507d4cb3ebcb0c0209f80b6bb975dd8a6fa0e7529b2174b642ed8e7580503e7d37c5bf2d5f5bac76587d075e5733023296735bf43db7fd043db799503dea6f8ff2ed9b9ed1c75319a432bccc495679fbfdc3ffaf7c69bff010cfe803edb0e7ff79d7f40209fde430043004122bed6afef8e5e8fe5afe3cbdf0fd075cfd73f3acca3f161f410cf2bf65359a5359baefd77faa17f35c1f0fe3e53d13d37bc8a7f790c87f1209878fcfbc0219fc5bfde430253ffd78bd7afaf9dbea6607aeb0bd79faa0⟩
private def x270 : Box := ⟨(71,⟨[61,1471,8191,48991,56701],[2],4722392593868007145743,73,56702⟩),unpack2331 122 0x32bca658a3e512c0fce8e5130e9b37876b424775f44ea11c0412bb530fc691c8ca42f57aa0209fd006a9e6626ce520f8395f0fe9d3fdd37e1fbd33ff8010c01044df93e1b6ff903fc33fe1fd37d380433f0c4820729d80f4de01f80053e01863a33397b8b8d017ba6f1a4517f3f07e010ce1b6fc3c5b010cfe63f0b6fce10fd4c6061b8cb261945002aed6a57e58d6f6bde1fa05a159caf846427eff4002080209caefd0ec30f310f8e9be839aff50fbdfd0140f9f4df16d8272550c010cf569faa0bebd7faa0c3cc1b8d1ba20ec3e36fe023e516cfde99b73aa2509d1637184ec8e4b2b2741fcd229e515ef4d9bca28fd35b60229fe2021802089bf25386c3ee8f4cdbf961f2616422fdb945fd647cefa6cc25bcc962b5331f3382ff41f59d64fd85dff59ea4edc859ff90e6312c45c4b15dd11e8d13bb721e830f310f98⟩
private def x271 : Box := ⟨(70,⟨[61,1471,8191,28351,48991,73727,131071],[],2535306201438720689174735372509,102,131072⟩),unpack2331 97 0xa8dc4402749f08b24fc31219e1bc8676e1e0de69c3180c4836651c09b4c906d45b54b4f151b1ed3c73d12484654171bc9f493d44c53ff4c52d2280209cc5464ca8a3a629d9e4900413d4a6f10ff807da743fe07ff409bfc7f3f1c3db602080209d2607fb4cfa6fe1ff81ff94000433f8b59ea2629faf6d34387e7ffc42bfdff0ca579f4df3ff9fcc38b7a4a681ced3403151a5363ff51370ff4903fed27ff790cd37fd008600827fb5a629de452a94c5327829a6bd8e008607f6435ee239f381fc3e24336e68727a4dedd3bfbc867878904db95fa2df9378052bc394d367e9bcffe2de0e8d4ca9cc86d0a2a630e5152354e98a5e0104da2a7bf0c5c61d1a38fe52af2291d1a5151660022e34a2a4f0d53284f94d37d73a6febfc9ff0869bf3ffe1ff83c8679f9823c13a6e7ff16f1294c07d4d9ff170f83a36a82e325b⟩
private def x272 : Box := ⟨(67,⟨[61,1471,1531,56701,73727,131071,1048447,1048573],[],21267667779661242180019262712671811079,125,1048574⟩),unpack2331 120 0x1b4171b8e8b24f295b45127b4c3e769c7b9fd807bfb6601ee6dcd6943e1cc4867f801873e9b687848366b4eaca9d37372697fc1b4dfa5b9fd24e300dfe1120802081f50a7cf9fa89bce1d27cff69e70fe2433f6e6491639f840dfc312281fea73876cde5c3f0870ff3669cffe6cd131ca6b68a24e91361e6f51356e460a2f6fc9a950de07e91c081f99fe19ffc5be6d3a5bfdb91639fde473f016ff089040ff03ff8914fe11209fe13209fc22433ff0131fd3a91f9c0780453f8b7fe2413fbc867f08904c3fcc3f98d54d36ce0f426ff25abe62a347027f4d7fc025bf90c8fec087f90cd867fb06387fdce1f0fdf5cf6e7c07a1f82a321e1fc1fe6d10fc3e69fe5a01f0f55bf9b4c7f86a01e6db48fe19fcb43ff6e5a55bc0ed1b1a3d87cbe0a008a0082008279f7d14fe2d010ce1f12089b9ed1b1b6ff0ea66b6fa4c60a79ed23d87e8dc3fa98fda79fcf699b04fd26dffb4f3fed298054ff24653c247326fe5bf0fc482731519534e1da14cffa6bc8643e1f1b1953ca40b8dca56dcc15394f9f1654cda6c8814dbe46da6e7910fe2433f0c48a7e11bfc298⟩
private def x273 : Box := ⟨(70,⟨[61,1471,1531,8191,56701,73727,131071],[],158457077384762626015380273619,98,131072⟩),unpack2331 119 0x3637885c6ec87b4171b8e43f295b3d12769ffcda7261fbc86073e9cd3784835a7d1a5534df3e97f81d37d0e1fe0c041004103d4299fcfa89a7c3499ff693ffbc867ed489dfa0f68538fd35b70fffaa791e2e3652b63c153299fc595335340814db81b69b9810fbc867f790cf9c23784a5e4536b4171bf0f41836314f61eebe630500413f0f3e07a7151bcf87791cfe2de1cfff8904f0e379c0a8c9be9ce1ed4f373f493b73fb4f39f3f0e7c0edfce1f3790cff84ff0790cf9e037b7f1a7c5aa9ae62e341629edcf8a9e9626e440a668f23a6dbb91dbe2e38336f21dc03a99461fd25341fda2a78ff1288f29e134f0299b8a77e689f90e4fe10c3cf03c87983e1de43399b686800d8c6a3722e364dade05430a8c5e35504e4d0055920da852314582dfe6683a363a3453f1a2a40f0d4281fe551661e171b814ec3cb2a66c0a6305309b9f1449c3f9fc389140104fc34c7d0fcc3fb7980827d0fce1fc48a7f21e7f0e98f03fcd373f379e1f6f3ff9e7f862433f853184dcfa71c0929b74d91a6e7c8fc31219fc3898e0b8de9b6e7054cdf9cf94db0e7d373f3f987cc3fdb9ffe48fe1cffc2701384837b0d8c2e32c7⟩
private def x274 : Box := ⟨(72,⟨[61,1471,1531,8191,56701],[2],147577780841622317163,68,56702⟩),unpack2331 191 0x311970a659f6b4382a30d8dc4a97ea4e9fbeafb4fa3fabd852150cde19e1116f50546094589fd126a5331ec7349d13fd07b4f8fe6f407e5a49fe5a40ffb1219fad9c3f969c7f6b4f21f0f790c0e933fda67ff7ff344ca6d879ec3c3e66c3529df3b427f9c3c3c0fe6d4153e68fd8a619e1b14f03e26f9e0104ed69f13f9d1329b4361e0536f03877914ff88730ed3cc352b1e1ccdea40fcb493e1cfffd808600827e5a5a553ce8f9487790ce6654868526a69980769f13fd1329b781f8787ccdea40ff9b493f9b900f0ede01fb056d53e8fd8a783c8606c53e65beab229c2b229b4f3a3d3a1ee8010cc361e1bdfd06db4f47e751f21ef008661e30104e7b2fe1d85c6cdf1835120055edc2e32e8a70ba032961e9b31c2b229aa0149bdb17180a7f74dffedc2666c14e1b48e7877fc19cffc19c3f8b8d807e0cfc10f56d87e67ec1918dc62d876f1fe71fedb0fc54607c91a75b3a6be11afa96fb4cdea8ebeb2ff9c7516b7453158af97d46c5ebed78082537d07137c5bfd000823396d2a02080208020985d9785dbfd4e28c3ea72007a493fb4a1f3b43f0f790c29874171d561f941deb8f330affa3af151b8a9fde16dfea0143fd25301fc5bb3a36ff7fc4eb17f6797f151b9dbebe17914f481790c0f7a96730fbd4dbff691eff1bcfb4c702009f538c8e04f0de433f5016e73f496073ff94aff68b6a9f5ce7c54fac7b168ee3ebc56c72f7916c7210af15c79048aefc824507211b34410d66767e37184311aa8f9e01f8c0388b222066ce5aae06e1ed37fcdae8cf4de894ef9c3f⟩
private def x275 : Box := ⟨(74,⟨[61,443,1471,1531,8191],[2],1153012414469562909,61,8192⟩),unpack2331 142 0xb32a148d002ac75299a00d543196154b00aafdead12786914e529a873494d98a69b8c0433e60fdda703ea1010c87cc73a89b8fb4da873fa04dfa0010c0f37651b3449b3fea798b819d69e92a23e529fbd37fe69b8e1efdfd026f9ff89106b1c03abf2eba629cc07ec7f4fdd314d07edb0f2a82e37fd9e0afd7bfd721923a3118dd0b7e36dfc2c07ff9388e728a88a7ea80317187468e0fc52fad6730331e60fa6914ed36df3b4549b9da67f36ed05c65bf54ff5711d4b4abdf81147569feb8e62a361068c46ba63b40846add80fa9e81f57c1f53ccc7a6604b1f100fc27971b876c0957c161f83371c847f83b01ea5ff143151b137cacc66233a72f0f2d449358531cf107e49d687b4fd16d275006d682e37e1efa898a63de929b16380219f9fcf8a8c1e79fe11bcf69b87b4e37a4a6f9fb4fcca07f61bea4a603dd253735ce6b4ee1da78de9137e7db35226e58127c79f0353b38fcec051cd58438c61a9f7b49c5efdb7da7cf219e528f29d36f21929ec9a9d4df30137b79000453f016ff08904f14af33ac7cf00fe201fc1da3fc1d83cd8e66fe564f8adc6bf6db8f9ff1e36c736d66df3f⟩
private def x276 : Box := ⟨(69,⟨[23,8191,8783,12241,56701],[],295153803621880623803,69,56702⟩),unpack2331 190 0x2a1bb655d24fe5a24d48797ea4fd01b87349828d261ffc234df9fe930c7b4f37bb4e83e0564503f41cc2110e100209edcccbe28d3e6cb629c38ba09f07ef84ddb87f7e05d1c3c7ef83f7c26f87ff08fdb02969f9d1cf6cca3879b5b7ce1b36fc171a1b7f79822b639a90e6d228036366fcf639a40db7b4ffdfb04da40ef239c3ff481cf010cfe3b4f6ded3e500f5399a1cffd26023f6d3cbf7a9ca6a1c0104e903370e63873fda7c5a3ff36f8737c55c0ce61cdf36ad8a7a48a704904f0747e02e827dd01f36a8f806a1cfc56924d2071f6988fe140935038af69c3512769b48a7c9f68c00433ec38731c3ff0fa3fe037067f7e43e917937e7fb689367f769c7da7ff0da4736da6c3fcc30d529038e9bc4653d469137c769e6f9ea07f08a8db733f6c546e040f3a8054373ded304fe10ffe790c4df9e0208042366dbd22b69f691cb4ea716853a407426f609bf31e901f9373e34df6d80867c283da63fb4a0b4151b9b63fa81c93284835a76c84fcdd809067d144dfe13fc0980827f16f137cc363422a379ec7293b49ba9d201fb4f0f87fd36dd87aa61f2724f813ff369f790c87cdd24043fda727fc381f1a46c6db356f151b6e04783a3ea7023e9031fb4c7f694093c63b4f9d1b5a0d8d9b8a7e8a2b6281ed5a14fac8e34d4f2b629b4f30010cf06db4e1fbf6d879cdc3db60209d4e05d1a40dfb69f360a7c1b61edbfa0ed311e1db7f0fc0546edcfe93dab81969dd01f98ca70c74dfbff6eb069f5d1c8a8db2c70d4e6dbe7a816dc151271f28d31f4db6c3edb69fa0⟩
private def x277 : Box := ⟨(70,⟨[23,8191,8783,12241,28351],[],147579504532264643753,68,28352⟩),unpack2331 114 0x30bbad00abea35f5d7fcfd49ab48a07539c3d26af6d3c61f8d37e7f8a8dc71b433f81b7e9d4f800da7e13e90316862a36de3f0626fcd0feebfcc0d3f2c8a008670e603edb87cfe02181fd37a7473536251faaf4846aca1b050236359b0afe0d23969d4f348e769defdb7fd073b4c087493ff8b553494da19b14b4ef073df8a43a8c3b6e9369fe93806deda4abd8e769c5be6d3030d24ffb4b4edcb4e786dcf3ca43ec9d4dfc42922a3600fb4ea7a7fa4a3f6e929a5a7da452d3a9e8c3ea78029b6d33f89b6f3d503ce06a1487438d3151b080a8dadb746d3536746149c5e4507460482a3627c5c6b4d4f13d52929f4532969fd0749861e924d37e1fda5e432d3ceb7b651a60073e4ca43d6f0f790ca4ed21d534947e52d3790cdbd253334a1c0ea0d8d606d3e630d9a44e5d04e45d16f5c8da6c8de0fc6922a3120d16e0cb4fadbe92a4fb4e4fea72007969df45004500413f8b7fe277e0f219fc06f86dc27fc5bfa9c03fe60a3d3352150c89065bfab68d27242a8⟩
private def x278 : Box := ⟨(72,⟨[23,443,6121,8191,8783],[],1153099738783142149,61,8784⟩),unpack2331 100 0x335c5a14e31682d0e7e02d1673072adc3cc61da492921b6ff40ecd438a9e6bfa9bf3fbe1ffa9c06092d36169d5b0dbe15f51205b69036ded3747e980860082524398ea4398f481b7321fc3fed3cec4ffa0fc09f1b18303a40c0f07400827f7d54e5140693b47ed397be1187f4e28ea439cc7d261d8fda150d9bc038a8db413bfbc8a7f20873f4968c0b7f592469f8c3c1d186e8fba3c26da7e0407db7e0e80104e1747f401f3b7fa9cc108a4d2c3369490ce6d332e825766ad8a75c5a14f807eea7d6c1cfda473b4f3fda7a0ed3bc866de1e8824d4d457b4edbdad3ca8b449db27e75213fe116f86f219e18b749a8c349cf0e933fda787fa4807cf982669b3811ce0c3503ae065275c0cda6e8db69e7fd6dc8da6ce63d9a108de0e8c5201563ba38830fbe811d587ada6⟩
private def x279 : Box := ⟨(68,⟨[12241,16381,28351,44893],[2],590309743127380719039,70,44894⟩),unpack2331 113 0xee10c92348249e60b2280209fb48a00867f410f9b4deabd6b9dea5a87b6d6a75a89243e365c2cc1c398fe63d4c77ea522ce5fac041004103f1fcfffabd40410041004100413da270a48256688a5845414c572992476950b17bbcb595812d3e3ff2093ba3cedbcb16da6dbf98da1e2b7ae9bf0a0f8502e3d6be5b5c9aeeebf1d79afb808272d1fdaeb0e7985bb5b7652a0a6a7d08f8d153cd0202a314ed3f4986c4ff03f9f05bdb69f0087f03e3c60d3dd01fb1fab6e9bdb61ca6d1fa6e7f5ad63eb0526adbe5a66f6021151b6f0fe90303da767e0c0104f569c575657e58c8f69c60218022802080209b52077a1efc02180209c8751b6903021f2602180209c86dd6ff2cea3e58ab7a985b1448c7874186db2213caa19d957bfc8d262a3466⟩
private def x280 : Box := ⟨(71,⟨[23,61,443,12241,16381],[2],288266608290252717,59,16382⟩),unpack2331 195 0x30b7948d35c8449e108922ab5af4f8731eaf5d74e3ab4fcab75a8118aa29fa183c331fcc7f31a863bfcc57a7ac95f21127cd705004100433954868381a5867d6452d3cb6d9a7cff1d3075387f008a769b6fd2409fda4fe6f3d8f5ed393ff0790c0ff0ffe68069387eeefded87c6de6f26ff6be1089002afc8239ed4b429c2e80f9c7e18fa6f2806c6e6e76fe482a3760c61d4f327da905c6081e9bc790cf21c354cc907460c0a694f63ca7c0fd8a66e196e237b3aec546edccc6233a33de1c9e905d04d9f4b2b25af0b6b29141385b714a459e9419e375dd1ce1691486a7c7ee1cbf7d336fc30f9c31c3e63010cfe2de93608fc31f384a5503f1b729ec11e9bcc7f06d87e813c6671a22572cf8d6f1db7e34c7d37b6c0cd295b28fb77af8f59feb9b348630887cb48a7530e3f693b07f48a9cc11fac53ff0b6e538460209fe2c546c6510e84522cff5fcdb7fffc1a453db0bc3637ec087f85e453fbefd33c867fc4c37e13ca780e8c85270ccfa39fe8a81f5f0a0d379b9f5f03810fa0f307e73e1ec4ff016ff41b4f36d3d0ea7c02a1beb69f3fda7c9ff83c8607cf67f0cfeea09f087fceecd17ed807f7443f3ffe58bf27c26ff3028f8dbd08a639fb04c27252b827db78663e1ffa48626f89809f56b7b1299278594c93e9f5b053e9fbf39bedf0f482a34746da4831ebfe3f387fdd7eefecbfcc3ff5eb6c550cfba21ffedfa6ff80a0c46ba52b027af0551bc62325714fc06df90ffc331f90ffe629bf90fff98⟩
private def x281 : Box := ⟨(75,⟨[23,61,443,3061],[2],4400483122197,43,3062⟩),unpack2331 125 0x2c5bd6a68d52853bb6b428c80f16c92bf58086786638248670dad79680826bc56eb961c2e8e161e1980ef692487611f15861ba004121ddfbaad0a70ab404103b77780433e1410ed807d61e0e8f06dc08fff951ebba35e6dffa48a76cc09619c12453d4db5e3309bf33026067b491cf812853d2833d24303f26c6c6e655e0c8a8ddb810d3f1d01ea78da18536b4e3c293361490cf3066fe0b60fad9339d10c538590d402a5b913148b006a5162d7672d7c908628cf90c53245218a6185a14f9a6a1ca417183b4d490da453915195213d37f2b6149ed1f68a9c8fea140fc353ce7f3a90cf824fb1fda2a787f489b3fda6187b0fc847dd01f9ff58eab1f5f398335625f0c7fe9d1f35ffe1bf9ba6c4b3bd3f56a27989eaca06f8436f988faca0d785e9f22860eb72a867629bf0136279dfe63119c5f5b5b2a3af0273bc09de165417431972cac28be72e375a3f48fae707bb55675d87b98⟩
private def x282 : Box := ⟨(77,⟨[23,61,383,443],[2],550599488991,40,444⟩),unpack2331 140 0x192a86595a48a7a48a61c490c49d8b829f5914da6db35a7137dd1b4f41879802a1bb36cad491ed402ab1d1220a75657a01aa1a4867b6a50a6ab5f340a8dced9bf34a0c481a4865a7cb429ca256fa74720a9080e51705004100433f2b8181f98ebb6b94a0cd7337cb037e5f4af46dd3a98c112a26f263a6eca60e3ebf9defdb7f6843fda7fdbfc3fab226aad89b4df30e8223d19105133ab55da09e45890892b490c0104af1a23a5234eaa18e00862f9d5deda6da9619e370d24136281daf03b6c68d7c331f7d3fd078663ccfa7fa0d51fd0151986dc1247cdbb48e1cf68fb0ae822e5a3d75ced754c3bcc61491401140104fe6127d408fba369a46de36360fdf06dc3ed1fe9db97bf80dbf9bc00ca6d2e80f080f36df36ae0670e30f84749f7bf6d86922e356f517ae09219e60dbfbaf0e63fb6fa4827ced7e76ba811dfe63d09660d7d788ceebe45b95053d75f135fa7b014fc6dfb6f87f88c537f60ff74676d5890ed3a091b6b8460b2c48eb290e62b82c0aa⟩
private def x283 : Box := ⟨(74,⟨[37,383,487,3307,8191],[1],144130189669798179,58,8192⟩),unpack2331 146 0x165d1533cf75b14aeb429afafc1645004103f41cd76fc6c6f732a5efa66914fa66ded49830087c5a1151bd8a07ad87b2e6ae144b38945a14f6ea67ea4e9fbee8fe6369f23e6d33602a379c1386a79bc1a4dfb0edbe9ba0fc698fe0741c8a8d0c1fa4e89f69c9808a7cb4fe9bcfb07ced336d3cfe6d3983aa36d7d7d587b7b1c546f361d19b833872dbf4ea4382e33f866d39427da716fe98f4dfbc8673b61ff5ff5d6452516c34ccaa5e01b1a483551b433e99a453e99b7e9cc935f41ec937a521a8c1274384834546d32128bffa65d371ae899b1a5b1785be52346784422c5cd1f29861847e680825753c0aa250673d39932f067cdc08e092095a11261490cfe63a17adec2c2b93c38f873fd876cbe9d764e14904c3cc7b61ae1ba022a372a9325bb8641c87954a080a8dcd5038729418798fa9fd3f94fc3d68521aa2e067d336c353241bc9db4f410f6171a6fb0ed8b8cbe09c07465d04f3222a8262161aa08e7a08e0086079daf4516852d3986c1a9ca46149b6fdb4e623d26a3ed3ffb4db7f216d94c36dd379b6fb26f3680fb5e92830546ede08e15914e17472d3fe1d4f2a3ab6c55ea114b045a3224f701b5e09209f27f98⟩
private def x284 : Box := ⟨(76,⟨[37,383,487,827],[1],4400371536909,43,828⟩),unpack2331 99 0xf5209e73053412ba82781e52833d2453a64a140f61f9df02486752fa47878a8c00546ca4358e6934d44986e84deba09879d0503ac8a5375a14fe60041389bb087600209b4f7fba44c3b4b6f8d38c3dd1e0e8a6e6e8ec9b956c12737a4a661b4dd1c86a5b70ad0a7e5a53b2662d8e07eb48e757404303e6e1f2d0a0082008600820738ff4de6d69b4a0cd738a0696194da48279aa30c328dbe0d8df64c07a98713f8d3ff69ca13fa66d94f4c53cda6a3cfb7fc12c339aa89819f9dc2e8a4c2dbb4f6ded3ca8f4914cdaa260a7a50a61490c0fcc61ba2921c769f1f2d3cdf9df7400a8dda53f0f89808015721dac728dfa482755253a5827437407120dcd1fdaf1cd8659b9fef429219c885b7533d7c0f31e4398f4904⟩
private def x285 : Box := ⟨(71,⟨[1103,1531,8191,72073,131071],[2],302233412259673412006277,79,131072⟩),unpack2331 102 0xb42654cb3947d5985605f2da6f37d5f586df937944ba6fa0e1cc72d3b4dc7565bd561ad47d57b96b3cbd43e71879ffc2ebbc398e26db6d4df41fa7fcc2cb860f668fa06f9a64904f4904b3ea7fcc798bd3c2558eaa16d7a123b641c6639594b397afda1ffbf219bcbd80f9cf0f3e60fcbbae1d070e838741c3a0e1d070e8385abca6db87c2ef4df16f37350337247325d6e8dd64270be2e3703b47940b0e9adb0999ba8eebd73be9b41d3741608b78bc8c5bd3fe4283cca2f489b98ea7a229bda4cd4d270ea7c27ed2db010cfcfff4903fda67808607ce6c5460f87f69d007ac8a6934cd239e616914da1498fced2654f2151b4e737f6da4094f669ce3f90c69b9f1e1ffe07cc617abe1f40b0b7551142ddc70d429a087d0617b7⟩
private def x286 : Box := ⟨(73,⟨[1103,1531,8191,36037],[2],1152953764350153903,61,36038⟩),unpack2331 98 0xc8b08659854224eaa1127f30020802195d4d7ebe4cdded7a879cd808279325fc5601f3bc1f7efe830f41b7892433c8568539b06b629094cdc39549b87600208bdf5879cc76aefaa5b3b4234171b6a62419781002ac2a0926a824802081d24538258207b00104f28de177ad4735e1cc546eff31fcc07e63d0aed7a7fcc75a7ceb3749219cdb992b7b0aec3e6143288290aa66f608b8c9809f65fddaf32d6c53e2da472921c7b429c7d36dbfe8386d22949a6c7d378dbed398cd49a693d2703fb4e7fedb0f36ff8454629d80f69ff83637642e350f6eb0fcae0670ba3c31ff415a28d7674d55916084546db36608d8db4dfdbbffdb9b2c7d61dbfe1db7f988ce4f75886ff98⟩
private def x287 : Box := ⟨(72,⟨[37,383,1151,1471,8191,15583,524287],[1],1237941032814572317768198671,91,524288⟩),unpack2331 154 0x5ba9821b8cec990da364ad8cc4e899e88898910041004135dea1ed97921fa00104010401040104010cfa68ff016c3db60209e7813aa781fffbfef219e7ec11209878ff988fa713cfc10d6e8a733cf9b8dce479b7a69e1cf9be0db0f74008600862f5504fef219f0ec37be56fe1ff8a54ff21f8060209f807f96e02080209b43f0f87d04dc63d1b25d103ff41d862128808264b1761ccb0041004131e5b8082008261ffe5fc792d1be392e883e70d8fc3f10eec5120f9c0ffdb7fdea2795ea5a26acbe740413b28a020987a0afdc617775b1b98863545aed8781fbaba18df531cd33f6914c3cc61e83b757bf6df0ff0dbe457fd07c86f61ffee225fcb25680ec396c27994ebc1d1fc56e4a874e641c4b4dc613b23c3b28d7d7d5df97f27c3fecac8a0209f90a0c576d6098311963f90a0f85061e621f30bb2718c39e63e95e1ff11357c3efd6f5d1d0fdb01fde453e901e433c3c003f401f6f038671103e1f3fc64988cb27dd32b703c3e7f85aba5f6a5f0d0188d4cadc52e81363387d02cba199e1f94174431a6e32eb5879199010dc6d65d57f0a0c6bafda5687fcb507fa83da680c4685664b1fba0c2f2d7⟩
private def x288 : Box := ⟨(73,⟨[37,383,1151,1471,8191,15583],[1],2361189640053200475633,72,15584⟩),unpack2331 140 0x55be623400abcea53180cfc39ed3ff6964ffec01ff32f219fde473fbc8a61f1f83f31f807fe40f836ff00ff6de1949836fe075e5983e4c541cf52df411ce5debea259dd75fe600413b4ba004321db769cc62bbad9c96835f699b5eebfe6004100413da682cf417f012413ca8ff3b5f9daafa751d2c04135e522c5e81be96a020802080219fcc2f512401040104e0756808200820082769cc6bd4fd170e88dc6f6b6bb2588d3b58623487cc43db7879a1dd186c3f8adfe63f6d879edfaecc468c61cf41d3040ef44f36d2f027af7808207eccbd8b11e7a279d4dfe89baf6680827a27aedfb512c3ed000827a27f7406e328ec96424894cbaadd8591f816cb1f61fc52bc3ff748a9e13a72caa18c5faf836c2dd01041163d3f6e61370e83d360104ed3ff84628b19a7a2404116e62ba0209d490104ebcfa24041309d3aca28b509921dfa3300209da731fb98748e311959453f7300209fcc57a1246650cfa9d0be96ba78cb1c86358⟩
private def x289 : Box := ⟨(71,⟨[1151,1471,8191,72073,98047],[1],75559001455878878760411,77,98048⟩),unpack2331 96 0x3a26188cb2a8e33209d8c8f3531023cd1b1bc69fa824f27ccdf600fb4d206503e870fc7fd0537c9f9845c6030eda1802180209fc5a053e7e9ba43fedb40fcb329d0527537beb8298d28a64708aff1a4f4dfbc8e07e30104a6f9f0f9f86dcd68029f0ff282b351c5646bac64a647091dcd1b1bc6990521f4b07e78082537e3de7c2adff1208053fe7a6f49cffb41bd33a2399130bbd1171be34adfbaef8e5f8e764dd07f411de99ed29a86a3acfb84a716ec53a87fc690d9f95d9c8b2e82ac89ca2afe1c794fa3e9bef218129e1b3dc266c8f6bbcd54f283aa79a0f69a48b749ac01edaf230d8546c4e01c86a4546938527524ff4794f14d3da524ffa96903f300e1a4c1ff669e3ff34794e180020899fcce1a9fce7b40546920d9398fd0c74c862321abbdf58b845b207f8dbe3ac3d9b7c6d⟩
private def x290 : Box := ⟨(73,⟨[383,1151,1471,8191,36037],[1],147579727489931310351,68,36038⟩),unpack2331 108 0x274c4637194c93b7732d0a0a8de213615fb4c6a9da66504836a42b71f050293d4a1fed24fe050ffa66914fe83c316aa7b4ccb7e6694848367bb4f8f229f801fa63ffa6c7ed3b716fd9a7c060939fed30e93b013b69a4a01d84ccad295ad0e7db56893ee80104f028d22949b74c87e1b1e453498d8c9ec73fe3e1fa2a4ffd9349f87f5151b85531f9c2dbe06a751fd9371f69e1e453e9132df69a44efda07da7790cf694807ed031d1bc0dac5bb4e6db10ecd399ab1e1a4e4c04100433cfb56f9e99b7e6a66f44c53f8a8b429c0a2c8a76cc0515bf4cd2290f36914fe839c31c3db60219f68fc02080209cdcec9bfbc2e80fc54ffd0906ed85c65d04a6c56853f15a473a9871fa93b42f6d3cffb527341f05369e687969da1f0f1a453b24e087edc69cff03539ffc5be34f0fb71a70f9d4c238526dbc3649fef06c6f65996c3db330fcd9870e3a03f36fe9b1c7ca6cde9fe1723a3000554cac276fe7ff862b0f6ff5b864f596eec5c98ff9⟩
private def x291 : Box := ⟨(75,⟨[37,383,487,1151,1471],[1],9008901398963607,54,1472⟩),unpack2331 108 0x32b9d14cd03d6493db908e136d7f2b429e9209c2e80fcff0e6db7bd32c8e024ee8da72187d08460e5c0c2985d14db72b629f80bc09f02ba09a46266c1d4cc21499a722e325827d3f7fdfede67f0db7b5a7d3b9669db9b2718906aed5be7008e7ad0a43cb0ed291b7fd043caa36c0546f9543fd4c81280693522a3264efeb0f1d1bf58b71fcc48801552468b132167215461ed2d239f0ff094bf7c1a473f9b4c0209ce0ade7a6bd0fbc1eda1e551b7e60e8f036186c3f98e17476948d229f4dfdfd07e41fbc3180827e40a7e431e93a89a87f2a2e3360a721b6c374073b0c36db4a410d863d76f56871c8e95ce659c40948f7b027fb4a40fa4ea26f3fef1219fc86243036fcc6c0d86138a9fdf565c57ef155bb75a272533b10c65a6e321beafbfacd88632c2515eadaefead457e42180d58311bb6604d988637120d6f0cf2357b0ee7ea61d502e347e8ea9da8f54ed076611363d5a7e61b2e8272c2cefc9⟩
private def x292 : Box := ⟨(70,⟨[37,23,487,1151,1531,131071,524287,786271],[],10141218009155813453971304631143,104,786272⟩),unpack2331 98 0xd2268d8dcc3da58db428543459207f6e45967a7f367b1cf8710ff81ff0a0f054e01fa80909069af870fff0000104f48137ea81cfe10fe1c7914f984fe1f1209edc398ff0bc867b70e0dfef219ff6011401040104010c0104fcc0fffa71f073f0791cfa2f0e63f941ff6e291f90d83f8348a7fa83f00ffe790cffc376f33618b1cf69b709808669be6d86d53f81cff8b61b73e470f365a1db9fe1cf6b4fd9b7228d3f0790cfd40fff4c007e2df4fe0138774703ba3e6b848020986db856453c15be151c2e8f0ffcdc3d0fc3c7e0100229fcc7f41f4dc3ff03f6e7d02534dffffc891f08b7e99b7ced1b7da507e9908c98a864b66c1276a5bced21c3e2df3b49fe1e062e361485436d1649fd06c530d6e53c0fd379fd379fd94f687e9bcfe69b51c3a0⟩
private def x293 : Box := ⟨(71,⟨[37,23,1151,8191,15583,48991,131071],[1],618970819868349505699046343,90,131072⟩),unpack2331 134 0x9e8dd744923391e7fe8096f0fffe260c3fc54e60209311b96047364d226e30104a18d3d1b09d15153e07d37fff57bfffc0413f003e1790cc39c7873fed37e7f7f404837f01ec71539e04fc39b7fb240fa0104f87f281e6fe639bc09f81fa4d87a0c4c93719391a7e44988ce90ce44ea890f83fe6f8ffb68ffd3b49064e1c8c4674b191103cddaf7dbc8fb7908f0a4c3f1379be26b68f1349069be26fff137ffe26ffd7caff9c3d063966f29bcc63b4c669f136656f29bd074dcc74dd0469ba0e9ba0b2178bfd000827e54c04100412a9e082fa390104ba1b8c22cac31685c2cb1ea61b736cb3a4c46d483f00f3120dc38f8290fa087cc72f19ae4e324453fe01920dfb007a44dd049c629920c1f5b4dd1fcc69be7f814edfad919c95433a44d98e9b8b7054920dc43e5663d3740b59ca5f4da0e9b8b7a6e826e332284752c58431bc23a260082537c7fd04a537b2154a6920dc4ed378f4de83b5afca5366afe3ab1bc75333d529be075371bcb55eb2f4de82bd2e9be83a6e839485074dc5bd52116d6c674888dc6abda2a7fba59e4276ffa0f549fe2db4fa0b4fa04f18dc6ee448635a⟩
private def x294 : Box := ⟨(72,⟨[37,23,1151,8191,15583,48991],[1],4722408617225393151033,73,48992⟩),unpack2331 131 0x16746c4980157c86f07dfbe60db4df1ffc2835a89a79631192b967c90104a6f37a6db64b2b6a311848f33126c5e4880827a6c60209e9b1ca69a530ce4b43bd37ff5320a02080209e9b4162fb23fd074dffd37ff4dd07b145e9ba0fe6385d1fcc61ba0041386db0fc7e9b41db175ae0b6708bf81b6c906d8a46e07d1f8321fc27d3553807a6cdf83c86729f40030f31f2acc4694f1b92d662c749e8dd915c8f3fcc03df2937e9800fc7f08b78eac8e899d379ff4dd0653f4003ca6cdf4dd033e537d3663a6e2de53e801b3e52fa6d074dc5af2375909246762ce9bc9fe69aa3094d06129a0c25316fcaa405b12e8b29bff016ff41fd07e02d0104e1b6f940ff70edbe1b70a78731f81cc846ae8c7234f0c9fe02dfef219f4d270fe0b61f41c3e13fc1e43337873ea1f310fa0fc1e433d3e4a86069f0b6f9aa81c51f4f81cd23c3e73f54980c15661e8c9e32dcaea29e988d0b233d56e60c020802098d73a071431930dc6b5f81a0f81d070e63f0316f338cc50e97724f3996d0fcccb6c3f3b2ffe732db1bd741af41d49⟩
private def x295 : Box := ⟨(71,⟨[37,23,1151,1531,8191,93497,131071],[],38686052122561989863128039,86,131072⟩),unpack2331 163 0x29a0746cdbd8e75b0966d242373fba4d93680353296914da2a374c4ffc03f6998df032d0a4ed261f6d87d4a8f8504353314ff6d39547ee128fdda78dbc35d044df6914f69b461cdce38796d4ddb787234df6dd373a8f4d6914cdcf4cf229e9cc3a9f5fa416f60a4cfc3b6f8750a45c6db9920c99a43d429fc3f790c0f5252f2190ea6629cb75cd0fa4d8327968de6043ff6003f0790cff8037b4e63e141cccc6c90608d1cf9d8db048fa6f12df4dfc0209fd8fd3793609ed341f81ff807e1bc8a769f91239cc1e4c06da68a7a9fa268c24ff3ff0230500413d3fb025b870f219e1c0dfe929b01f6a6e1ffcc39fc27fedbf836c0413ce2e302dd37ccffce0785b7f087ca86f8096da9bca8fe9950c096e6de98fff10104f0f03f0aa13f9cc1fdf90ffe9f00fe0753ff3b66c3048548a8dc90608c1cfdb7f0a0ff81183802080209fe601efb4e21c0453fa00f3cdf6909c0229fc5a1f9d90fe1cf6e483432dc3d80fb4e3c8a7e0f219fc06fed38369bce1f307e624305c6f38d8c122a90fc91a6f3c04139ea0618753e7cf608a8de9c980ce1fcc9f86f229ea140cf2a1b9baa00f7343e150c3c50a86fd44d144987c9bcdf811839fda0de1b6c36ffeff1010cc3c5a483799a8c02a3470a7f790cff89df81ffc22413fbc867cc5c64cd34dcf69ff09ffde433f95e6950de025b4dced37b73423dcc3d43e1cea38793fe611f0ffdbe601fc86a7e5e37a76ca05bea9c87ffa8503e7d226f1219fa5226950d1c09e1bc860454624195398d⟩
private def x296 : Box := ⟨(68,⟨[1531,15583,94207,131071,340693,1048447],[1],81129746344470621183210112698021,107,1048448⟩),unpack2331 143 0xbe8b09e769bf7f7ed3a0a85b8448ea398eb5ee1d37e3fe3fdb7ed316f32b2d2c2585b31e562472cb1d6e4c8eff8b7fbebdbac7d91fb5247f968dbfe6a3443f6d87ea47b6920fdf83c860082073db7cd83c70f6d87e829bcffa6f3fc04100413da457c876d85531519fbedc68fddbe0084f37f4211a0087cd4a1f0ec91461f3fe786a010f4807f8d00fc845a1e7bc8a43ced5b879d86c65bf0b6f9db0ff4db52348a61151a3fbea6e9b6cc903e7b4a0ed8960e5faea1e6dbfc0b6e1cefdc3b0afe0dbfc05bfe47f30ff871ff31f85b7f0e07e6d341f6941ed341cb30450c8394de7fd37d0537d0008231d3c227ef2f754df414df414df414df400208cf94bfd0432baebb4c57cda7ffb4d02b3a3acbed88f3cda7ff69a0ed3a0ed3a0f69a0ed3a0f69a0eea35a9be829be829be829be829be80041004100412284e63a85f9234df414df414df414df414df40020802080208b2e865501040104e929a3ed38ffa062c9d1eccee12f676a3234df41fd07f41fd0008200820915d2808208986237463916c2e28082533a37⟩
private def x297 : Box := ⟨(69,⟨[1531,8191,15583,94207,131071,170347,524287],[1],166154049769048459372876236759499749,118,524288⟩),unpack2331 118 0x22c4279c8d3ea04a13f969a1f6c2906c6cb6149a1c3bc8643e7fcdb9f873bc8670e71bda727ed3c16808643e7fdb49f5f9b427f9b4cf787ab7f36956fb690f5f521283ded49a64b7b4f1209f9698f7685278fe1e24321cf8df969f9f0f890c4dcff1fa4e9b9fb4fcffe24321cf8d85e62d7234e5c32e469ed327cf690fda62dafd902e19cb474595df4439e7f30e7fd833f877914f0cf0104f0e37cedb40fe6d21fda45abf623b8716d37c3a6f8b69be2dfe2d0104fb49ffb416c758440f1dd65dba6f8b69be2da6f8b4041004123d59ff16ff168082475d8ef699ff6916b3b91d213b0e42d6f4829be2da6f8b7f8b7f8b7f8b40410041048e45ce8fbfc5a0209e92983597e866233ae660208020802099393a430c46b5e66ea410c2f33db8b2ba0ff6a44c1add8d3a7ed2188b76283ed316fd2260c4f32a3bfb48b565e866afd2530b72316ae8efda62df494c2d7485e62c54798b503f490878f3286f494c1f49a616f4908b7162f5a⟩
private def x298 : Box := ⟨(69,⟨[37,1151,15583,94207,131071,195967,262111],[1],324519258388283321597172817495599,109,262112⟩),unpack2331 112 0x6396623719d112b32bce49802181ecfcc46b0dc65a9d0d3da8d60f36e6fa2fe99e43137ffff4ffebfda82abf70bca7ffb416808200820082693821da740b1cb43bda7ff69ffda683ea602dfc05bfc5bf80b7916657a097004303ec0dd16a311a3d08b9e8c94c73340fc5bfa7dfd3dff8aff83ff075db21affa8904f2c7daf940ff80d0104fe986808200820082008263b4c08082749c2470e2d86930f8e5c83ed21fda43ea859974240fde4303db9ff9cf0104f6986c5f459ff16808200827da45bed316c31b1be38431b1be63c3151be0dc82323a821cf151b01ac8e5fbf698b7f5308904fe11208cc7543da7c5bed3f07bd26123c067f871fbf81780413dbc08f8741fc3994fc39e1e2dd63b27a3e991df69c5bfc0f29f03f8740b6c1146aa7807f80b7da781f69f0374fc84eff016fca16c9dbf698b7b4f82df69a0ed38b769e2d⟩
private def x299 : Box := ⟨(68,⟨[37,1151,15583,94207,131071,195967,524287,1048447],[1],680566861047451145226249433633453694001,130,1048448⟩),unpack2331 106 0x59321d0c46f411a472acc74c11e79188c6e33230869aac273a419a7f42c11a79356410e7b7863fdb873fce9b9c3cde1e02290f8b61fc4822d74491aac11fb4e2410906fa7a90705f1ddfed05bff1209ff1209fb4e63ff0e69bfc48670e2d67acb043929f01b29f01b29f01bfc22413f844822dba188dcb0859f69e63ff0e69bfc486537d05bb12160cb253e03653e037f8b590b5bbbfe2dff8904fe11209fc22413ed31bed3e0d74a988d1c7a3420a7f08904fe11209fc224131cac130658caf96c1167da637da7c1bf6916891d332bfe11209fc22413f844827da71209ed3e44827da45bf2c2d6bfe11209939248cc874c2127b4f1209da7e44827b4c5a6e308b1d910c688fe11209ed3c482769f1209ed3169e8d1c9663a4470e9c966608b38139330848cd65ec1127f2d237f669e0dfb4f06891b2ad7fc22413f698904fb4f22413ed3c8904c974e4c8c28e7da71209ed3e44827b4f91209f69c4827b4f1209ed3c482598e59608904ba473160c73ed38904f69e2413da78904fb4e2413da78904f69e2411d31cb3160873da78904ed3e2413b4f8904f69e2413b4f8904⟩
private def x300 : Box := ⟨(71,⟨[37,1151,1531,8191,15583,94207,131071],[1],79229041133423679844896249867,97,131072⟩),unpack2331 238 0x1116e865c8d2b475312242eee83f9ff69ffda741da741b4f41ae8eb769c5bda71fb4d06c5c276f698fed2823d1639d322ca8d37d07494dfad745d13a862de653c56741e8cb3b1e544f2d1df07ee1fffe202180208863288b6372c6f5fc15183fe2d5f8b7fbeb8f641f807fc5bc0fd93bd26b65369c384b7d0ed69f81aff391a73e01d37f10a6fe1ff8071d6a07fc03fc1e43381f0e14dc6ec87a31bc0413cb922c537f03a6fe070f8b61f16c3e2dda76a1c0fb6fe4ed3d07f41a4e990fda716f69c9f69c5bfc5be949d31e802af35219ace8a570d494fe2bb2ad15d9e1a994a001ab151b89526c546f12a07d5a1331f38503048eab91a0527dbeba4c00010cff17e99b69bdb7e04fea60194f83c8661e800aa8e5964b30669f53908f0749d2ded3e63fe5a769a0ff348db9f0fed252400827e5a7cf87c48614920d0f6c7e903f3f69f9920d0fc301a2c739c3b1f0fe1fc38b7d3378483416fe7024186fd4f219a68539f4ea439a6c53da7e4d0e7d2613609f151b09a0c4dff9321987e2413fc26830a4d86e9e3148c13e09f6b4f93429fce13429e7e9a64530f8ddbcfa69c04542a1bf309c04fb5a7c9e04e921ed3419e921da78100ea5943a188df410e6392cce08738e4ce48c7da71209ed3e44827b4f1209da7c4825650278dc6840cf69e2413b4f8904c73109491a1c33e50b4c4688fb4e24131cb2b10c61062a36cb943151bb2e46f30484b46a8677277a8674af85e4303d0846ec2e372379190bb1d12398be88ac84e6618d3ea014c7ba4a6e6b7ff08904f6a4a6c8e1f912281cfea480e6f4923ff07bc3c4867b61d301fbc8643f91a53f0e74dcfd4b7f0e1fd4814e69a14e934dda6853f5384d0a73da7b260a7f09a0cf4c38a8c37da7e4d067f84d0626ffc990cc39fcfb7307910f3ea0f61e7e7f0f3419fea44130f3ea4d8279a934db4d067dad3e4d067f384d062a66f4f984e02479665608b3a4876e7ed3e73fa48734dcfec37d4c8ba418e6bead0439f489ae0b6b93b10b33d62253e03726bcb447d25346e4ae3ad662364ac72a8d0a098f328c468c7a44d8dc9ea85ad7f6916f494dc4821b8d1e598a23f53c0cc37d8598b18fb0c5850cfa44d8904f494d8904f58b28c47a44dc4827e422dfe431209fc08b59139456822c846c6d85c6e46c236376171b94c095b94592bff0312095ace507a3083fc0c482595b945efc22dfc312088c46599e8c10e79ccbb46f9e65da986643119685d6b37198e8b42e883ae2d⟩
private def x301 : Box := ⟨(70,⟨[8191,15583,94207,170347,195967],[1],309487407056585623007107809,89,195968⟩),unpack2331 151 0x2d6472916783a381f1c3e831e4a458c745d0a849ed6b7f980104f965be0798010401040104876d0eda3208ba680827a965424f97ac1f1f80822f330ebe8bfa5b0fd02fe40410041004100413e136b0e808275188cc5990b21f41e7820bf43afa7402080208020802080208020802095ec76010401040104f0cc7c28191caa2491c9612c669db908af0f400209f3093f81c9f0e1e1e2dc3cf010484273166334567a188f3f5311e7aabfb6fcda683ea65ffa00104f5c3f81e800410041004100410041179686321e0082008233ea48ff4002080208020802080208020802080209c39b87fc622e0e01040104010401040104f2cc51add64530967e066fc0cdcb0b30380413c341e1a00104fe83c3ff87f8a67950104fe800413ae86124e1d070e831aeef0104fe8004138741c3a05b8450c2808242e62d641cf31457f0ffe1ff15e9404130f4187a0f2867b70e83874187a0ede29bedf17e991ce936b472744c72da998eaff3d94de7d907cb3308a228f4b1147a7f598⟩
private def x302 : Box := ⟨(68,⟨[23,15583,131071,195967,262111,340693],[1],633827823338042799099859852329,100,340694⟩),unpack2331 115 0x330b2baa8e598ca69d665391a7da43fa403ff07914fe3ed36df9b4ec184a79f0948a8dfdf5c3808257d1d804100413fa087a99387a66b9d0dc6edfd2007f6916fa96617ea65fe9005bed368c29303f0790c4db7f16f5b942bc127f66bc5646ba7c29331824e81644f1a39663b9e43ef2189bf3ff8b798349dbfe70f34dcfedcf08a8deac96f1ce469c7520f843f6427134111e8d938752c0f37327ef81fde4338716e30ff7f88086008261e3fff3d1995b4e839d58959f457f87f54e1ff1676fc39a1aed667fd07f16f2fe3c848df0fc0fb73690fed2f219e078f0f1feca0219e4387fb416ff2e00413f8b7b422d00f4df16d37c5b4df16fe02dfc05bf691808626fff85279667f207677912c0ffc5bfc5bfc5bf80b7f016ad8f93301040104fe2d88b79476f85243656af33fb487ec69f7f16fda45b8692830a4c5a264f26477ed316f9ea05079c22d⟩
private def x303 : Box := ⟨(72,⟨[37,23,1151,1531,8191,15583,131071],[1],19343232945203059607381763,85,131072⟩),unpack2331 133 0xc4c8e9d907e8b9bf5fd6a1cfa9c4fc1cc936d0cfe83d2049f9da49e1ef2189b6fe210fbc8626fe4ff843f699e02189b6fca1fb48e731518151fbb4e803d926b7e16dfa4a627fc5be7693f0f790c4dccdf63f873ff9861c546e2a07eadb0fcde4339db01719e4321c8a8d543f8750a1ff4898f241be9cc91365bfb69fc546db9e99efe05e43337d4e07a5bfd2076b7f86a79569b8d91613b222723216476c546e6f7385b79a149fd79c150ff3d313f9e4fa4ca787790cf0498d87f1e43381f1fb4b6fced21f6da45c64ec2933ffa0b2b75d00558d70fd58116907d201ff6943e903cfe903355994863708b1bf1ea60df6916fda507ab0b15fd07c283e116ab2273a55c3ea70387d4e46ff4022d9238c46ec96664ec1e1f9790cda19a363703f3346c6d971f84599911b8cea199048e6188caae22dca3276e95b9408556e5113be1d07d5072dc90acfcf42df3d62412d3b0b8d9bacc4bc4d9d5f5b242af12cc9c8c46f443f22d87e712090fca0130b263a77f08b7fa0fe2de12623311e8d570f8b61fc4827f41ba2cc58f6e8c5670f8b61fc482475bbdc3e2d7488c59163256e567f516f9d712086231e8d91613b57fcc3e4acc567c86232cc51ba2188cc83d1b0a290fe624121f16c721b8cb2a18d110fe2413f87ba0993bdd0c67413274a⟩
private def x304 : Box := ⟨(73,⟨[37,23,1151,1531,8191,15583],[1],147578281581761485053,68,15584⟩),unpack2331 214 0x5188c6e332c499094c57f36c11f8663e141d978b4298148400820768b8dcbdcc152fd0ca4560209e9b1ff410e523fca68f87f8054517d36b24f85c6dad65842343f3eb36a780653e0f2199b84a7d32c8a07db70fc501ec51b785a4739e053c3e3c8e7e01fe01c3f87808273d8337fe1691ccd940d947b140cd1ed87c7e0cdbe07c3aa245bfb140cc7fe26de433c3c3f37c13bf0790ce1cffda4521f410f8b74a9cc61d5393f9d50331f0cd29d8ffb53700e1f0ffe8006a685183a357453f56c7004903e5b00827dd1f0fc3f3ff559148759140f49180867ea04c1b739b0e7b6c3cedbc3cc7e18fe141d69f36d4a43d6853eb429f5914c0a73184a63eda6ff61ef4398461ab7ee80f332a7ff40aa57c129a3371f29b34a86fef58b09d602aa9686291601d5f61f7406de9e0b8dfe990aa39c725124c7266b7b862623cf3a61587ffc3ffda194260209f3a603870d7d1612ce1cd58e583be9bfb90f41dd33b2599c3a1e7410fa0fe8004119f9620209c252662f4715a35cca18020822b3a27fc87feb2176f029fc57a5f75c00827094a05bb0c53fc0e63e4341e1985a3c999186de0b8d3436f82e306ceac2bf30a0b3aa2c7c283f98fe83647755b8e4be1f3410fc8b56e394ffcc2d91cac3e821f16fe8eb4b323cbfcd683cea2d8d9cb8c2cce57ea4c445b985f5a0c8968657ff3fc44c855199852b323aaad647283c3db90e1f6e46e4b2396d786815664759c3f22d87f3120919045b99efd62dfe7ff08c5b4696864bd116867bfe2d04abe0f4de49f444632e065a7340407d823eb229e60e8e43c70fa00dbf3f513241af671aed36dd9dd44ad0bac45a13bd1168311b187d07095a2587d044b3b6eb338bb4f985890ef5b9dc45b8b3d18c464e8cd8⟩
private def x305 : Box := ⟨(72,⟨[37,23,487,1151,16381,48991],[1],295151461208514390867,69,48992⟩),unpack2331 144 0x5e9e8cc644cf5e3e0db094dadbb257ada6e553313fe839c3fc9bf41a6f314c5b5404134dcff0104f69a066ae9ce68969ffd24386a1546611bacc1a276682e36923654334f53c1bb4f16ca8669f53c9a14d1461718906948c06034d0e4a86f0e1d8d3a68521a40c4e340b8d3c19f9d348fda722473b7b427f380b7b73c39fcc21ff0890cf9e1990ce1e637e9f69c4c7f16e5437f4d827013d0c06fcdc09b14fe405bf80b7f6073e1defff80433f8b7f844867e683e2a326e43f4c5464dcc7bce13f0f790caa4391d196fb69207fcda4fe1cffef219d3793fe13f9f800219ff1209e63318746241a19a0c54e9b9e687253c1523853fe241004129bfc4b7fc4860086008214a6fc8a6fe2413f873ff890c010c0104a6fe120db4d8a7fe04d0a553e14c553e19a0cf13787a6fcf4da7c139920e8c483073db454cdf469849232a8cb7b046871ce264ac11266f513727f9c2f26fd064d6129b468414aa69b916c746aa66846ff16fe18904da78b769e2dae3718f46c488d0c19da716ed3c5b49861f0e2dfe83c3c482786823a379cc53f5234010cfe617a89643e364c13e5fe1cfd64e349060e5bfc05b5d1664793e4ea1db43e36aeb36c4d75f29b43fe9ba0d746d8675c7c2821f310f9887d0008607ff5f5f0ffe1ffc3e2d01040104fcb6f9ff8d9f76e1f16c3e2dfe83fa0⟩
private def x306 : Box := ⟨(72,⟨[37,487,1151,1531,16381,94207],[1],37779757155035537851623,76,94208⟩),unpack2331 101 0x1084c9583aac5b11d5a3dd6ec2f5ab3175d6beb0082008262bc5762ca87c7f0fa05eea8082008200826921ffc341e1a0ed3fe17db91a7a48647e2e340de458451751ce3b51c0229c3803f557fb403c341fda48f0c5b878fafd55808600827f0890c0104ff9d833f5dff50a0929c287e5f71f2ca61e8d1c92353a827c22df845be6d30fb4e2ded38b4485e5a1ed3a0ed38b616eaba87b6f6d25349ff16f969ea1f87bc8643ef219c87cc7a672c8f468ba9261a9293fa4cc9a0769b52276dd2043870546950ca97062858c46e9bf049c5b86a4a45b824e2dfe83f8b7d494cca247ace1f16c3f8904010411d16c79d073d4f3412ce8c5b1bb10a390fce24121fce64121fc16f862dfe61c1e8d92c5bd11ff1209eb26ab1e8dc62355c51662d5053cf36991dab0fa087c5bf2c4eb22df2fe4fab585fff⟩
private def x307 : Box := ⟨(73,⟨[37,23,487,1151,1531,16381],[1],9223671431696342847,64,16382⟩),unpack2331 170 0x774e8c4b9c36df2819f920c50369d7549120a9caf0673d37fdab18933d35a47387fe1cffc3cffe996453f98c3747218443cdf36503f5e9b0fda9b0fc168500413f98e5031f4dffc256462fa74adcbf87941f09d28edd01040104f06dade53c6b72280827e05452d93c58f96450104f1b8c84676f90cda13d8c7cc45fe83c3ff84311932785538da1a48242a9cff0f124138731ae5bc3f2b429edb47ee34918db78a7f401d526ca4354bdc4dd8789b5e04e1747da348a008243e66c36db093e0dbe1e50786f21949a6f30f7301b5401e361a1cd241b935f9ac11649f60cf010cfe2dfc0fff9c025bf3487e07fe1fa2db4ff07d24280a46c906ca05be530d07d3ca00f7b07379cca66e04832c3d4dcf03870fe7cc03dc3d9b236fe079fe04ff016ff01a48343dcd91c3cfc8c6edf4a6cdcf8741ca56c538730194ba39ed4d187f1b7e16dfa49bd539ff7c28002af884b70a70dad829f0bc865274dc48a5a7f9cf151be43994cdc3b55bb34fe73f9f60e6a99a1f3ce9b9e4ff8b787790c0ede1f945b14f0cc0728e8e7d933786786387d070db3ff7eff348a61e7fed3e3ff079144dfe1ffde4303cf0fd207ffb6c39eb0b406aa74311b1923b873da7e3fe3fdb61cf53434260399fcbf69cdb23a57fff99027ee1f16ff7b4edbade2ff7e279667fe7fbffe7e2e6e874a560cd63aed29209ac17e74ac97⟩
private def x308 : Box := ⟨(74,⟨[37,23,487,1151,1531,8191],[1],4612117251512407317,63,8192⟩),unpack2331 320 0x8b698c4a9e0ed449c3691cf486921f0e3f696de52a81fdcd366c3cedbe1b6f17183b7f6bcda873da683281fe1aa733f9aa067c253a93fd3763ffa898f0fc5be4735a870846870b8db7ea921ea13fda0b4906a48750f403637355398c14fa6a650335e6494dd48c14f69e2453862a370687ef219ce19f0edd3bf9b4fcf683db749a61ee61c3f369f9e1e67f3c2f2190e79fc39ffcf010c010454c3a4e7c4df3e1f30f49a6ea48ed3e7987ef219cf60cf879dfc33f8c021802081151bb148d8c3da487a896fe1a44826d312926bea769ce1f8de2a3769cd37e52de1f8b4906d243a91e09e6d4f13647c69f507b87c48a76c1271c08536c3e3f0e9224315386931f0eda453872fdf818fed283f8127fb416f85207b61d9a80761d1b354765f4c0f919b3f1b1b9b69dc39bc86062a36dc950d6f920da40e691ed2923402a01abdd3adb377a5687004105460e76bf5270bd127669e7f9e0f2189bfc790ca6f6171b996b4f87b4f7914e9303c0413b4ef219e1e07b4f790cc127b67bfcec2a3439fef3521bd824ef787ff36cd088736ba30e6d8f0e6d9bfba8bda873a8bd2483368a6d3b6d0f69edbda6a93786f239498765bf4a4c3b5bff481cd53ed39ce9bca3c86729b3490629da921cc870546d6df3cc1a9f3e7ccdd487d39c36498d8d9b9fe34f691fc07937f8904f69e2433f6695bd2456c53b4ac8e07ac8e008207e803dd00209da5807e6e76929da758736d63d839e30dbce3c3bf008200827517a701a0d8da8c920cdc19ea24c57cda6fde6a34ef6093d8fed2463713ba4aa0061cfbc866d0a4e63fcda764efc1e45136dfc5bf698b7b4db7cf51a68241519737f6af75cf69e31f1a0d8dcd51f4e5d0e2d9b87e846b239d568736d70236e0b8d80afc054ff814fffb7b33f7521e0af9e8d153291b2c149dfbb4298f0f1f30ca7b4298fe34e3fe83878d229c3c6de93813da787da7790cf69bc8a7f0ca7b4b484546f3b21edd9987e6cb819c38e8f0e5ef847fd07c15a14eb9857fbb3f7a95cbdd26d027db69c93fe3487e70bc8614876cfa6fc9fdb850ed399ff8d30fe0d229f06df49b2693e9033f8690ffda3c8661ea7ebed1a470041004300413f681fda2427f693ffb079f3fa6c18d0cfd83c7ffa34498fe7093dbf1a4f010c010cf871208521db3fe13ff8b43151aa9c0ffb68ffc8fe0db0f53e07ad87ed9807da6f08e7f847d1e11f207a3323ca63827a8d604558d7b0b09adad50cd6ff3faccc8a190936fe47f06d876151be21647cbd568c87a373a0e43a9f038753e070ea7e0df8507c281568f81e1fc16c3f82d87f91209fd07f6dfc56f98cfea2dfa8b7d683e4fb0b307f315e63b15a985fe83e4d3323a42ff5fffcad99231fe83a96c5b22bb86088c462ff9ace8ac2fae568eaea23395dad0b29b8d5a13a4f672885fc1a0131d2ec0db6613d2111f667d7be4547f91481b8cb6998ec847f5b3423f⟩
private def x309 : Box := ⟨(75,⟨[37,23,487,1151,1531],[1],563071328471787,50,1532⟩),unpack2331 245 0x16f2a92666dbe5b2494856453aa02f0670b0010ce09209a6dd1a6d93813c5ad8e7d687385d1f0a0d4f9cde37ce980986b429a9f9bde16ded3f1e453151a52007e02df3aa01e53d34fa6f9ffc5bc12c339ec98190d243004130f1f0ad0a78dfa486073a96db0a8d0ab7cd2d0a7c55c0ce1c6d3c2349ae06052798f8b9bb72987b7166e6c21ac7360cddb073281dbfbda6d7bd33a3d2410546054e73fa9281c7802aa4a6f890cd2537d18068e04f1535b14fe621dd1094e67ef69b350e07e600413e0dbe709bfa66914cdda66e785e879bc3c59248795914e09619a6a48261b737bf037b281def0c7e1a0fb02d0e79b26cdfc85a453da3a3a4ad8a008600827689219f8d26ca86d4f4029fd5a6de99427a4f500f010c0f82a37fe1b787aa120d87807a43cfebf691401044dfa0fdb7fbf404100433f8b7e8d36ca13c353e21fda683da61f0e6f6878f2182e361e6c7ca6d84fd373b4ff0de4303e73fc37bf280867f16fb7211c124338731c2c30f8d2294985fb69db7fd06d3b6ffa00211bccc3a36c1f0f3ffe27eebbdfccffe63d85468e8dc94f5e50d83e2d0a7e568b00413c540ab7cc2dbf449a6d0f0fe01cb4fff6151ba603f016f334e500f81ec7f9b7003343231b807ce1f5ff349ae43c5bfc22413ed1fa1f31fd076f2b819f012453ee8010cf07473836c29419e9209cf6dafa6c483417053f2de436df36b069e91b7151a9bc51f36ff875914c3684785b64836a731408169e7a84f69f24c3ffa4e669211ad3e14878b8c4836148b787fc06a2a1b9a5c14f4b239f95a1c151a0a9e348a07ef2381e2e3767804303f4053e07fe1f5fdf9c6c6a0360fffd4e07e9380002181ea737502531e9364d6d0ced2c3f98f49140da5128330a48a008200864394904e051d1ec0515bc2e80e6db929fac8a7e6d8ff0168539a90cd8753cc7e5a2a63cdb69135ef03c7876dfe71f0db7e186d3db6bf95fc38601da9619e9619f9de0e8f836ed3e5b7f8a8118b8df1500a7c825826dc8669b8eac8a828d3f31879849d36⟩
private def x310 : Box := ⟨(73,⟨[37,383,487,2207,4603,8191],[],147585202857728939279,68,8192⟩),unpack2331 127 0x2385a8931f8d4390f8a91f8147efa6a0fa6a0211b377d02fa2969e384fd3a9a24193b992699b833e34db833fe39ebff53e0422a373d9352dcda81f1f053e34e07b4d0da79fda740336a7c5b1639b4fd4b749a6db9866d27b0df53ae3f49ad86e6ec930241a3053b78d3f470edc69f23fe2413d9241991f1a71e7e92bcfda7890c0fb24e670ea07c6646938647969f8e1e9241b6a8ff1fbf2a8a3e6f21b230b60a120dca5232f9278b5914ec128b8290f9b721c280cdcd523db982523f36d3478738fc31f6c3fd22d64736928b4290f98c38a0eca5174530edbdb90ca7cd30400820526a91e60f4495429e6d4ead0e6a78d36f14e34fa0093dfb969ef00860737c51b4f1ed3ffec92ba29c2b2380209fd000827c69747e34dee1c61fa00edd61cf65bd0f38f9da1bd0fff9b53b7ef6491719f83e551fb84a348a749a627da7cb7e6d3086934d1f69efc3151b95403a4d313ed3e0fe5a603f8d36d846c6d9245c60c3edb7b0108d9ba3a320bbe615ebabe65c0fdd9e93aa7d0527540ffbc86769ca44867b24e9b9ff0890cfd3824e7f807cd4ae787353fcf81b0a8dc7468e044958e8c53af3d2138cbcd5bc60c3dc235bbd77⟩
private def x311 : Box := ⟨(70,⟨[37,1471,3061,15583,131071,294911,524287],[1],40564847630162970497479207606437,106,524288⟩),unpack2331 127 0x1906232f64734cecae723487ffd8293334e92d229f368dc19f3a8f9698f0edbe07c70f8fb0729c86237140fed4904ef6e07ede610f0b725483371bd4e669d4dc687424f119ddbd47c7d0c9a0209f5c7e02d01040104fe2df4b4ff81f171bedc03f6df2980b787370ffe1c34f1bac3e80826bb0af7557cc341e1a0e1d07e34fe2547d57c38b7fa0fe2de44f1bd4ea19f6aff521c790cf64981ff8d3fb1d31aef193caf9b9d4aa743ef219b7a781ff81ebecc09f527da6dbc3b6f90f1c3ef7f74dfcd9e4329b6fc4ec3de43127ffe5645d746ac85929b07fdfd07576134fdb61f8ff6df0e2dac7b5bfbfdfb762dd3ff78fa990921f343e3fca0219fc5be43ff987400209fd0729bde87cda6f1c3e835f15616f140412396cbca439a17597ef29bffa6ffd37d07cd7f0b6776f21d02dccc22e1e830f410bd62ce47987a0aa735361e8054654e6bfaa7350fa35633f21c5a274558561e2dfe83ea83fa0faa0⟩
private def x312 : Box := ⟨(73,⟨[37,1471,3061,15583],[2,1],18014644016767539,55,15584⟩),unpack2331 151 0x165e4244c694c93bc8950d21a68243dac3490487cc434904f30cc7382b7825826b247e84c4224ebd3ea9f83a3ee8e161e0da1edaf947a7a411c8f24134e720802290d2413c824827c96bd1a39c26e35e9e1ccc2ec218a703b248243e663d2413f9859432aa498d29967d647004330f3093a5065a69219e0e8e615d04fc056fc1a47004530f31879a049f66169dd1b4f941e617efb0010c0104c3cc008258a8e080209c852412c508809852413d2413d14a27951deba4aff75c2786164cba00ab69ec7eb1a6fb6e9bf23f836f687c8f8564500413c3ffa816716ee90999fca688af2a0e6bea1ec03f301f8c3f414cd545004303f31b4125b57ebec7d65216dee5e1e63ca11e045d5b5ab42e877b34f47f95194e18c0a6def69b9a8664eaf6e6d2e88774148737811768fb46dd20663d0c4b2fe90307fe8f4dfe3c86014dbf2dd5162beac63ed3bfed3d41aec17da6810c6c8c5d1761410dc68ae9bf6d207fb2ba2cf8aebfb4d07481a0119914556472c9db2396d88c519d6862e2feaa7c398d769f0e83ed671627b99d02617d79f6bd866587d0744c81216129df689⟩
private def x313 : Box := ⟨(66,⟨[37,1471,8191,15583,24571,195967,16777183,67108351],[2],87112286142654045078682772345440735740543,137,67108352⟩),unpack2331 131 0x7b1620971d38595d073933f60e76ffafe390f40a9e9f136669fa6fff863fad9808607b69030fd0793ea8244a48d422d8d791a25533f0db9808607f26fe0378a6448c7c2807f8904f8712081f9bcc7d9423a608931e9c493eba41f4bfe9501040104e7c030104faefe7ec0180826bd191d433f0e44827e18904f845ba6f3ff5717d7cfc22df0f1209e18b4f46e4aa18dd18ff003ad85102acf841a1f16ff089048431ab248d4e849c530bf5dff4501040fd07aa7e8987d043e839c74683e8a073e3fe07fe707ed83cdc51f0a0ed95ed3a616f0d5f7f5e07a6fa0a6fa049190c6ab39dc13f55ff8b404136f5cc96878b8de4d8e07f91bfc07bfc80dfe11219f83790caa7969faca434efc05a129e7f34dcd87e21f171a03c1fbc8677845a9bfc4173e1f361b9086a8f14f8b8d84d0a07f31a9bf8de7c0f87b6e1edb481ed51f0d3d23fda940ccdfa70fa4ed6ffb4e13f53c06fe02d4f1b5c9ce839f68fc0218020802181ceadfe88a31e258a087219e865eeaaff15f6f5de74cf10f33d059f41feaed9eaff4943ec589204⟩
private def x314 : Box := ⟨(69,⟨[37,1471,8191,15583,24571,131071,195967],[2],10141224924809592237792433459041,104,195968⟩),unpack2331 189 0x11dd5c91109f1d048918e33109d731a1cf34cf20fe830db21196c3cc92da19e16dfda507f41c3a000aabe8586fd3ffa60ebd022ddfe9ff70c5d80827ea35fd813439fec86f3f20d8d013629ff657db9d79fc0ea99a0ce1e3dcf862413fe24330fe44867fc48226ff1f4dfe1bfd73ffe653b7a1f3d18906604e826bc38967f13663e930fffa60fd7bf1d76f7f60104010cb4f8b7fb87d4335025f439d6667bf8fcf6ff79f4c2d2a1b49c1c3b4e1e938818f5fbdc52c275d811d130dc63d1bab42827a9ae1ff81ffa6790cfaedfaa021802089bd800827e54dee8a6fff69f9383f790cedd253be6d057c39e1fff0f187e63bd6401a4e6eca88eed3bc867cb4cd5bea07fd29207fb7e8007e5a6c4fe0dfbaf8807dcc780f9cc3f6f219f5c03f016ed241b490e70cdfc9ae1de453edcc0f85e433fc0e3fcc1e079bdb87384906e46c6da6b9c37914f384f0104f38634906e4e3526d1c29fb4e0f7f790c0f9cdedf09a0c0f9f1219fc5bfb43fe7b4c7599117bbc756ff521c0f37d48706f69feb2f0255d53a87d1ecee1f16fd5fab3d7234fa9e53d6cd3cda62b0fb6c3373d329ed3ff890968ef7a712cf9d31f0edfa277e01e1db61f8ffbf9e99e4530fa6e7c01387e8ff7ec3b6fe070ca76e6e1fa7e1ffd7e3b51b89e59301010cfdb61f6dfe71f0db7e18b63af03d37de4334db7c3ff3043d916a8abcc053f61b567dde9bf05b4dfc4827d435b9228407010c4dffe195f03d37de430253d0f43166fcc053f61b5de06d37e0b69bf8904fa87da7f894cf3a15a40c43da921ff1d928f467504⟩
private def x315 : Box := ⟨(67,⟨[37,1471,1531,15583,24571,131071,262111,1048573],[2],2658457084107962907050136689371110129,122,1048574⟩),unpack2331 100 0x2b27624411e757b209135b5cc822cfda67fc5bfc5bd95c37f7ff8b7f8b7fe241039fdb9e6875b9cfb7b039fe1d35f80b648372a1b994e867fc482073e26d3619e90f1393419cd241bac13619fc3a6c73f844824a86e6037d14e8a7920dc0f6ab14f0e6f26433f69b66833f8249904ff40301be55067c22e3735619fb7c09b0cff0990cfe9b64c7fc4824d86f3c1a4832ad0cffcc8272e367cf80b7970cf6e9c84865d413cda7b0df36987e5a7d86e4eaec7bda716ebf320910c46d3a7106781ff07a1f5bdb37938c1560ffc9a14ed87c7cdfa72d18270117ee90fc8d8cb6b8f091dc0ed908c1c3e821f16c3e2d67c9a822cfe036acf4760208b4c46c09504590ed908dc1eff500fd21ff241a923c13343cd6ff8b6c4272c6231562f2ce857f691209fc22413fe24134dfce60209eb660219fc5a02086e33a5643d1bd11fc2241332a7fa063e654ffa04d822c8dc6c8e9d770cd378729f01b5ee5537c5bafcc11fe112181ea7e63ab16ee21073cf8448279f84c82563b0ff08904ff09904⟩
private def x316 : Box := ⟨(68,⟨[37,1471,1531,15583,24571,131071,262111,524287],[2],1329229809708729433857819164197734651,121,524288⟩),unpack2331 178 0x2144fb241227976441ae267e741208930f43ed2dde1e2d1147278afe2dfc3912199bccc63018234321f09c0219f2b0c4ee95d0469fa47914fd21ffd44827f4837cd998db24e7c380fe700e1992b278c9232832c879f4ba458e7fcfbfaeff4f4e1e11518ffd213fd3a43f401f87f8a8c931f370cff3c09e1e1e1fe602090f8b6b96c7bd7322c57323ef0f410f8b7f0d4890401040ff9b4d0a7cf01a4830150df89036d3c091f4e249f80b404338652c8d6aef9b7807cf80b75f1ded30fda61f58b11bf8b40413da62ded3e2413b4f8904f698b5d2bc735ffc4820055dad3ecc3d87f22451373f6cc9687cf61e0fde4303edbf06de1d45bfc0ffa49e0219878b70f16ed846c6f31fe75b7354c3f39f15337848814dbe6b7f4dcd3bfbfb66a4d367a1cf261cf9fb073375b29b43a1e656a120890f46a8746568324e1de431379b75bec9646a08d29b9f1ef0fcf0f3f3fd0f34180209c3966dcc39be9ec60a7a61f3348eda920de4e867cfe811a19ff007bf0e0ddbe1ce70f8b61676b4d09923b832cd316ee48324da05337a64834e8643f368f7c39b7ffcf30ff1209f0e79f9e1e787f9ffb580867fe64118b5746ad91aeb3f871e43039f3fffd7f16808661f8904c76afa247312c1f4dc87e18b95f4dce36b7a16d7e1e2413a6f8904cdc54f4241b84d82094c5bb57e18acfa6e61c45a18a574dc5bade5caf4df89043d19d16139188d1069bf1209e5848d418e6d299bc130b7a18a569bf120929f84c827961214aa6fe2413f352a37b5909195fb252d16bf9f09904f3f09904f9698792a19371968c45c6f35b0de5b914592bf2d51635fcf84c827f84c827eb1209846e309ec63e5a61e4f316ab5fe6b1209da716988d084fb23d⟩
private def x317 : Box := ⟨(68,⟨[37,1471,1531,8191,15583,24571,131071,294911,524287],[],1361131902700506430823675267348775540349,131,524288⟩),unpack2331 156 0xf52128ccd0e79f59a68703fe0a8d3439dbc0a86cd3639fc426833f02d1b93629fd226990cc3c79808266f6fd031f0f4e2795c29ed3c48207e7fa550a42483527a45469c0487fa9380987672473f070950d9bec120a86862e37d23853cf4c4ff0f3fc323f99831219cf0b4fc1b7fd07fc03f0790cfce18fede1cfe71b1839f0e8668753e6683036e93cd3419f369ed3419f6f09a0cfcf9826c105c687f369a0ce0b8d0fe9b4e0276b4fd9a1cf9151b5b4d8a43ece4d0a7b61f48e0c4df39fe1f9ffc48673c3890c87f98ff42a1bf827053e7a6da64721fcc48e7241b0e47066df0c887de433876e07e920f219f8d33f9be34b4f21f60f9a1f837e9e69bdaac13e7c694cdff409b14c3e9131f3f609a14e1f1229e1c81f9693fc873d243c5be1ce98e4a86301b211a027493e6f9f49b1ce6f96991f3211a9b3419fecb34281fe2413fe534d0607fccd827db0e69a14fd3e4ee7f36b055b361bb61cd580898c06f6a4cd232a1be5a6d36186c34906c2e9c9c0cff09a0c69ff36090ed9bf4b7f86f229ed86643e1c8d8737d41bb79bd3523cedfcd379db790ca6f3b668df22a375b4d8a73b4d6da6c10a7f09a14ffcc8a7fbddbf69c9b04a6ff334180209f3d66830a61f990ce2a7a43e69b04d274d06034e867151bada6853c361b980c204e8a7f6c27033b72a1b334e7f96927c38b7c2db0f74781cdc906cdf659a24fe50264b3b180de6481823c13b7c07b876f4d5b87c241b69b0cfda1c70fe03df3c06fcf8263b7d3726833e150dd8c06c2ac339c39be934199bfd8131cdf940aa04f6878d144df3fd785fbcc31687e83c3f3e79b08de1de433c38df373863fe9b7c0e62e37e9c82d94f4fda13629fe13439f60fcfc37914f84f0104f8634c06c398a8d1c089c361d26d3e094dcfdb9f0e2d⟩
private def x318 : Box := ⟨(70,⟨[37,1471,1531,8191,15583,24571,131071],[2],79228724019265925977640192613,97,131072⟩),unpack2331 176 0xc9cc4b61c8f002a5986232e8ba1a725b811c8d3cb5a1ccd12df188cc7334c3cd862a32df41f6914fe821ea7287d2421ff079249e0d686037e91829f3e90c8f866f41bede18fc39ff986d87fe6dfd36da62a36ddfff903feb1219f0e580413fbc86703db6c0fc6d0cfdb7f0ff938c483524478208a327a7311947849ffa0fe83e1a8f219b72d1a900fb4bdfec7e2b60ff05461ef9c05be805437cece1ae58d77ed3a0ed3a0da7d27f52b87a6e7da7e1e8336d3c4231eb6a4d35e87bf07db7b07336a137e82acf2c0fd68507010c4de6da885ac5e07e26fbc86789b6e7c3ce7e68736fa34f998567b014cde36a3df7a6f16d37f1209cf50fb4ff138a677f516d7eba7b4ff1299e8769e8006af5205187f69f3e0a73b4ec86dd252dad1da83e6f500a7f672c64abe17acfed28321b8d85db5ed341672c7bf69a0e05316f86822a3789516cd0155ea04a712181ea4a3323d2268c8fd707bed3890c0db9b49c754e6eb8e0e8228b3b06590151bc54f9fd4028cf3e929a3cfda7bcff5e69bfc486014dbe3602a379548f602a372a8b5bc3f4d49464d7b4fa30739ed3b63fb4f8376f494e1f99226891fcd0f6de093cc36fa4e7f3b6d39f8737054e6f951c09cc54682a2dce1d4ca339fa4a68e7f4d2534470264745bb0b18ad8aec1122d676b04499a1d49403b748980f9b481b61a442b59d59210538ed60472263ab2bfda20c116ae231d0b33e31029f890487f1209ff1209f690f23a63a967bb30bb11fb416988cb33b59210339190bd88fb48b6b59d57be62a302a07ac242eb5ec5baad7d8b72bdac24575ed68d7657f502505bad15d7bd916a8660c7044cfa30639f05460545a37e60a82df15d6bd68aebdf30f1209e708b6b7b14d7c3e24130f16e1b70b8d0e242674a⟩
private def x319 : Box := ⟨(70,⟨[37,1471,8191,15583,24571,195967],[2],77371996283003808911143071,87,195968⟩),unpack2331 105 0xe9c2456444c8991c8f0e47ebea1f3eb61a22ca3a1cb476ae469e7a790c0fc5bd1d6401e7fefccd391a7f790cc337c403fc27f3a63fc2dbfe83db81ff3a63ff20fda48630104d2433fb4e80f46c892328ebb127e0f219f3a60f65441ff3a6e7f9f6b7f87ce7f0f93809cc4e9859d0935eaffd823f0b48a00827c1221eaaf3866f0fffd07e6d4c847cd307e84cdecc55f9cde1ce1b794e7c3bc867d834045bc99abfc05b5982722b61f81c4c6bbe7e11209fc224130f41f516fd45ace4263e8fa861f6d87e80dc6ec96211d0700413ea1e7a860209e1d0fe1415a3aa1e1c89ac85d2f8662c5bd51d0fc83fe1c7fead099218baea2822dd15abe787f645708cc0413eaffc2830caeb3f0c5bf0a0f0c5bc3a0c36ecfe7d933221f31e7cf08f387f79fea18fe112181cdfc70ec90b2b3b7e438b7b43374374e118a2ea0987a0⟩
private def x320 : Box := ⟨(70,⟨[1471,1531,6143,16381,72073],[2],37779570956121303904767,76,72074⟩),unpack2331 106 0xcc095324e1b6fd08c6da051805503d3378fcd4ddb927e61b7eb9f07914e1dec721f4002080228020802082e370ecf8294df3c0413f07914ca70790c950c93920c156ca780dc3c3edf80f82987e1f0f9870fe130104fc0f01044d8b8d5b14d4f942bf30c7f08010cfe82921b6f69dfbfa0f8d361b1945375914da1ecc70f36f373d95ec3cb6c3b7cbdc37ec3fe020824796747eb217840eda7383fa485e453da6780860799badfa481fed33ff87cbdc493b4e1e433e17914f4813fed297d14fcd313fef219f0bc8a7c867ff790cfc030f3ffff1219e19b91eff2123eb89040ff0f0104fd33c867f29b8e1f53c418bd1201c3e6db8f17186c6f6e202a9f0207e0f22802081f8b7dd881d95c41ea9f88fca61790c0d53e2de3f59a5a3f55c2a9f05b982a9f837f8b799f0343e2df0db83fab3105d18bb20901dbd2920c42b728b03fd04546f8a82218f5dfe7f⟩
private def x321 : Box := ⟨(71,⟨[1471,1531,6143,16381,36037],[2],18890047570459720405923,75,36038⟩),unpack2331 112 0x362a91663d531c4df987acc7750bfbe9d3e6457d0259cb0ea691fa9c8d3fe2413a35676ff03ff34c7f86de63e848f3a0e7e07ff3ff6dfe02dd83f887f577f8060209cbee9af71575e5b0ee19a6fc0f4df82da6f8b7eae90fde433f87d866457604e769870c5bd456dd26118290ff987f890cfb79cd1c19e18b61f8f7b79dc03fc4867f01eff8914f843f87c9904ffe7fde433e70c48233d8a732c8ead9e8f2f0ff790cfe76cf7c283abdd30f8b439f16808262bdedfb4d0e7b487f6af83f16f69c3f698b5915df60209fb40feb6794da50ec32b6bda61c316f515f9459fb4c5bf6916f69c5bc756af6d261e7e6d3f3940ff3094f8db3d52b37a89bc8dfa2a508a2b33da584eb21d34b7591de129ed1209ff1209490c4d5fc699ebfced9802af0c7f3b67f0f2f219ea43c673d2708e7da2a73773fd44dcc8fb4c7bfe241004303cde6e1c2e894cd0cd6632ecc67⟩
private def x322 : Box := ⟨(65,⟨[8191,36037,48991,131071,524287,1572511,12050431],[2],43556148252058659773322494285714428765677,136,12050432⟩),unpack2331 130 0x1647288e678b09ca2c7334e9bf31d46cf483b4ced7e01fadc8d17edd410043004103f3ff800219fc22413d6cf9fa1fc3cfc3fe1a8b3c3008200824733a711cefdc8d039f16ff16f2fb88e2fd6775f581f2f7f2d910440473f8b7fa0c3f1209df8c02180209ef9ebdfd1dfc835ef8045004103f0f81f421f0f97fbafc31afe7b0fbc8661f1bd707da9bd0d37871a676b6a6f0f4de1e399a0afc00fde433ff60219ff1209eb7487ef219c054f43ac59603b651a61ed4d49e6a053f35ff1209cd378d54094f9aa6fe24138a9a6fcc04119cb1b91a797b896537f0394a6e1b217e67e5ee839ca6ffaf9ef8280209fde433878dd839be7b539fcf7f790c0104afb3e7ff50fbc8a6be78fc381e43a10f9fd40fe3fdfdc77cacd289bade9bde4325137d9a798bc330e2a79f814e7f4dcff9e7f30e7ffc482798b80f34dc5bdb4e869927430bd633e76987f56fbf8b7da62d599ca22056123959dbe54da6874c9343afbbeb2b01eda716e992716e41239567504⟩
private def x323 : Box := ⟨(67,⟨[1471,36037,48991,49141,131071,1048447],[2],40564891973917588493962324341297,106,1048448⟩),unpack2331 102 0x3cb62fe99cebb5957f98a3addafb537c61f6dc3e1d7974dff010c0fff1eae47d8d7e3d676ebeff0b6f69a48b6cd783ede4a7d8b31fe66fff87c7e1a0d37ffcb12ff40cc2ed10fffca6f41e31184593f7d01531518a214e8b3231d638bded283e9a2d644c2641c0f50a63f4899f80413da634df99770c75e143bbacf1f2e30f8c041004135f3ae5379387cf0fc387cfe26f87e297faf7b23a84b00208b331588082008275d28086008278a280826c53a66075dc5f1916ebf7e1188399f93ae7b4bc8a79da4f4a9cf69961195b9330a6bdef010c094f331685ebfb4d07b845fb4a0f69a0cc1f50a07ac717af5fd6297d2268b76da0b8dd37c2e133897ace0be64489d6a678be2b862d1d953168ed1872916d72d82ed3ea0⟩
private def x324 : Box := ⟨(68,⟨[1471,8191,36037,48991,49141,131071],[2],316913520815414577326317304241,99,131072⟩),unpack2331 111 0x10badad0623213e751c5cb32e9752c00aaa3b5a3b6a649e3de551a64ca74da1879e1fbc8669bc0fe2df2a8d3f3c3fcc3fc48665137c8d37e47fc48a240fc6c3e7cc8271cabff2aabf187db7029ffac8f2cfdb4ffd9cb3c45d646eda70fad3c5be8a91518a60e1e4c8b28a6a3bdbbb4d074c9341db4e83ca3106eda716f36f4f2183a30705c6f63f82e341533e0a9299fca26cfe9b9e02082756d0d62d1f76d619d83fd0b07fcb679b054298d12b72cacd05494c6f2742caac77de15429c48242a929c482619da67c76bbea85308904d525308904d91f1569dc3f7a6b48a7c69cdd25347da6dbfdb729863a6f8ff2808643f85bca546534db6e98a77ed377e54d373fe9bb6ca07c74dffc0229fd07f16f4dc7d36db54e26f1ca078f4def79dbbc0219490e2d049ed229b454f3f74db6fa44d8fb4db653b494f295194d371d37bf00827f41b4fa3fa6daa6520db054ca7f01abcb6144a5bd7⟩
private def x325 : Box := ⟨(63,⟨[1471,48991,131071,524221,524287,786271,9225343],[2],43556152198282416460126660627764748163493,136,9225344⟩),unpack2331 96 0xe9e598ae859cfa89bf5f4e6d695bf69934d2a1b99bb0602181f36d0ad8e42391e7da498086701f3daf6e07fde4329be69dfd9ff16808600827156483fe2453cfe6bfe2453fe00de1ea7898ff890ce1f9904e1cf363f433a9007cdb0d7a18e8b3a122fcda9de1c9e1fc81f081fc6010cfe112090f9870f9b4387c5bfc5abf7c0412398b83f94316c77fed87d2060219fda448200860082294f6cc069be6c7f3c363e1fc03f03fff60219ff1209029ed0fca18b3a5afe2d5fbfcfb40d8b7aa3b0104e7da47a1ff3e436cddc21ff3e2a0737a78e233cab7a191dac77f790c094ed9ab70ce5c1ff8b43f16f7e2d0104fe2dfb48b7f682d1168745cc7d0104d9e567fb416b38aeec0413ed22dfda0b70ea14a15b1cacf6f489b8fb3ca1fa44d8904⟩
private def x326 : Box := ⟨(67,⟨[1471,24571,48991,72073,131071,262111],[2],10141259636776104630954553762539,104,262112⟩),unpack2331 152 0x599c6232c8c839a4d8746063e0a6929b27d36a7d10ed3a1d253696ff2987bca86e6c48304d0a7c3379ff81e602084837fa0661be187ed3e3f69fcd37fc359d155eb42ec96476045bd7334f959733c0104ec6a0fc39ffe00b7f8b57ef87f1bdd71dca3fbf136dcfe076e07a079d3b9a1241a9df813fe2dff890cf0f10fe2d01040fc5bd7b1c02081f8b40413f8b40413f8b402ada02a34a4ff3d4a62785264fda67f0e1fda4fa6f9870d267aa4335272df2ccaf443d4943f0ea4a65bb22aaf343d494ab78eaeff943983ea4a0dd323ddf51d0c3948b5d2b33db5dd8b28ee929a83227a3e8c915977d1b4a536f219e537270f93fe2de436cde5b0f3f6290cde969acb1d90660aa4a50cc154ca71f22cb1dabacc5e8de9b0fa6e2dd8bdefd362de9b8b7294d8b729a6e241332a65290c56ae0782a6522d82a7298904c56ae2bd362da890cb3db94a0fbc82433bfe2dfd0b799ad0746c21cd69cc07afc7369d07f418e6541d6139458cd662f648ab0e2a32a700a82a3728b3d4df3c0433f03e8f829f83c9279e0f639f0bc86738731f0f9e0209f98624339c3cdce1ff3fc3120986de28fc09e1ef219fd061f890cfc10fc0ff98d8d091c3b716ff80dfc1e473f07914fc0ffe11209fc06fe07ff0e60209fc06e4643a213bbf0f0b79da605be5ee9e6d38b7b4e2dfe2d⟩
private def x327 : Box := ⟨(70,⟨[1471,8191,24571,36037,48991],[2],1208962966181587675049601,81,48992⟩),unpack2331 106 0x6b2eb7ac5d68054b2f4d7290b48a69b88fca28c394c61e523fa68c0413a6e09f94a3c394c0fa69e0209e75447879aa40e61aa67bf4c4c041004104462376416b16b2fe66c22f42a9eff0bf7e17d87ed6575ce9adbf1534dfd029ef74dd078c46ac83b302a653fcc0a9ca06623274b231e442627f4da0fa68b7ea83b15917cea835f6785f1d7b367555d83e7fc2e5e156bfe2b6f9171bb211085673a5187cd02d8eeb7d5f80746e148dc3f8a79483d927e04fda6687908de62a1831c0413d369dfd073a6c0fe83c548b8d47e05153790cdb0282e350010c0f98fc467943806af0e9fcea66d2d22149d9cc3a4dace7ed382e3448fd4945340209f489b1219fa44d23f691a99d8c1fce116d477efb85f7ec2c3162f7bc317a14cc66c3dbffe47ffb2c636379b9103f817914ea7c09fa4c303ddad05c61d1bd1e09b454fdcfa4a6e473b4e31f91518a462f1b605a381311912ad912c3cdb43⟩
private def x328 : Box := ⟨(64,⟨[1471,49141,72073,131071,195967,1048447,1048573],[2],340282491770184910459171622813687396913,129,1048574⟩),unpack2331 108 0x2e3b91a7b4de453f381c3bc867876e0d010458fd1cacf0937fb14bf0edbc3cc7ff60114d379ff4de61808600827edb0f99aa17632c3e83f8b635db3d3386786df4667bfbc8a70f9e433fe2e7fc87987f3900209e1f448270dbd18b71ccafbfe2de26f84389bf18fc7b907b4c5b1f563ba2ca83ffbdbf85e453ed21fed237eae98f5d6bf5c23f57dfae7bfc5a0208a16f59dbd7707f0de453c30fe18de1ccd03e1791cf843f85e433fe2433d37c70fc31209d47df50b6d7f16808273da43e7da71ff55c4939951b3d476786df4cd9ee1de45387790cff811219f82a480104f0f1209c36e65b84cfbdff16f3da4f87cf0fde433f9fe18b79f69e70ff987f890cf0dbe7f0e24123e6287eadd3ced316f3da637da62de93407b4f3c867da43d9ec334cc7acf60e921ec1e9237f8b7acc6343e2d⟩
private def x329 : Box := ⟨(63,⟨[1471,72073,131071,195967,524287,1572511,2096893],[2],10889038003712565348457395303036949083603,134,2096894⟩),unpack2331 97 0x14759b99a69a933ffbc866df98a2743db787e0716755c8f3a3ac77f7560209eb7df0bc238787d370d6e8d4a62f471d87e07f1370d6e8ab19fabf6f290d380473540e87f16ffc48257eafffd7f790cf0f12080219ff1209745116bb826503a002090c5abaea19e9b16f354da6443fe61fe2413bda43d36921f4d490f24798b6b50b75ccd19f42c83d371bcca8dd8517e0fffe80453f8b7fe24100433fe2413ff60219ff12094df417bdd073bf8ef3e043ef21987f06f9f43dfef0fc0fcf87c0f870f86bfec3f790c87cffe1e52d278086014fadad0cf2dadb4da4c884a78f7fc48273a6fcffdaffe241198e597d1ded2869b490fa6a487ea8fb62dd512bbda45ba6d245bd35245b5cb4757b69a931bdda62dd36938904fe2d⟩
private def x330 : Box := ⟨(65,⟨[1471,49141,72073,131071,195967,524287,1048447],[2],170141408144893046216055260444546754747,128,1048448⟩),unpack2331 129 0x15bb098e6680157ce9e492936983c0453f4cf2294df9b7fa5b94f84d1209ff01f2954151bcd7d4a4384ed37adca6a4327a649c98082769c3a649e780862a7e7334fce8f0f9d4801f484ff681fed0f0104e0d8dda2a32419eea3806a645707aa0b8de5276515213c328a981f4d27f34d0fe9af218a81f3e8b6e91d919d5fc84883eb7266af34251531a258ba320ddd362d84a2a7890488a16ef7d3716c48e59d3694759b3a8efde053e2412053f1209f6870767b9114b46bd1db7361c7c3cef229540f300253c9f4dc9ff3cf0082008274dcf010c0104d85c60f3418b7740f862f1d054f32782a794e0e532602181f3a1f4d3ff8b79aa427f95485a44f433edf5d18e5acaec763d507e7a6e443e7c7f9774e16e567602080209f56f80413684a71b646acf6457b01040104ad62e10ae2bacf686531acc572c54329e2412b5744ad746cf85df7e9bc48274df120967a32bb0c5b25d85045d0ceac462e85afbb60538dc0a7c48257a3ef094f12099218bda8b8dd83c1e18bf7d9218b63796866572d1c9557db9a1c1d33a27b8d8a277ec32b77f62c0f8785b9be969c80c4b1763b812caeefe1c2d⟩
private def x331 : Box := ⟨(67,⟨[1471,8191,49141,72073,131071,195967],[2],2535311802391098779923196548293,102,195968⟩),unpack2331 155 0x462eba319a46466994d3b4da4500433f8b40412bc3a5f08b3f61f41ed75010c0f9b5ddd87cc6bb5fc7caffaf00867e85bfe9a3ab2c3cd0520209c4df08578bfed229da7bf0d26a3cb46c849da7411eabae8d57ff31fa0209ea2f87fc041147ac0ed70bf6f029e1daf7c23fe2dfd97f73e1e8004139ed287b4d06bd5fcc51b20e7dd5fef00867f16ff3008607e684cf4bfd073da4f87cf0fde433ff7f80b7ea97da6818bd979da61e9357bb4db7ed3ffb196c5eabb07490ec5edff160994f5307914cc9b49a743db7f0a0a6d267ca6d303f8b45c6c3e3f82e37a3fd382e3747ac8ce59447234ed8789aa79d13054cdcefe29a6f3fc31684a7fd7f16f4dcd6e521de43395486b7cedd1f0f3a93f6879151900d26d613c3de453ed2f219e7695b0f493fed27ff7fea69f833d241000a96ec2b3d036362a32f3e0a2a7d1394f03f4deb729a9c09e99273fb4e1d324f3fb4e3f0ff008a008200827e8f0fa9e1e1e927fda435bbd03acc5e1d072a82e3747e5383c86065153431dd03a5a3bd5c2538b6128a9e241329c05b94f08904e6478d0f8b7c3c1d6ee4a0e6da7301e462ee3b8c8caf77e1e16ec4835226ac856e51607d36839d4cc96992d02755f34da0a8e62d7⟩
private def x332 : Box := ⟨(63,⟨[1471,49141,72073,131071,524221,1048573,3135487],[2],2722259974961721880546215532645057657299,132,3135488⟩),unpack2331 179 0x59323b91a7b4de4530e703f800219ff12090f9e1fbc8643ceb6a3db1ccb3b62fd0b2f646083758677d2d0c2bcf407f790ce1b6fe0da180228020802095f66bdd55f6d8776e69abff5fbfcbcbcbffc3f130fde4330efdfd07f16808a008a6d3ebc8679bc0c7b53cc1f4cd78691c2d3e76c8f873cd27c38fcf34391fc847be10fc3f30104da7ec4827edbfda45369f3fda7e06cf57e80fc5bff1208bf711cfe2daf6c1bc33c0453f42dfea24117e1c76b67e43878e62896b89b6ec0f89b6f60db31db9962d8f2c83f8b63b595d071746cc770f87fe19e01140104010412bb0b3a0e43e2d011401040104ad5e60dc3c87c1db870f8b7c30fcacc65f8b797e3b9459fa21e76875e8c1fc3927f0be0a61f88008a008200827c3f5fdf45004100433fe2413fbe8086008261e68721b66d6f83b70e1f16f0e1f92ce963a862fdf5fbfcf6b487cf6da468749bc8a7e6cd29dfc5bf2d303fbc867e99e47369e8349d31ff30f9f0f890c0104d27d930de3cb1cc5b845bb1207e2dff8904e58fe8f5167e181ff1380433f844827fbdfc730afe2daf7abf0cf0114fc05bfc224103e70d7e1c733567e61878e62ca573dad2f219e76b4b4f3db69e7e76cd69ab2d8f294b4796cf9dad316f3b6d38904fe2db31d581c3a4de4321da927fe5a4ff81b607538333dfde453b4f85bda7e1a84663b57b0735243d839b491bfc5bcf5341f2d646343e2d⟩
private def x333 : Box := ⟨(63,⟨[1471,1531,49141,72073,524221,1048573,4194271],[2],42535315533262926952006874454242130687,126,4194272⟩),unpack2331 99 0x84b76477ace240b563d20e69b93c3c5bf3806b32bd7424e85e0f1eb77a3f48f639fb427fd816ffd81c3f684ff00ff80dfda1ffda0dfb39d853f08decf5157c758114e3ba8c47ed410e6dc329ce1fe730104e55a36410e781db17186f81f8904f03f12090fe2413f2ef7f0c4822eff7c0fa1fa8885fdaf81fe3fe1775be143027bb133fb621ab57cc88efd3587f8904fbb10832475b9d41004117eff3a6c08738d8cb7ce9bc8873da36338323af6c8ed460104599f576f9a6f6439a6fb63d9155bb0104e9b8b7a6f8904d80a79e1b4a74ec3f00e7e9b4035ec7db657b07e69b9f0fbc867f790cf3c16f9a6fe70ff9ffc48643e62a348f84ffe3008600827adf5915876094e1ec129e36b1f33d378b74df8904d378b7d6700fb4a6b2695ec6ce129c5b094f8904fe2dd8a7a0fa2cfdc3e2d⟩
private def x334 : Box := ⟨(65,⟨[1471,1531,49141,72073,131071,524221,524287],[2],664615097492435951340397280090032053,120,524288⟩),unpack2331 160 0x8c51d59d0d3b61e43e1ef2299b685273de07ad86dd24ff9b49f879e1f870fbc8e7c2861499ff693ff8b790ea682a79d274a439e129e07c4d8a8d968427e73348aec7234cc9bf3d16e9bd3f33382fdb8073e0f2190dbe7ebf3242a19f4500413ed27ff6684833870e30114c3b6fe0a30f9790cff016e53698c04300a76ffc95ad03304c8bd7df3c05a243a2b2ea080156d8a8c1e00a07c9d37cffb493fb4090643ed8120d8e053e0008200d4bab6c07d2ccc03ede4546a43bb22cf2709645d4330f16c3e2de44b33056dcf41c52ccfbc9096676bd5b5df3e830cdf61ec730f791cfc0ffef2190f6de1e1d3693990e2a0d8c1151ad3fa791c54f4151b9afa94d83601a6e70004125336a064f4db24d0ffdff0cf0fde4321f5bfc699fcc3e7bfbc8a0082537f12094db24e7fe34da7e74787cea4f0f6d213fcda1e0209fcb4790cf0cfe785a79eda0c5c6ed5e02a9ce8f0aa739fcd5033e129cff4d9e0219fcc0b6233ab0cecee81d9859307371a1d39825d473694c2f2181b4a7a0b8d3fe536654030f4ec533df0284e1f3790ce6a7fea093de433b4fc787de433b4fe60209fde43253e604ed37b53bf07914fc0fff8904fe03662376450b76fc9cb2655e684a7a2a46ba188c226743a86474d8b6129f1209744247306e9b8b7e5933df4df120999523a3728350e9cc12cea04e5bde053e24121fc4826cee45dedf941fe85a22d0be1ab33b5dfe85b5a3c98cfda605a259cb1dc0962f77e5b15dfce85bda702d⟩
private def x335 : Box := ⟨(69,⟨[1471,1531,8191,49141,72073],[2],151118283449049058481319,78,72074⟩),unpack2331 113 0x2d1da9167d0a25412f120c523664d28b3e0a7617183e43ff804fe11fd23f7b4b6c153f23cc0539bfaa8207e6da05363d8e00867b62a371087f3c8a439a26c807ef219876ff785b7f6916873e4f0f0f0f16878a9c9c3c54e64ee7a6fd43e007cc5460e1f3ff8b76c0a67f6814e669aa07e27b537e21c043308a8c4836d96cdcf04e0fde433c2fc022802080209e1fe873e7e1e2de553f449d094e6d80e74dd8086df89c1f368d8c1ba33909c8805422cba2ebd4a628213fef239fe007da63830d270806936425bfe00df698ee7fec1cfe273691f67100e93891fd3587f890c0e7d6f23045d5e0357a6d074dd0188cb3322e74edec1151a5040f1cb2880f9bd44c50442b728b3be45b9430ae3964207d3148b7fa0e516f2181151a52a9e7cf4ca9890c8753d18504e646343a998a2d1e0884e8b20f0ca62df3587111733de045cc3118a311968eaa0a7cb2df4d6914f4d6de6fc500140f93a6f86053e9da6f0c3ca2c1fcaeeb2eab0fa088c594be9b4096c9d1c61f41d53b3264099b0aa7ffeff⟩
private def x336 : Box := ⟨(68,⟨[1471,1531,8191,36037,49141,73727,131071],[],81130416927737307760892030298643,107,131072⟩),unpack2331 131 0x62e36dd938a8d54e213ebaa2f7d26d264836595329a3c153299fcaa69a7c0a79fd373ff8b7d4940ac3c1a4c5896e2a32a2f458e26f4d2660347027a6f1229ed38d0e93f3fb4e2433ced69b82a729ae60a9ca7cf954e9bce053fcfa6fe7ff1209ed8b8cb92c53f51366a9bd26dffe369ba4f9f29bfcffcdc30ea14d2c9bfeab7d226a5bf69e7fef7ed31bf69c48607f890cff11db08a8c538e2e37caa5730171be553cf300e8df2a956f6b4171bdcfe6a95cd522e304a7cf8a9171b4de702954fcfa694f9fd37cf6f34d8dd2536ce7ea8bc3c53ea603d4dd276ffce0369ba4f9f629da01878b45c6e535cf83a3754a70e5037914e503790cf529a5161eda0b8ddc458e7489ac8e7ed3e1e0ff1219e19e0229f78b7efc4827f5203e7cc355394d0f6c9b49ede1edf8e051534dfa48d37d2dfd24d7b79a18ffda44867fb44c69be376a6cdc846ab71519517a42a729ae60a9ca7cf954e9bce0536fe7d373f3f0f1219c87b6379ad0746ec0f7cd5287b314fa89a3dd937498b1cff9700ffcf9ff9f9f9b68e04814fdbc3fe3f64da4f9ed029e3d0fe2433b7ca460a7f791469e7d90e1f1209fd34486527a7cc9b3a09cdb4df9c39f91cfee0a82e34253e605153e3da629e3db74df1fa6fe7cd378dd314fe7d37f3dbc4de37db1719773171be552b980b8df2a9e7980746241bcaa38046c6aa705c68d⟩
private def x337 : Box := ⟨(73,⟨[37,487,1471,1531,6143,8191],[2],4722931238853461609511,73,8192⟩),unpack2331 181 0x242df6b61d3b9122c74e3118f4686534171a12914ea6fe1e1fe1ff81fdbc10f89518da29b7a6e43c3e78086790d53ebfa00ea787fe01ff83c8661d51e893fa6996ffd34ce1c36a8e7d31f0f9bc867f790ce1cda8120db74dc7ac25223f4dcfdf57fab80540357961297fcd85c6c0c3de433986c2e32dc7f2c2515798b619f90e2dac33c1ea584b3bf21c5be6387a12b3aeb9e4237e8b36e1d65fe8b35029ae394920cb4337190958ae3cd0e3cffc73ffed8c468cf5ad0fbc8607291f3ec2e35377cfe6d26d35fd41166dfa70e7b07373f87f81ff69cfe07f80827f691218d3db998f062a19206d9a6603470678787ff41e5519fef5cfa26a3845bba906d3f1219fb2f9aa7e4337394e1db9ca120d8188db55b4818bc1ea78c4ef699ffdfb2355a08b2149c647cf32f3171b0ede73054fe79e5386469bf23fe24104c91c7a3266107191ba75411626fe5e4303f5387fd201ff693f0db9a1ced369ebda61ba477223718c468c7d635fa7feb1af69e16fb4c5a2476ac821ced3e16f69f1209da716f69c5bda7c482690387599d062a372a9f1e2a372a999648adf4afc87c48250967cf71fbb7cf0fe6dbcf860556270c839fd0fe629f9bf387f9fff3fe6e3323591311b24754c900ea5abd68255d6fc0b57dbb1862e36d9ac1235785baaae48671862e36d0ff6e86b0ccb0f6c3ad914b89cbd7f063fb2c0fe44ff53e40f85e4339ea7302d8facb2f91659ff48e66fb62fc95c2febf78b8d5f1facbeb0f92b82bf70ff77311a3b5bb71ce1f1cffe39c3adccb070bd7859bfbbfeef628bbc79feb47c56⟩
private def x338 : Box := ⟨(71,⟨[1471,1531,7103,15583,16381],[2],9444887555207033315097,74,16382⟩),unpack2331 127 0x3fadc3b6f6171ba6e3fc54cda3f9c32787d3ff4d40fc00f836fcdb8079839c50fa3d7b50ef6ca57933875dbf24fc3c790cfcec07ff41876dfc0e1d63cae1e30104e43da687d07f41e76aff86db0fc54621f62afabeff539a03f22adb397867df4e23991246745a3aec495ec641ec1cf0f3e60f62ad11d1eb81ebf9f617b7f762c9afeb28aafcfcc1d80f0b48a7c23fe2df843fb061f859d662c4872348f5d1d5f74879e1f97bfb8d408a079f68dfba0d7f01fa0f845be60f67b1ce61cdc3691c0104f0c60209e187ede6e3f067e607ff3b055b1dd7f975fafb0f1f9143f41fe4cc3f16ff41f59f92dc6b08b99750c010c0fc3f94465ac72d92ce19f2cb13c96dab23b26c43373add90bc7ee5fdcf62d68b5878b70f16f481bc867cb4c13f3723a324ee1549ffb48a439e821cfb07c3bc867ec13ff981fe4f513672ede60f5390f307d4e4688b7242e1be9005be18b565662cea9e683e5b663bfe2dfd3fafcfb26108b7062a3795459a7eddfcff⟩
private def x339 : Box := ⟨(69,⟨[1471,8191,15583,48991,56821],[2],1208930902483727546442909,81,56822⟩),unpack2331 97 0x8f2eb591d9aca26d64500413289a11a6d87f318ec5be560d83299b5d77a96991d9b0aa14d043f36f171952a3e520db0ed29fefab0bfb00b8de8f6ca268ae1f41fb48a61ec7f50a4c38ff5404330d2435fe2be1ebec3a1191bf7677dbc2afd83299b60e5282c26167e9ba05c7558550a6821aa148b784b7162ce575ec90a1debb5be13a0fe43fe587f1e75fe360a07fff836ff069ff2f73c3fff23f836e1f790cf0c5a271e9fc3401fca0fae3e141fd073e98f87de430a7843ece4bf0cf257fa0fe8004100413e11404100413e5971e7a687f4d16e2ce41d9302727ee686a850313272ca28f597d75e1d50a0b7d921331f96853e3ca5f289a2df289a2dc9096f5ebf718427afc398⟩
private def x340 : Box := ⟨(66,⟨[1471,1531,8191,15583,56821,73727,131071,1048573],[],42535319779968497080202920051221378181,126,1048574⟩),unpack2331 113 0xd503f25b35a7e52c1241bdb9992dec18b8cf63984a6f639fd07861fc31bf9def0b6fe10f37b06d07837370242363873b74d43edc0f1f81e30104f30de4530f27f08b61f16e1ef219f57df3543ce18f721f1efc2361fc48261fe7fa863e7e8ae12a180746171ba98e24fd33c9270e83fa0fcd307f9d30dfb42887fb47ef0ea0f0f07f6850ffe613730ff323f80dfb6d0a63fe954a47e0cf94687fe6296956f84903ed2f219fe691b241bb0796c906db03ff4e607fe9b066b479e07fe9cc09edfcd3ea1fc7f3e8087cf0fcffc05b0ff73e7ea443fe61ff9ff08904f307a8070da453c2db010cfe2df0c3151b9e1e7cd4f80f7e7b7d77c1ec7004100412be3008600827878f219f0f06c126d8d8de7da733fc33fbdbe7abefb5f3c7c5464ca9f12df3846f6a4e03d87f987e71bf2d3f387de433f8c0218020819ba929f3f6a44df3f969f9fc0fe61f3e24321a9e66eac3a34a0b8d920cadf54a6f373984a7ed236d37e5be1f38d⟩
private def x341 : Box := ⟨(68,⟨[1471,1531,8191,15583,56821,73727,131071],[],40564958071558677440867655424297,106,131072⟩),unpack2331 98 0xe1de45293b699896ed17183e8a24db69f296f3d311a2a4d61cc2cf829e2a30d8ce9d6fcded1252df8000209fc2400867e02dfda71c03fc7f9e80010cfef219fb443edb044d3429ce1c668721908db7b3829cde1d1c09f30f41338090ff73f9eb9ffc48607cfa837ce19a23c13f0906c2c13619e1e663f0a86361b8668c14f6f4873df94d0387969c906e1c9aed0f83f3748a83df9a67914e1b6c0413f03f3f0de4321f790ce43d6ff4dac499687f91219cd4f873824e2a379f69cffe7afde432bf31ba4a6e96ffa9cc04300413f0c4866df0e3e6da7ce3e02a31454d2dfe35db489b9ac3fcc3f8df969c6866f52523ded494d1efcb4c7a1f8d481fc4865a7db91fe7cd7f36c8fd2066413e5a7e6930fe6093f1beda44de7f369f3f81fcc3e7c4864353cf4dc3028a9e2452a9029e404a7e6ba6f91f9bd41bd37f387e3761d1a0505c6dc002ae6683a3738e7ed17183dcc8c6f8a83a35738b8d814edcf68b8de9029c7e0a8df4054103⟩
private def x342 : Box := ⟨(73,⟨[487,1471,1531,7103,8191],[2],147594847968358350363,68,8192⟩),unpack2331 113 0x6166b628eb402af975b5b22aa8e00d5f334456d150746fc9d494dd0fe34f5bf1a793c3d00b8db07e1ff9c00fc5bd92534a786d229c3911fe9e4336d314e67e1487c5bfde430a7c0fa6f9ff940433f8b43f907fc38fe515283e16eabfa2ae2a379b40f0de4303d4f8ce70f508c6e323812b7a33fe621eb35fdb50e0155ead229e16914d314da453a6e3ff3cd32a5406515327e9b27fdf0104e74ca9cf4394e7804139e6d92c807d36171845191d16812fdeceabc7aafc2f229f0bc8666ed398e7e71519510f14fa68f5373f6f69ff9ffb5affcf0fe64303cede98a6e7f9f0f8904c3f1219ce60fa8e01f5337161bebc7eabead1cc4207151bb7505c6587c3f17571761fffe0c7e6f05088e9cb3f0b37c066d81b7ff3354145bda98e639afdd010c0f3887f3c7c3bc860241d1bc6476682e3118c543771f8f3ebebc38ff9f69e22dfcb8f9f9bce6d6ef0ff4b339bc6ef1ed⟩
private def x343 : Box := ⟨(75,⟨[37,487,1471,1531],[2,1],281588838349941,49,1532⟩),unpack2331 151 0x1c22a11e42d08b3cd28520529419cd8546a601d230fd3fba3e141852833d662bbd2123bb60dc6e5aae29e0798f59db0d2410a660a6060a8de2a56c529210808a8dcd4cd86e8d2535a453c0151ba97937ef7cbec906c64d29c29219f361c2e8e7521fdd217e1142211e7334314869219875d1e19887740798c7ebc76c127f7f300157a6439d462395321cd353031a7e631a18a74c9609f46fe5e98e4129b490cd36dab1bf4904a988a5473bf5dfb6311a1510138a3f46b5f3b6f3dac7565aca76dfb5ea0be91d75836e9027950731dc8a869d65299233aaa638b6cf6b70f1fb9ba629f87f0f8da1e6dbe43b664ce3bb7f2570f916ff2bc3f22decf5fd130bdea1d241004121edb0e5227f6d3743ca736998f2be0553f88b1d9f55948b386fdfcfa9c343856453e5f87ff877fc5fe1fdd10ffff598ff9c3674ff70daadd58ef565fe6d968ecd6cefaf9bb9bcdd9be39ffc72da2753bc07fa8f98006ad629aad89b5c782ecd00555751cf464b764531ceafafc22cdf1ebd6cdeb55413c76f965ebbd7608a3aaf1e174628dabc1386211dee8b8ea47⟩
private def x344 : Box := ⟨(71,⟨[1531,2663,8191,15583,35311],[],4722560104443018436243,73,35312⟩),unpack2331 116 0x11ed6472acd96873f02c8a76f0170521d860505469bda1e3876282a347db4c92f7cda7f799bb2c70dbcc7cf68470f05c6def054bdcd81429c546c71fbea78fc1f6e3f7a9e03f7490a1ffbc8607e07e501048729790c29e9a9c0209da73fe9af2189be90ff9da1f87bc86439b9be0a7c287e7faf21c9e1e2dc3f1209e1bc867cc31ba485b7da14ffcc546ec0043a83a370846cf7cb454a1d241b7c8d8dd4cc01878e36f30108df48e21cae69bfa0b429d6d7ef1cb50e7f0348e7d4e03f7481ffd204ff99a5265b68a8dc515e6e75037b1c86930fcda687cd0f512210f52903c3a9481f69c9fa4b416fed05be75031e1497efb47efb4a0fb4a0f698fda68398a8db29f0fcbc866d0c546e21f6e5fbc2d229e436914db49a643ff16f9b4d4fd43ef219edd22de6f40f51221e5a73f0ea520786a4a47e91347ed31fda5006d1b1b917180e60ea4a7d7b4febf8b7ed22df6d22603f2d206dc2903f0b6f98d8db00b8c1fe0b6f6f4e6e087f1c8c3f6fd2566845a59b300fb30cdedc08f074076f2db876f3fb8f43f⟩
private def x345 : Box := ⟨(73,⟨[487,1531,2207,2663,8191],[],9224603346464520299,64,8192⟩),unpack2331 110 0x35cad0e63cad8a6a7b5a24b4f691ca4f669185276c7cdad2110f8bc0949d35e473c6988a8c4e03637ba84fe9b84c0413f6fa063a6fa47b1cfe2d0ff3eb81c5469f0fa91fd247f4cda4b443e3fa48fed1b7fb40f89b8b8dfdc3ebc862a7a43c2a334d262986c669e6cd198d8c7c398de431530ecf94d67e5365e5b82a334aa7fa4aac8e6d35a14ea487ed07560fe8004139d4595406a2c2e3574303295a14e9ab229f68fdea8d1b4339e1401f6d87ba3f4ffe1aa4cc07298e1eea4c1edd1b0785c6cdaddfdc602a37b66b305a14f9ad0a34fb50e75012741852683f6da6db498fe5a63c3c70f6dc3e3ff6202180219fc5bf03661b61e5efe8002ae1611f2b4295d6853f2b428903da453e1790cfda0f449f06dff201f878f229c3a0fb7c0e7fc807e1e3c8a79866f87837fc9b0ed229fb6fc2dbf90d054e64dcb6ea94dc94f0b0fe835db32f961f60c6d3db8ed0546f4db68⟩
private def x346 : Box := ⟨(71,⟨[37,487,2207,6121,8191,131071],[2],604469746588308316749549,80,131072⟩),unpack2331 97 0xc8a04f319a08b732990d3873791ce90341ea073cf7315183f3f879cffd839c3ed99ec73f6dfe02d0fb48a7c23f87f0fe07fe5ef85007a99b9c8eda40e6ab70ac8a7a81c61b6d398e1a4c7f68db010cc3fe1ea791fa408c043137d47ed2290f36df48193ed39ff9d809ff80076f20da181e2a574139e141da903cb0722a36d87d7afe5a6c8eaaf5f612cfb5910fe47cdb87e1fe1fcf6c03f69a05a2751597eb096537ff4df41c4df414df414df16808200827f418e5956c7274b16472df8e5e045a3967fd5873d18485ba9d0721d4cdc81ed48143672accd9eac0394ed31d37d062beed6c08ba559e580fa40a0adcc513be92141c3a0e3aaf6409d40fe45460da1ec8eaef8e55bbf8505902750636347336fc19d6dbe62a32dad31b1a399a6f6f7ff22dccf8409c9665dc53c8716f6f062d⟩
private def x347 : Box := ⟨(70,⟨[37,487,12241,70621],[2],36029404070159967,56,70622⟩),unpack2331 122 0x188dd48869b4d6452a81b6f4231b818afc540b0d372b4280209c2e8fe62a81e683b729a18d3ca5066d866f157afba386dbe1d07390c0f89608b24785a1f3113a948b1d396150b1743a32c4690d92666d5d16065745b9877b81f7a1ffedf1a6821b24ff87cc570912ede34e2dfe2dda78c30d8730da6f69e63aa8fa40dafda348a34ea738fa40c9f4819fda733ffc043c3790c29c34391b1b334c3fc4a0c69d2433a4059144db46c6e04148765a14f974ddb769c6002189be6d323dd78ea5f0f96d8b8d0d4e542ce91caca19672885e90331c755ed3e623208aca30fa0c7910904e4f1923127669ad0a7866368798e1f94181c8a607409b78098180209eabd457b5b0f98a8cd7b592992008200827f300209672deb8524139399dbe9209dd7580823162e8082704904b4e53012bcec0e4131d4a6490db96d0e79885d4504f2ddf809209a4c21a7ba03f1a6fd073a0c699c8607490c4dd2413b436bf75f1a6da17de1acb⟩
private def x348 : Box := ⟨(72,⟨[37,487,2207,12241],[2],1125966706543989,51,12242⟩),unpack2331 125 0xb6219a44f22127cd5be8ffb5d9eebffffb54cc219a791896008634ce4122b908b21a4827693de9209ea1bac6f0a4827a86f0e6d6bce69e52413c687609d464180219a3104f2330400aabb5414d26c03d807e30104f5126fc1a4df9a5277e0d2727da70d373ef21984a6f21929a6ec7f5137e1f9a93807b4edb2968a9ffc8a8d699f0d4f33fb4db7e5a2a5424151ba9a8aead7494a14499ad2be081d243381db7a8a11cf6b0481d871a7538e149c653b34e6ade4314c9652a0a2fc6be6a729f3529609d668a6237304ab1d27fc686ff98e4eaeac371ba85bb57ff5ffcc4b18a6459e9229c1243250292194da4867a48270e3a3c1d1aa7017813e1d8634ce833824827a0c833d24303f1b63965afe5834f7407a9e465369b6e9b6f91aa7c847a8521a85ee72b3a1d5b0b9dfaa9f8663547d4d1f29419a6f31f360906c6ed9a6f46229f0e831a7490c010cc292180209ec92c1398867e77e5b56ea3c3b687b587b5⟩
private def x349 : Box := ⟨(73,⟨[37,487,2207,6121],[2],563029344886509,50,6122⟩),unpack2331 98 0xc521922dc6e352b9a7836da87386dbd37ca0d72c3c2d229094e834de803f3791487ccf0ec2e37303a6e2de07b61f83591cc35a1c0104fe638741ae707b00f7400826de0d47835914c35914e1740082785a4521f41c36dfe04a76f066cc015260985324f03ffe92090edab47b03fe035757aeb37a58110c73eb229e18e2a3118db72dc29cc3691ce9ae829a6cded682e379e84fd3d44de7d7b4de473cdda0187cc86d0e910c3b6c39b6d473526007ce0f219b668690ff3686686a14e7f489b3fb4ef2181f482d824f1f685368fd35b653b530a8dfdfba03d41d1b8a1a7cb6aec9619f747f18783a036151bcf4bd824df804300413e5a63e1b6f0f41f9676e99396560ce98ef87ff76cdfb47f97f529d309ec4c8522b19867a6419f52c1313204⟩
private def x350 : Box := ⟨(70,⟨[37,3061,15583,16381,35311],[2],2361251160019271028573,72,35312⟩),unpack2331 115 0xbb148b38f291a43f23aa73342f70f23f9847c3a0f21746d0efd87a0f21b6e1f40b47a97fc85b7b5a7336f829cda6d81e42a93ff4d1efe03df0e24117e2df498738f6916f4819fda743e43790c241a2a370a860ed1c19b4e7a5b8d8c1ce6c7f0f12281e62e350fe03dfc06edf80df0de43153872825a3ccbec3b7916fd5ade1747863e1d075625bf07ecdf20a30f40c5f57f81b7fdb43ccd0b6aad47c3b35e5e1f6dd52603024bda6f333f00867ae76e0c3cec39b9b5781387941e1e0b7f43bfcc7f41e654ba89785aa5e2b7f21cc70db61f9d905f60b0f9a0fb6fffae6ef693b6780a8df3b1fea61e0f4253e2453a4849c3ef2181f81fd0db9b4d6ca70f61ea6ff23053ff35ff4d7fe931fc31f64dfe48f3e1cc3f648ffc3dfd0f7862d0fde4300431a7f287ff26349e1cfb429f9fd35e43153d3703aeee93c61f6df00546f6add9e15d7bf6cc17cf875cb⟩
private def x351 : Box := ⟨(64,⟨[23,487,2663,524287,1048447,4194271,6267367],[1],332307028165909443616065930984252429,119,6267368⟩),unpack2331 102 0x3390f465e734cc579d70ed68c9e116a1ab5331d87e2de1d07386803f4ea28b4fa0a37199311b9d0d3f9687fc31bf6a4fd7edbf845bf68dbff1a07ae311ac7434eb2f7a3f8b7e12b0276c7ef97187fe800410041004119e15fc3ff861fd27ff84a723cf0c5be16dfc21ff8d0ffc3cc3f16fc5391a770c0f696dfc283c3790cfb4e46f8af41167e01fc31abc79c473ce1379c3faf1c1f845bf08b7e141e18b59890ac33ec9287f30fba709423f490fffff481d27807b4f41af6f5fdea27325c8bccd801046464ea3b69db7876914fe5b053c3ff85b7f6916e1e3fe63f0b6fe116ed3de4330f79140fcffdbc3ff90790cff20343cf43f0790c5e120df4a770e3f0ff0bd92b03fad3a0f2c90b1751cc2f5d07964259debdfa4ed3fa4ed21fb4f03⟩
private def x352 : Box := ⟨(66,⟨[23,487,2663,8191,131071,783421,1048573],[1],20282419461339883813706049853149,105,1048574⟩),unpack2331 97 0x131190c6ac7a32751ce2c5939a2646d1aac2343a2656af311a61e8137ce60104e04ac404138f503808207e2d01040104e1d48fe92f7da36ff681da7d0784c8aca29d4e91a30eb228bc90114010401040104c823c8c6e359c64e859b4edbc3b48a7e1c0208022802080208021802098798fc37bfa202180209b4f790cc3de4503f303c303fe2700860082079db43f0790c5e6dd3b873180824723d196b1d0d3db34cd6f0cd9739bfdb7219b7be0d259d79f8350e0082008200827d83f75e7aeffe847fd03d7ec03f5a7ffad3a0f5a741eb4e831c9d32586949e8293b4fe93b487ed3c0f209ebb69093d0120c530e603df629ba487d78ac5abd3f137d0537d057b17431b162c9d4116ba5648742c938c3634546821f6916d63d9fe804ed32c7e02d⟩
private def x353 : Box := ⟨(67,⟨[23,487,2663,8191,131071,524287,783421],[1],10141219402108869544644487088031,104,783422⟩),unpack2331 105 0x1ce8b913c687334c0546f34b7950dcc135f087cfe90da3053c399fc33f0791c010c0104f836ff016ff0890487e4de92d0ff69adfda4f010cfc16e9b37e1ea9f30005464dfc3ff8b6273a2b1c9310c6f6967344feff0e67be141ec6afea3fbad1516f97f0fffc00ee9ea2b7e02d2a1b1b18546801fd810ffffc950d86c07e62be1b48a78663c316fdd1f0a0f870ffcef7dd1f0a0e43196894e8780154a61cdf5fcff83c867c184c0433f8b7e0c4ee9248343f8600824a61a95bebcaf32b42ed098b755fb4fd9d85916bf3f69fb16117a7d8a61fe530feb308c7a34329d453096ecf920dc65d655fda507da45ab278cb209e7434c0546e64fd4a4691f69b6c3f1808a008200827b4b6fb4db7fdf85245b5c770cac75f8740b708a347c331c3a0f621186c6807c38b7e58cf0e838e5b80d55dd5ca34e68aead79469e2d⟩
private def x354 : Box := ⟨(68,⟨[23,487,2663,8191,131071,391711,524287],[1],5070616173448844744016610075221,103,524288⟩),unpack2331 114 0x1d8dd1399e769c5b5abe07d59e90448ad40e22e4eb2380412ceac95fe83fa0fe2d010401040104c29327f69f808270a487d7afd77a18d12b2ede264d47088632e661ccf3cc2dbf83496008257e7e0fde9b41f4d16fb847af790c0fb6c04338741ef00ffa0010401040104b1d1764c7fa0fe2d0104010469fa0fa9821fc5bda7168055d2701ef35a108de47067cdfa00ded2363798f0a4f603cd69e1fed151a07a6ff0ffd86c60439d2b9223967a309ef4008e00862e3b7f69a0f69a0e22c391e71179c913cb42a47871ff880860082787fcdf03fe99d2ff41fd007e5b7c3a91fd25efb46dfed03f9be801808200862fdbb31340fdbe3451fc6940462d8c8632d56bed3ffb487c6c6151a087da45bfcb8fb4a0fe83d4bed341e18b44eca67f80b7f016fe02df4555ec2cacc19ed3ffb4d008e9593c3769c5bda716f57923bf577⟩
private def x355 : Box := ⟨(70,⟨[23,487,2663,8191,12241,131071],[1],302233623845197423322373,79,131072⟩),unpack2331 232 0x5a396c4a949b4b6e1d87cd5a18d8de46530dfbe0dbf696914fdb7e1b47f819bed21fb4600209b0a8c1f05611b18906e5510fd26cd23f669cde5f38fc2a38a8c05057fcc769b50e70e63f985f38c04300413da5b7c36daf9c7e16d87e4a769db91ff0234df3b7f85371b98cf3d65de0219d69af61d010413655eb5b9d60483739beba4d9a7fc5460da30104fe036d53e426f5977d7a7af4d5f4fc1d10f823c6c043004104311acabebc5988d5adce46908a8de9cd2de936687fb4e405f9ffc3fa81260209ed327fe57fdffc69fb4bc86786f218bf3ebf96e6fc0790c54f309f290edfe623648a7234eba2c253a1e4a73064fcc2a21f412986a72dd8b8ab0962eb1b14e1ff8e4aebc5adc729e9b49a0a6fa0f1b1b801fe02df5cfc283acc5737184d6a07f2644beb87f7255fb593a510e78501fa0ed06c6f1010c4661e8d14fbc38b715dc7b4f3fda78b7481c7d2066d7ddfda76e07d7afea07c0f481d07538ab439b4f31a40da873b4e5b7e18c3f41e5a71f4968dbed398e3b4e5a369ffd205d01a4b0f6937672accc5801569162bed36914ed3a0f699b69db72969a9bdd234d07cb1dbab8ef94b4f65be4923188d86514810f46c94c838ac74f6463653a85abceb69b6f32baebeb0fcc7f31fcc2d06e32f32867f41fd05a7cc5a7d07c2829be83af5d37370b530ba6fa08f4c249fd057d4fda662bd30104fe8004118b27d4448e8bf0a0ed3bc860749d9a63ba5fa4e0f218154484e37327728d37bda68369db615449cdfa8ed62d477c3d45f104b778732c86a7393c3539e783cc93b7d7a40a1fc6943680a8dc271ad3e85b01f0d4e79a40749cdb0f7b4edc91e1b63df69c0fed22dfccd3ce7f99a791c08bd1c8b55c7544633f2f0cd993d3364649e8d4fbf80b7f016ace9cb8b593a96c5ac5759d886e35760a8f2d8540546e7db9ed8a8c1f39f9d4e1cfe75039a3813c151b65a1d0ce99add1988c86b176b77b1767f4326e322bdb83fe3965f538b0fe2e2d⟩
private def x356 : Box := ⟨(71,⟨[23,487,2663,8191,12241],[1],2305877149370931963,62,12242⟩),unpack2331 320 0xadd4a2c9e2ecb449f747689209e0b23802089be58769b5fa896c500413873187c6a1cf3a8f0ff86df9ac73f6dfe346df22a326c14e16d879fe1cdb7c23fd457804130f3a39842b7975244f42f5f0cc6baa6b8522c862f2a8600824752cc0be835ed3980104ed398fe63fa001044274558530baa639da731da7300209fcc72ec623cf8506176bd7f2fe6194f634a80827f400209f30a0f850768727fc690ff2d21f0dfbe6141f0a05ee184b3e85c8fa40ffd207ff0a0eb8b5b0bae8dc6e628b3926d824a8c293ff0e622bd2fb4d070e800413fa0859733dbe6141f0a0fe83fa05de3bd95e115fe800413fa0aee0a02090eb22986c3eb2290f2e8d26d283cec1a0e439bf2d83871fc1b7e1ffaaceb5ef5f32ae8082008232a3e1f16a3e2cdaeeed765afca489d8a9eb520209de988f3fa0afcbf9133c1d873b5e010c0104e1cffea9f708bd98587c3b6fee8010cfe638741d49f9836f0f1f90ab7f027f380b7f016c3e30edf26e5890e94dc65bc1dd7af8731c398c458d6f60db7dbc68adf69a0fca9fe34cc7f31c3a0f85007da4521e5b7cc1b7f0546828f2666af74c04116486309e9fb88b1e61d8a7e141add010c0104afba808607f3f5e1de07cc6be7facbee9df30cc63a8649c85241354224f2a3d7b3babe98af75f28ddc3cc7866385b6b7a58acaa38a3b769be63fa0e58aa0a75ea02080209d15a60209d0a9efba34dba00413a96bdf5879b6f68799ba2aeb3965f000abe0ac8e7c0ac8e0086769cc61ac8a7b4b48a70b6f81b6fbc1fbe0fdf77f980fc7f740412bdb853e1980f9def85024c0574339adb0521efc9bf401e7fca07c6053e3f69a0db9b833047359148735b14c35a14da036379ff83a004103f8fdf06d80867a2f8741b7838fc5ed1e1db7cc3b4df360921ba3649e81ff5ba94c93db894289304914b4d28500410043004138d3ae06438461ae8270490ce7b04df544551cfbd6f6ab647cb4ffb0f7b87fd7857ab8569bf82de5e2c61e1c774bea81f884a07fe3babc3f81e902dbeef78dacf56f0ed6ebb24866f76518ad8594870d6ea898e1f82d87c5b490e62c5f5ec2d7f98682bd970f316c3ce2de1cc32b2ba32867986838e250624c024866649806dcb2fab31dafd2406831ecab63a24f9191d74b14901cc2c23165fc1a0⟩
private def x357 : Box := ⟨(71,⟨[23,2663,6121,8191,15583],[1],36894680738451384027,66,15584⟩),unpack2331 163 0x564118a469db82b839c3980f3b50e7c1b7878c0433e7ffc87f87e5fbc127fe16de1a48fd8290a7e2d9783385d0020851799687366dc5a1c49ada8938d3dbfda79de493f016c353a43fb4e7afc3ed8724f69e7afdf07ef219c0f620a9e602a31f4de909fed000fc5bfb43c04321f790c879b007f289f86f229f0f0687f21ff94378793fe1790ca6f487fed00fe2db4f6914da79ff69e5b7e1c8ca7836e9be3e7ffb4f6d85276cde6db8b829f80b429c2b429fd07f31cdb0ff7edbc3e4df80e8e70c70f98fe141c701d19b8e04d4da48a7e0591ca4ec0b6294982b4293c7da7fd255685369da453b07c8d37ce3ff7f0fc8d379ffda6e80ec92ade6a732de824ed8c349b6fb4f23e92118086008207b25067e250670490ce706d4c26d9b187b66dee1cb48a70e63e62a3076fa86931fc85b6a9f21343499ff6916e6c8460e50ef12de4116e4ebf6e7facc50ea23216e74a2473320f22a36c13fe4546d832d656e500fc59caaf8753c1ac371b8e4ec098753c8d5b67282aab476af0fcc48261f82d87e712090f8b7f8141ad1cc2f6474facc8eb1dc8c8594776f37003a891cc67aad1ddf0fc8904c3f1209e88c84361f890487f1209fc0a0ec8576445a32703fc7005b8acce13be322cce2ac741168eb5e3a0fe63d643b58ea6b7209c8bfd069837d9dd7f8dbb39d89919de09e31e8c845a1fbd66dbffe835b6⟩
private def x358 : Box := ⟨(73,⟨[23,487,2663,6121],[1],140768253121533,48,6122⟩),unpack2331 223 0x6b910b3c187d6473b702b819c86db60a43e7fb0fbc0219f06d86df9ff6e530139839c7b781e627e6a071e0938fda5b7ed341d8546e04906cb09ae5234d6a268b098371976cdc8c0a71e43f0104fe63d75fc1b7f06dc3b6ba454dfa137fb6f8e43fec8b13598aa7fcc005403543a64a5234f6e570339b4b087742f61d5803ed404303f401db356c73f00203efde18ffa087d07e25867a48270e5fbd1273426d86c6f814e87b6fb4db7fb6ca787fed9b22e0a7dd1fc06dec2a37e021f9dfc6d09665df591c7edcff5e76a25fb20945fe83f98f0cc07491cf490cd487210093dfb6a458afcb4da453e141877efa709836fca0f1a76dfc69c7878c389cffc691feb9a3d24330e5873530c7049e3f8d3feb6cd6de9419e9219f80e80f9b48a69216914f90bf7b4b6e1edb0fc7f961f932a7c0a8da73b47f503978a787fa485b7a4d80546fecf46e48a29da423c5d047358522cfecc755a14010c0fcc008670ba3855bf25a808a7946c0413cb9dae5a808200822f9d4ce1be10df04904311ab02cc74d75a678d61a58243cdf14ef866004132188cb0ac090ea4825333c6d5debd1013e6c1a7ba0293c652d3b6e9bec653aa8f34a0c69d24338d3cd8769439aa18e008270ac8a5a7cc5260c8ed3f4df29618d3a506073615b0d2c300430127ffaddf9b049d4d5b0d30335347e70086024fffa96c5ad7de759d96e8c5aa827437135b4c46ed2a8274b5e74b04e1b56545ebc6e32431cd8908b382486076e0d8cba19e4337e92394dd928312705a140151bcd4610f33769e6dba4f6693534e431274b0cf490cda798a6ed6ddf3aab73ac895917e141b0d013fa9ff31b429609e412413509ef4904f4904⟩
private def x359 : Box := ⟨(74,⟨[23,487,2663,3061],[1],70395625356153,47,3062⟩),unpack2331 110 0x35c82685214a148789619cd8294281f8b2480219e56d7c16453c331c398f05914c3999b61e63c1d002280209da6d61390cc0fc1044decb819e7d2b639f591cfe4df8db4fcc7f3fe1ba0546c3b4de9219c2d802aec2b429fb492573d4bd9848693ebc67a4846003b84572985a47395e30fb6e1f30f4dff0fa79fe82a7cbf69bb48a7e42d1af4e6501f98fc31fffe3988461b180fee1bc0a9f2fda6ed229f0a0d73290fcc7e18f0ff9b0ddb7d0e466e14d7b464e349065e9d9a75bbd7fca86920d0516708fdcd8af5e3c7465da84746ed7812be047830fcb40453d1ff98f3b04986d2281a9fa7fead5a7b6fd7829d66f3ff5c72a0e703ad0a7dbbaddebbc2361f747e76fff2eaab7baf6b2d6876d703353e9c67fa53c229bba34dffaf4f0b65fd92b29ff98c9371944dfe63ba77da2f68736bae47⟩
private def x360 : Box := ⟨(62,⟨[37,16381,24481,24571,94207,131071,1994623,16777183],[2],348449145740885410808323497699910682760003,139,16777184⟩),unpack2331 169 0xb34e8b4419e4563d19d3ca0d13d683d1aa4973c3e9e4d0a7f0890cf3d37a55be15b5b1ba898954485fe83248e7a6143cbcaf2d68da8fdf0e1f97b047f68734d0e61f8904e76f0c7f6f958ffb48f7f9437cfae7c3e2433ce1e3c4d6ac10e7e08008271d5ac3fc4827c3b0df866f26833f8b7ea154fc224116fc28234010cc3c5b5fcda2c73f0e480ff23c0209cf81f0f9e0219f0a0fc0f0fec043e1fe0f219cf834d7f0ffc1e4339f069c7e60915fcda6bf03c3f3e1f16fe0f219cf821ef437e0787f82df7ec035d3f92d0e281fce61bcf0e61bcfc06ff01bfcc06fe39418e73f08904fe2dfe11209fe13209ff1209fe13209cc3b4f5ff007be6c383d1f9810f0c5bf80b6b93b8823474e84eab0104fc05bac743f80b7f016fe02dd56e828f46eb043119155ec303f80b7f016a78da18d5b9419a76cdc23df9801f80b7f0791487cc79ed05bfc05b749b8c279411a7ae4b2493387c8de1ce6e3fd7a0c93f8b404335effe1c91e6e1c1bfd35c45bd4302730ede91beab631e1ccdc7f5662137f82de1e637f3b6098ebd2bd725926081dbf10371ab58e88afb57ff016fe02dfaa26f4e7e6fa61c9a1cf8761efc000104fe096ff60e61b7d0fe0361fcf21802190f9be1b79ff60f30e7c3f4f90b238521fc3e1edb87b6f0f410fcbc867c27f8a9d21f544d9b9fb537e4d8a47e03dfde4339f00c9068ff408e04e1e63692351e8d93e940cff8904f6c05c60fb70171a37db087c7674aff3548dfcd5237e7548d⟩
private def x361 : Box := ⟨(64,⟨[37,15583,16381,24481,24571,94207,131071,524287],[2],85070639942471328097151801969274727107,127,524288⟩),unpack2331 134 0x4e98896411e78e8c5287bf0c48a7814adf82a716f94e48329c0466b15a095002af3c39b04f4dad3c9e0d1c19e9bda6bd3876c80dbf9987bfd03ce60209879adff16fb4cc8ea59ae3df5f431fae1afef219b7d31ffb43cf8790d7e8c77e73f87790cf0e37f39fc3bc86787cc7e07cf87cfc3de453f016fb07e0dafa2561e2de43c3f2d39ffdf73edf43d7b1213208b30fcf3fb7e730ff1209dd8a304590fe664b7edf39f871effcc8200827e1b4d43f8904ffc91ff1218021985245c643e6c36e7f6fc91fcc39fc3cd06008266e43dbcfc0fcdcf0fda476f384d61f8904f90fb4d82790f63fb721b4fbc211ae22fa1688e1c5bed8a3208ede708df9c31209f380b7b34f98d1194b4718f9c31209f30e2413fe2413fe24118b3a715047917183cdb9194c3e7d37c80104aead1732cebd732cef5070104afd0185f59dc3db5be69bedf0ff1f94856fd446f5f60209fa14601046563bdbe69bb7ce1fcf3dbe11bca6c10f15e95b4a708dca6116ebac95e812b8224cd540f3c7f995c636ca61a6394863729c39904ca61c4827a0b8c1ede0db04e2a579aa9f904c6a9f21120954fe426412a9f908904f30f1209424591b62dd17dece8daa130cdaf0fc48243f8904⟩
private def x362 : Box := ⟨(67,⟨[37,23,15583,16381,24481,24571],[2],302237716712287124453499,79,24572⟩),unpack2331 131 0x66e8b4319e6279891c3e35127ae70f310e3fe1b6e2e8988f30dd00219ed58230a48a614d04e19bd78dc6c8b3ab11a7d66a2775bc6c0433f98f93e890104facd79c02095d48082008275ebfe40413361f10e1d01b8d917ac6698e5ebc38ff6de1e2df94bcdf40f8043db602098798fc87f113a47861e6385779c3ffe602dc3cc7e4283f98e3dc7f76fe97e7b0b8d43cf8d269bd89d27307627e078fe04906feffc2db4f3787e6b4f937b625fd15ab1c015527b6605b5aa3ba70e9cb27b6b7b3a41e18b71f95e16f32867290a0ca61418fd67fc5bfc5bfc5bfc5be18b7e59327371965062361a4e116fcf6a1d5b3df90e2d0dbe3d487c93a4ed09fc3bc8606de73f0f07fe89ff807afb7fbfe9ccb1e936e11eed0e7a7cc746f08c60cddbe53d838b1cff8904f0f1209a6f3c0412d39dbf3f86d8914e9be2473e53687ce1b73e1edce7f0f9fc3890cfce879c3b73e60f6f39fc87e7e60e7e7f9ec078787fe701b2418a86151a1b63813d89081fe7ffe7b6362b13ad7e43e2413f98⟩
private def x363 : Box := ⟨(71,⟨[37,23,487,6143,8191,12241],[2],590430104946678742173,70,12242⟩),unpack2331 163 0x5b92c4eac891cbfe623d1b23d3a424402af843f87fdd12d63ffdd3596448f811311a48c6950ddbe0a7d49f29da87171be893cda7f890ce341b1b54e62a1a6c13fbee53b637fa2bfa7ee538da7ec98b8cd36f95bfae1ffde43253b607fc0e4f87790cfe7603e1790cfc2370f790cfcedfae1e4980827e1900209e1bc867c31a42362e37d12dffc729c389f315d9c172715b86f29da350c64f1849b8dccb513592bfb6e1f0f5b6477fe76fd9ae9c0883fc0a1fc09be162eb6cbff8bffff9087fd06e8b4751eb2af3d1aaa32c8c466514f80a1f0137c043f80fd3c67f198e91cca18aa33c8d193932867e3021d6c9627eeb63bb1b8df90744d298e2c26c5324599c6b729e3d4fa334c7d276f4a63f68a9cff8efab045dafa4e64de940c468584593db0a4f790cda79b4ff0e6c7aa78713a9bf207e02dc8a19cb41f9698cde800b8c11b1bcd8028a9e0f2194c535381d324cfdb28d3021f16e45aba1d3b741190bb277e18b769e2dda929b0ffa0e53fc3d86a653bdd36dbd2664d9f8d8dc5b66005c6c3cd8fe0b8dc367e0cca7027d370004134df207e01d91f1794e1c5c6db1d1bfbf38f940de4300546978ca9c2418d86ab619bbc339f9f37f35f6f7bf6dff30eb33f0e7b6f84c6e374276f843f87ff087d9d37c277e1fecc776f1cc1f93076235fe04d74c95e1895b7f81ffe4eff03fe3cb1fc845b89622aba591456243bd6e77addb52db20aacc53a660b⟩
private def x364 : Box := ⟨(76,⟨[37,23,487,1531],[2,1],4402816643133,43,1532⟩),unpack2331 130 0x19048486591ead7d0491400aab490ce09218ba5065120d4e04f2116a0353a645e6088b74307deb40aafeff2fe5ad642ebd647afb1dfd8978f77add8eab59e6074661145384c238a2cbc8629ae6ffc34d4e6ca7d3aace6da76decdab71e1bfb2e2ca9befbece4f7086fe5f321219201d4a9cf6ace7a6c4832b7b099d70f31e84cdb628422cee36bb1bd7d6ac5a3ad686775f1cbac4af5f0ffe0dbfa0e19de1fd4fc717a5a0be62c91893abeb5adcbc12ad5905d1e8cc8b15add75dc3b5cb30b85d1b5db3aaf58c165475e16eebe175110c6e44ae3993598aa39ff7ff9fff0feeff8bff03fba21fff3705167dbfc0fff2ebf90b7f03ffe07ffd4fadcef5bb6d8b0eeb1e15c7a3315413aa3ade5c755dc75d7d7b140b7f3a27edbac175979dd7b6f9585fa86faa3758dea8fc990e8aa291cab4df2b1df933c045e59d88b962e3aa5c2ea3c7b209b63d4766164ec754bee8f1ecb⟩
private def x365 : Box := ⟨(77,⟨[37,23,383,487],[2,1],1101423105369,41,488⟩),unpack2331 145 0x1568424c00abd81bac6ffd7e3a9fd46bfc0fff2dbf96df1c4c76b5ed5ea3b4a2695e5a0209a6f31ca54d400d55166b7ec2f75c0ea7dbc0229b4edb0e5152f21853d349d37f3ebf016ff790cfd55fe02dff890c0fd0a6fe1e0219e82e3738201a4e1eb77ae7371ab7619453aed8d7b1fe2dd51ecdbe28c736c9e34728856ade5aa4852c13f23ea72b6bced993012b3a7314d100aa03aa3cf4c8ba19e0d802549bcd64529b99abc18cfc4de2848377f4fed78ff7b1e0363737b2df8666d0ce785d04d9379e9926598e8a15490a7b68f3cd1e6dba108caff21d0790e63c8741f6d1e7fe3cdb59484580b52f56a1f128503d6871a336d6850546c716b60a70da47369ec7ebc2a62a32cd4908dee715194f540fe3c8671503151965b0a4e27f6b4f43d8546e05b7839a9b24f049893f9a9ea987c000a7da9dfc5bf53d53f807814f6d6c3cd4b27f69e93fd4527f69790c0f6d603e99073e0d239fd07f1680827c1a45004100413f0790c010429f520f218053ea50fd453d538a8ca871a665aba09efe1ee5f04a0ca4f6bdabbea97c24311051539ed603ba366079ffba3c7b2c1aa645220277cef490462d81bfa9⟩
private def x366 : Box := ⟨(74,⟨[61,827,887,3061],[],35201033727053,46,3062⟩),unpack2331 127 0x7a50e704914e76a50a6a61c08b4eda1e24866d0f26e34d997432bb0e3e47151bf1b433e0db0ea7e277969c3e09229a6a48674db365bcc0b819e0b438d3e23f8348e7a40a0e7503361d4e6a3d243385d10ee8e16d86b229c398e186dff9b7fd3c52be25060553c61b642905a148552b439c416853f586cb733066eac6a1cf05914c3c74783a385d1c2db0dd186e8f30715b0d8a86f28e186d876f36d32b439fac3c2d239c87a97bcfb7f07e66e1d07dd1f20e8c36002180209fd691ca4e11fedbf8504546fafda4c287db49081d88c64d950cf829d36db87ffd503cc965fe3e8a00867e9e43381fb3480827a6c5bca66c06f862df2d3b5e8753c9a930b48a4a34ff82a24db70846f3450fb71834fc746cd3f14709ab229d36cc3e0fdf740753cffd4f2b3686785b7b692102ce1c16f84d9a6ac9952c38f4e2e8666d56c50546dbe8afa9cd47a40e4fb5a66f09fb4de433f0421d4e7301e9029dfc3da6de4fed38b70ed229876ded699bc81f0bc8607ada87fed1380433f0c48207539c3fe601db9b⟩
private def x367 : Box := ⟨(76,⟨[23,383,887,1097],[],2202875641607,42,1098⟩),unpack2331 165 0x434914c29419b520b8c9629d3248614e96194da50671b0a40f31e5a25062f4231b997052bf1a472d3eb48e69308fb4f0affc808a07edfff9f534a369ed8a62a371516015fab48a7c1b7dad3cfd878c3ffc3da45390f1c3ffe43a829e0dbe2a709b9eb627e81d4f89ddb69e43e1e3ebf95df870f3c3f0e1f7914e43cf87c3e43d6d503f87f153c00d37e27d3743f5d8086073c5464006c6ec2e3787ed1b1b82e340ff05460545a7e1a928c03d226803f44fed2f219e7b43e1f3c3f1694fa5bf7b30f05914f907470ebf7c23fa57fa0010cfe821edbe43cc1ecce4d8528316a69619a4a5062a4a5060692c0349996853b438b63910e56471a794b14f490cf81cc7a4825708010ce1cc6dd84560239c3a0fe803cfff8bdefdb7b61cffe0b44969a506434904fc540869d2433ee8481dd169f186d3c5e04fe3049c31da79c7ea438a3f6691ff1b61da8b8dc5a0c29bb50bc65c14d65997453c2b48a526b1e93b2fe80a8dc787f22a37007c3539bb9ee93b27e0ced3c9e1f53c4e4dfbc865373d6faac8a782c8a43cb6da1e66e66d6d378b47efdb5fbf691c69eb22986a7020a7056f3c1a450a07daf537cd0d263fb46df0db787b713b870fc0a36fd926989e1dbc43f370e01f80b7da683c3790ca6fa9c3ffbc8661e66fa78d334ff90c7c36dd373c70ffc3e82a378a81faa7cd4f4151aa6e6b34231a6⟩
private def x368 : Box := ⟨(70,⟨[887,1151,1471,3061,8191,131071,499711],[],633826681821763719893466310109,100,499712⟩),unpack2331 109 0x3a9881c4383a198d271b6f22893f98449673fe80e1fc5abf7d7e1ff30e7e1f9ff16ed60d8d4899f073da5f804103f1c36f1e1ce3f03cd434939b67c24f697e01040fc7e1a0f697ef6d3fdafc721ff0fb6c3edbd72fcf187db70ede43eed2fdeda6dfdaf1ff91fc1b7edc030ef6df2bc70f8c3f1c0906e6dbfbda76e1e1fb70fdbd3f0002a1b9c3d1f833f2fedbe1c5b0f6a7f840a8de400fb53cf7b4cf0fcf0e7c30ac4234546f39ec1b1ba9091f6a5a735d24da7a49a1b4d249fda909fed327e07b5e4530f84836d6fff211219ed316e1f23fa818fe0db010c01040f9cfe70de4321cdb607f30f670790c0e0546a40f49d4813c4271bc1f5fb5200008a07e187e1a6d9e2a3d8e7a9404303b735b8330f2d2298799b87943d7887fc03fc1e4517e3af37fb9b6f0021fb1ffe47f06dfe60b602181dffd37dff6949d8fd9b49e53655f83389b8a8⟩
private def x369 : Box := ⟨(69,⟨[61,1151,1471,3061,8191,131071,524287,908287],[],41538423583647032463945545950182433,116,908288⟩),unpack2331 123 0x254324c546825b0151bb7914481da93403a4c9e483734d3f9693ffbc867386847490a5b87c4862fd5247fc48626f37e8a98ff2d3f3fca1ffa6790cfe6986fbb34f23c33ff93f0de433fa5200b8d1c09f81bc867879e7f48189040fa9f39fa4c39fdb80f7cc1f4b86d980dcc23813c5460f224903b24e070e839241b52d0a864efb34f09afb48a590daa03f2fde16a1cfda453e141f08b7e0d229fc06d80827f202dff23fdb7fe00b7e11f1e6f7edbfe80b7f0790ce7b060786d32dea52062c7387c48a7e067f0cdfd7ec10fc394176f9c8ff890c4dedccc068e04f669e735f309fc3a77da348a00867f16fed035f3b43f6d30c3151ba9e63fc271a4232cd1839f4818a2cad0d301acc3423c33f825bf8b40413980d9e0d09c04f871219e1e001fe13fc13bf0790cff0546091f01b1b956fe63f0b6fe116d379ec07862dfda47bf0c4867986043dbfa0104fe79ef0c3fe2dfb4f9ff16edf40151bc4e874927e18b7f2d27f0e2de03634546e0f02df52926be6a4b491f9c06ecfa24b48d0cd79db35f687363fc2f218bf03ff69bf5bf151ba81cffa6a52047067f1a43⟩
private def x370 : Box := ⟨(69,⟨[61,887,1151,1471,3061,131071,524287,1048447],[],5192303712168346641044939297118761,113,1048448⟩),unpack2331 153 0x13c18546908dd822c73271bd0cd1679f81f87d89fd203c8a6b7303fb03e9cb7fd2407bf016fda63713b150c9023c1358334a7a4843fa9e42dfe6f0e61f0906d029f68b8c1184987edcff68f229e1bc867e4336c37dbe5a0dfc09ff16f3e9c03fd3723073dbfa00f7dbe9c69e19be807f6489df0bc867e18904fe03737c39cff0791cff00fd2613fa4c16ff903f151b0f31ffccc03653c10fc1e4503a4def698c041039ea61e6c6c6870f5b9ea5313e7a66edbd0f6de19b6e43f69e7d2fe7f00c31b1bb783d0d267fdb4bc8a70e1ebfb0fde4321f33d37e67fcc1e903f3b347914f0e4fc3f1219c3cc6f6c3cf3cddb0e34f03151b54ab7b7c1e91469c352500fb4ff86a78787a49ff690f80a8ddb896fb481fc5b1e92135ff12095fe6387ea7923e9211c19fd088b8d87d39b45927137febfbe0208b26fe2a459657c3ef873e7ed3c3f790c876f91bfd30f6df80d0104c7d3258a76c2f219fcb4c48266f7863ebc3e4de1d530f13b4de4ff8b40410153c5c6e48ca75408f0cfd347bf80dcdf0e0dcdf06c65439ec4e35118d1a190f9a93f9e1a87c3d21ffb43ffbf241b49cd11449ecd3e2770e2df334a4e5bf42d1a9316f171be5768b1cd8a61930104f13793010487cf0fc5b99530f0fe0f9f5f7d0fbc8661e7e1e07fec04330fc48202a7ce6dbc20a7c7b4dfe60209f26fe7afbd231bb7a1e8968e8dd9a61fe42f219c24185c6ed00f6231b9bd0c7⟩
private def x371 : Box := ⟨(71,⟨[61,887,1151,1471,3061,8191,131071],[],77371575953156098051676759,87,131072⟩),unpack2331 150 0x21194f46e7a6cf659271bd0ccf679f08f9387f7c1b7ad920c086921ffd4f209dfa7c1f98a7b45c607c24fe763fc2dbf9850f83f7f401fca0fa6e3e0e7a40c1b65bf00f6f061ff06dfe084a709be0d2281a4b0ed2c0041039d4ffcd1b1a1c8d6e75299f83dd10fa0ed3c15af27e1f846c6ede1385271fb4b48a7ffebf01f6dc3e34df8ff38f86dbf30d6f81151b5469b4998d1cfef151946538a8c1fdf06dfe9fe6ff30015210c36366e3066e458e00d40554546c846ec123ccc6e0241a28d38a8dd403fda7ffea03c8607d4a4438d8d15183896f6981fc5ace92d296f9bb0731fdecd2b7eed21fea52073f4969e7f69e735fbe0ff0f0ff00fc1fc300410746e5a3703345127137dec7004121f3314c3ef787f80450041004104fd402916795f0f1fc09adb9b081ced9b2419f8321e73f0f36dc3fbc8a7e0f229c703ff70e7ebcd9c38f01bf0d8ff37e277e0f219fb6037ed38a2cfe4030104cdfa790c701040104c7b43fee07ae7c684e0e8dd9b4303cf6bdf06a1cfda453d3683d362ddb29b60a794dffe9adbf9a687ca7fde9adbfa687626920d2996c26fc5badd25373d7bf54e1c3f4de4ff01680825538d8c1c914df50a66b29c16ff489b9fed3cc0413d3211ab307cccc6968cbd24798a8d596f871e4303a9f8f219d25603fb4b213bda7f⟩
private def x372 : Box := ⟨(74,⟨[61,887,1151,1471,1531],[],36045393022112249,56,1532⟩),unpack2331 115 0x1fc5a1cf0742d4f18906cc0da380157b05914fc05b14f06db787fcaed9bfa1f91f3c2387c60209f6e5a873c16453c1866f01373ac0a3f80d229fc06dfac1c27f697914fd09ff2b03e116e18f1e4339cc18adfa483c86713c007f40f010c0fcc3e7ec01fe05b7cfb0660fc1d0b427836dfde86fdad96e0aea9b4fffc60130f4943ea9b4a1f15341fda5e433029de4539d36387ffcc15369f0493f54e83d7a7980fdec7846c6e6c9b2dfdd193caa047e6a6d857f9ccd829fe47a89bcff569fc3ff8b6930c7b4ffedc16fe8729790ccc93d24835344d5a7f23d2a1be60f491f38a8c116381f8b7f694b7e9f073f643f6991f920cb3263fb4cd827da5e473ed057e75ff9e83fb49ffa8d7ed237f0f30edc6c6e25b8703fa2021802090f3a1c0edda7cf6d0f6686a79dbfcda71efe11219fd8a79fe01e1fe61fc6aa43ce6f3054fce691a6fe0f7fb00f7f49cc3f1687fa9341f8b7f499efda01ff1209d37e47027f91fc23fc03⟩
private def x373 : Box := ⟨(68,⟨[23,887,1151,6121,8191,131071,249727,524287],[],5192307570620580722950420915063783,113,524288⟩),unpack2331 135 0xf530e628d21fc791487f0ff82a1fe7a62787a0c3f12089b6f3a77c8118ca336c48334f2b7cd49871f9ad3b696879d8a468f6dc0fcd1449b4f6ad9a1cff06c6a9b14ff8904f86a70d8fe260ffb01ed36fc9f876df87fcd1b1bc8277ec13fc3c4c041337aa23e1f790c0f3cd049e4fb4d5030104d806c6f917192d9ad3241a23d0fced35f09f0f8b79e17a1f343db7e7015e1ce6e07ff0ea729cfd2551348f6929900209e70aa0dfd33c8e7c0e3e9300fdb9a603f03f3010ced387edce9b1cc06e6d2a1828434d66f0a86da7a459643f81c3b4906f247e607f686c0e1e6950de4d867ed873e6c3586f6873400fe3f07e63e1404836d0f4f34d06df327b43ccd87e1ff80b61edf39ff207f307987edd23e1270da4739b60ba09fc08ffa0ff00fc3c5bf9b4791cfe341580827f16f0ef219f0e2413f99ad31ff2d1a45386db0104fe5a0787bc8670f8904c3649e69af0c5be6f1a76ab7d29334296c90615183da47db043d8a860e76ff0e7691f83c867f3fc2dbedcc21f35a6df9fb439cdcd37dbe0f7f90901fe2433dba6e25bc0f8de1de4530f8de43c60209dbcf09a0cf90fcfc870ff9873f0f9cfce0265b49cd0f3ca860f336470f3b48fc1e433c33ff6914c3d061e2d⟩
private def x374 : Box := ⟨(69,⟨[23,887,1151,1951,6121,131071,262111],[],2475890377301310133788690457,92,262112⟩),unpack2331 138 0x908c1e9b72f659151bb072f469b439fd22893ea44873ff891cf9487fe843f9db1f8a8c1f2347004100413b4e78c14f0e669f840fae1ffae3826f939b896fee3dfde433e9b8f219f6d3706ff7c1cdf643ec2611829e9a50ffb7a2351b1c182a37e043dbf71e87cfff89dfa6790cff2037fbc86079e1fb207e6f0463067bf6d8798b8dff91b183b2761e30104da736d14fe83fa0cd49b05469368460209ea72103809e2de933067f0e7627fa52410fb00f2a1a48350c6601eb151bb0731469e7821f0f16e1e2d290f790ca6f6dfedb0fc6021802099b6b4e67fcc2f2182e376e4396e6a4da0000824906ea720543460a7f74b79c330619be7b0f7f9b7d7ae7a65be1c790cfc3837e79bd026be1cc48e7f501f053f00ff80df873cff80d8d3419f862413f0e531fe6c543478a7f503ebf016ff0890cfef229f0861fffe1cf3fc39e93a09e1bc86079f3218522dda47d5ffa52660c7bea07ce7e1d43da1cc99afb4f06a6fb39cfeb0712dfcada30500413e1f268336f9b8263fa530b8df5cde980e7da07c3e66d8fc3e14ff147fe20fec0c7027a8483721e7fb43896f481f3010cfda90f0e6e0a9c3f3a6fe078a8d0b6fa40b6fda6f7f41f06df4816dfcb4c7c36d808262a37817bea071b833da66⟩
private def x375 : Box := ⟨(71,⟨[23,887,1151,1951,6121,8191],[],590305021529997899527,70,8192⟩),unpack2331 132 0xfda493dec0d449f06914f387ff4c3651f9069140104fc83f7d67e1f87cdcd90ff4f60e3d8e7cc21f9bc813faa703f6869dc3d0ff903e1c5c6d83ff00987376e7e80413f21087c2f219f087c2a1a483660d93a1f4dbccf7f204ff4ffe01eb3736bdf06df3ec16833196db848326bd9245465e6d7b34920c2a307b01ed84c0157a90e3f769b48a7b4d0008661e63f0c7fe2021802081ea797bda6f7da507c1a453b4da4530f41876da6fcc7e1a00d271fb5a723c3b6f86c90a7c37914e92103da67f878187a9e4ff4813fda7301f983643e1790ce7a9e815b01ab6271ba483660c59243f2f22980a8ddb87f3f4151b60021ea7207da40fe2dda04237a73321e0d8c8906cdb27602a376e1fce2a36c00439b53903f8d24ff4f83f790c0e79aa81fc2f2180209e0d8cbb66fac0546f3627c353ccf07a493fb4a1fe34030f790c0f6e9dfed738a8c1b1f0f53c3fe9013bed22dc353e1fcfa903e1a4cffb4e1ff83c8626fde433f8b7c21197a6d9b6fc0546edcf3e7151b60f387a9cf9fd2079fda7348fc361bf760fe270a8654c784a5a4530f4298f9f60a1e1f4e6cde19f30bc02090f6e5eedcc2f61e821f3681f09e0209e98120c52806de86030b8d29⟩
private def x376 : Box := ⟨(74,⟨[23,887,1151,1531,1951],[],18025709298695467,55,1952⟩),unpack2331 123 0x2a7a066ae0a5375924c2916853f8b4289385fa93847e8bb4f9feda7a0f07407b78a3f3348fdbcc7e0e8a4ea423b4a4db7ed31b4fb6ca34f6cdc3661f591c0f5914db984d86df9fc3d986a7814c354ff4de665b1400ab99b05a1c8552b429f80b229f20d8248366e6d7b9bb702f7e07ff4dc6914908dd930b8d7bd4f899e893b4da453c368f290c70f9ff0f31f3cc05237f6de5057876de1f3fbe74d1e1e2de62a19a6df44ee7b34ffb4db93fe83f903d37f8f219fc81fe1bc867edbe7db0521f41fb6f0f16fd0a86499839ec3b48a43e63e78470f6dc3e81373db1f87fdbe6e01f0fca0c72961985243385b436c23e0ac8a70b0211bcc1b14fe0fe1f98eb61b47cd3019373fbe7374dd64534dcd97033bb60d459c398fc3ff0296914dbd34ff9850e60a951f01522bfc4dbdfa98a737e2681e6b269e922e6546169ec51fbcc2d4380229eb90f6cd3f6f7ae3fb6e1dd00219c2e8fe830f41e17e69fb69804138bb7a0b8d021f2dbe70548e1ca47f4d18082729b6ff⟩
private def x377 : Box := ⟨(71,⟨[1471,1951,3061,3547,8191],[2],590346535508534534481,70,8192⟩),unpack2331 124 0x450ceb533b523cfb6dac71a2a7cdc04546fa81f5b4fc017ef9a9369fafdb787c6f0cfca02180209da7ff0da47386d229f4db010cf0b6fb70e07fa790c010cf4fdb996e1b6ff4f219d37cfa0104fc030fcc07aedbe6b6b10f1565d0cd4fac6d14fda47369f4d69fbfdad3f21495c6149e0f0d2707f99a7c07cd4c0f0114cdf3043f303f8703fa202180209930b48e119b7bd4f22bf0b48a74816de14987e9020ff69e3ff4794f6d34f85b61ea78ccb611de0ea6c6d0ce930da19fb6f6ed3c1a5b18740546ed5b3df539667bc3790ccd2a1a90316ffc312280209cf68a8d01bb3b570d4b0a44b396cf0fff08e1f2427431199813c5b6f16da17737c0ffff415d48b3da1bdc3bc867530b16e7682e3120df4f460a74dcf68924ed3e47e99e453f4c7fc3c8904fe986fe14b7e7322419c36e6c906460347027db48749093010ce1ec7fe0f229f81ff0ed1209fc06fb4cff3d9a4f5cc8464db7363ff512183a3653376556e1602a3701147d5a1de1ffad5feffcc3fefc398d7e1ee5e3ff⟩
private def x378 : Box := ⟨(62,⟨[1471,24481,131071,499423,524221,524287,3633151],[2],5444519573252418437021698656451480597083,133,3633152⟩),unpack2331 97 0x19c242dc83e565ccd3bacbdbfe07e02def0bf067feff800219fc224118bc421fe63433f0c887f1219c3f93419e1f33419fcc33419fc06f5ec83e13f687a779fb3f0661f8856d75d073cd843f3610f6fa610fe116fc22df845be1c87d746afe116fc22dfe2de43de45039ec2a37a7d7c127d7cf0c04539f87ffbfef219b4fc4827824d89fe0f22848379b0690f37c3ff99fe19e02180209f69c3ff0790c0ff0ff9e7e093a1e436151a7ac25b998ee4e598a1d493faa3b9fb4b7c3f901fc6c33583fa3507010cfe7f6e79bd0f5d51d9c3e1f07c30104fda071ccd7bfe2db2b790dfb416fed05b9a1f9a9565b8eaedfc120b6b71c9d433f682dfda0b7e0905bf31408cf343e6a46ea3cb7713228e58a87ea62410c4684b731d1d413096e659fcc51ef6f0498904fd2624130b73324a⟩
private def x379 : Box := ⟨(65,⟨[887,1471,24481,131071,262111,499423],[2],1267656181563099739753347679503,101,499424⟩),unpack2331 154 0x1599a55981164af3a099158e659c126f239ef03c043387c48257dd3f81fd8906ca7a3e8a79e9cc9ad3876df0e6807e007f9efe2db369c9fc61790ce7a576be8a436f03f381c3bc8678797087c61f8ff3fee1fe015742ccd48332a07a7c261b14e6c9fc4ddafa29f0a1f093fe2d0104f89b6cfc3cda066e1c810fd8fff87fe0f219f5380dec539a07fc4db67f0f2f7c3fae64448eea3968efe500fb74de6479e19a34303fdb1d613e50fa2316a311b9f6b433c9d4300412b7ca0acd029ed1b9351cb0d131c9837c22dea3962b51d633cd029db1b92a384615029f8904ae64440fa16653b0a6a3ac679b29da037a8ebe53c22413cc8d7794f0890494f844827a6df1438591613ef0b22c2188c57a9917c96408b2abb2b1ccd590b71cb8ee3badc98e6598fabb7d4c813dfaa16742be116fd5f7e02de70ec4e1dbe01ed0f0ffa790b4c3b7c3ff0790cf68787f983b40e1de433c38de78761e87d36f96f2a1be6e42ad0f6f9cffc844867b73079cff40f336dfc3e2453c38df0f4c46cae07fd388e7e0f219f3b409f9e0f239c381d77fe6d81fe1e47ae37e6dc06f0f27f9bd03ccb56ec577fe00b7f016fc381e362e0c4b1740df08b7f941f6a6cdcd6f6a6e6e6e0b723395dc129be2da6f9e2413f3502787e6a5e433e090ffb72d13be10fb642d675c7319e1e2dc3f12090f8b6ac85a5096547056f2646afda785b6563bbe3e4fbf42d⟩
private def x380 : Box := ⟨(68,⟨[887,1471,8191,15607,24481],[2],9444901553741543447097,74,24482⟩),unpack2331 231 0x5458a479dd1ad766a02381fb32f648082721e3f036ffb5d975faede60a3547f38507a6d5cbc39b660f180736d870b00104e43da3e06de3879b6f0e7fd010cc37473b066ff41a872a9cac7940e3e69b6ff00827c1a4739540fa6627f383d127c2f219b7850e1d0c3ccf0104e1ccf87e47f94041360f429e63fce64dd8ff9993763d7d36fd8a063e7b26c70edcff7386803cd1cfc3e384ff4f229f15033f6c0a67f9d34fc3cfdb0241b93d6a9cd34879b1c3f54e54fe5033f9d36d4e01044dc568721ed249f94fc536e0d439b439a8a6e76c78799a9b9e3e16dc3c6df3b0a8c19b6f351aa07e3f014f7eed36d87ffd3738f87fca708f4de30104cc42326dbe4e171b90f6fa94f043f86f219b43ccf87cffe300860082789bec07f7ec9b9cff90d0715039b02053d380410122a6c8f69f36ff2a32986db029f1e9bc60209e75a1cfac8e008a76cdc4addb985b7b703371f81db1e1e63f0b6c04130dd1b7e28fcc31f21db1c3f23fc847fdc3e59fe6ede5d0c010ccddb95ffdd01e6cfff587a150d9ba17c13af3a599d3af53821fa4cd001e933600ffe410fe7a67914c3954fefccd4c52363813f8ffa0f0f00f4f982d1e9a4cd801e0fdbc8e14edf01ec3c3f9f4d3419c3e46ff3c0413a4e03c1e9a4dbab7d349d82ac01559d16c812b2675b9331df6c583f71e3b629867f89bc9ff790c151b86d421f93fe1790ce6fa702b6bb85bdbd7d07e69b9f0f99fe18b79a6fe70fcf9f3c31bf57d8d8a1d80a787b014f8df56888fba6f16d37c5bb7e5070ab33ef0ab33696e4cc59f69f0b6b72660a4b33244e1aa396b2d7f409e2a37a0787a9b383d0d266c48f36d36ee7ed9a36371482986dc7a9b9bced35e1f39ff9f3f0f1209f68791c094df9f3f0e343ea59ce7e9334048ff147bf3a811efc31219fb4323cfed6fc3f1219c3f898e7da2a30382a79a1e73e2a79a1c7da3637c2063c4af17ab6442455f9151b00fd85930a813eaefcf016af1d7c8734d5c6dc19dbf⟩
private def x381 : Box := ⟨(68,⟨[887,1471,1951,16381,24481],[2],2361232536558978063411,72,24482⟩),unpack2331 150 0xf852345f69895a98aa831198b590b34ceb21278e5ade18c0433f8b7e13c0453f8b7fe2413b852fc3fc6aae35edf77e808a0082008275971acaf0cdf0a0facf85641c0fa80f9d6fd71f5ced0cdccdb619b943e06dbdc3c7e0104fe047e1a0d7b5be16b7f2d6ff31fd0008600827a279c1d1e7605e04e78470f6de1cdc51e1176572a0a6d8726f6e1c9b0f331c3ca05ec57d7a047ee1cdb41e90f36870e7a0879da2dfa19c70f40b47094bece4b718b156c7d85998fd8658fcaa0f969d9c962d37ac8a008661ba039ece8c36e2f0670ac8a008a00820082782b789b67fff23f836ffc0f229e550334fda1e85398087b784ff9027b7e043f0de433c390ffc03fe1790cf6f20b7aa73d14fe9bc930950db7371f853ec1b4f872f2190f36dc3ffc04e011c010401040104fc84ff0de4321f790cf84ffef22987bc867c29224130fc48214c2c0546e6b646c14a40d9ffedbd271790ce6271b6f4afaf90de450a7850fe9022df69bc8a786870e0008a7f790ce1f2e1ff12094df303e116edf06c60cc87c0ef22954878fd29c1fbda6833537a72dc19f0ff29847d3778041361d1bc0cce887f95ff171518906adc5bff81fc6d⟩
private def x382 : Box := ⟨(75,⟨[61,887,1471,1531],[2],281849293830591,49,1532⟩),unpack2331 100 0x3abd775afac4314608a8629e54124fcef9b6e6f337f3b5b394b00aab0b5d78d58e99294c9045a2958b006aeb2df6e57efd38b786c6f30440ea7cb3ebe17914d26107e093e6bfe2413da791ff1209d2611cfb4aa7b9fe517329e6ec9bcc0a79bb6466a6fa6de468679c31ef0f340209ff08180218020987e2413c3790cd2618e7b4aa7dcfe52b9aa7cc529c0b46950db723119a78577f325ed8a5f3843d90b7fa0466fe811cd676efeb6ad14a66805561f45c0cebd7cf37dbe6369f6d87cef2182e306a726032cd3b3ac1241b1cff7863f843eaefadf0dadb0dbff8a5504accf2a0e714d366235915504e36de9b31e9d88b7983599dbf2fd3be9b30bb0375ef4f99f4ae10c53f2d7c6d71b0f7407b08760483799965f04ed0df213137c5b6ad2c13a47⟩
private def x383 : Box := ⟨(75,⟨[37,61,1103,1151,1531],[],1127432913536507,51,1532⟩),unpack2331 96 0x3cc16451521b094eb429a6d64534dad0a76d0db052c0f43fc1b50e6d3b6fa40ffa4c1b7da7401fbc8a43a9f00f6a4813f698b7e5a67f0ef2189bf3c041381151bd3b21f07791cd20743f69d06d3de43004313693151900d26dfa5be1fe448626e93cd1829ff1229920d8d8dc01b950df9b0263fbc8673f603e1fcc48275f01fbc86703d4d0da2a3707c78a8dcedfd7a9e6f7edbe921790ced39ffde43004130f790ce45460ed8dc735a14e3908e15914e1601f951ce1983b7361f661f20c3877ba9f1703369e639a6e69914ec394de3e0712f404d6bdcd1f3f7b7a79b43386d93ea7e7f7c1b7b693003b4f21d278ac3ed229b4f1fedbf8187efc0c7f038f86dbda1d461f47f351fedb0fc6dcb4f3fc699b6da7f6d8693a1f1727f8bfb4211bb75470708ac6f54704⟩
private def x384 : Box := ⟨(69,⟨[37,1471,1951,4603,6121,6143,8191],[],38688829008473166069838591,86,8192⟩),unpack2331 156 0x47ef449fd143f307e1ff36b010ff543e1f23e1def87f70e83fbc8607f887c2f2181f6f10e1ef4cf7c1b61f929e1cffe6fa22a193bf21790c0fcc3facc07b6b321b22a1b9c0211819e9b79a8a8ddb9e2c73d4f2c7e14f0de453e948183d6dda7c3df0e2433e7a81e786936f3fda798086066f9f1fcfae6521f890ce2a43371be1bc8666d24311a19f53ca909bf9b7a48fc31209f81e2453d4e07e7e9a40cd8cd8a43b0a8dcf3619fcd40e6c53f0949a14fc2926c339bf693819e7fb4d8661f890ce1f4c73fa69a0c87e92683127fe76853fcffda4c827824da3634e067fa69b04fdb959a0c54f3703cd0602a79b9920d341994f60920d3a19f0e734d0a7fa69a0ccdf3c264b3fe2413cc38df21e3d87cdae187ced9c04ed8749341987dbe558a7ff52081ff3209cdf3c2a810906f84a4d86737e13419dbe709934a6fe71e9bfe4d0e7fc48269bf39c04ff09a0cff09904aa730e6bfe2413e1e6412a9c871ed37c7bfe2413f0c48269bf9a14ffcc827f0cc825539879a0cd37fcaa14e9bf39ab013fe15419ff0a9048b8db7ce156081ea73666833d20633419ed3eda6833fae4d0614fe13219c54f9b09b04fc0f12181d4f36668321d4f2ccf027edb3faef219cc5465b637e433ff4e43c72a1a33798052376d0c0d81e3d211874660791ca07891cf4dbc8a7489ac3f9e6d4d468a787d8f0f649cd7c3e61fe243360f8b8ce1fc69d583301b50a568e04f50a07e61ea14241ab66c339b69d8cd0a7d449acd8a7d3cdc26853e9fc0c7f0e37d234f3429edf309b1cff8904c3e6da3433fe6a468600867f0493209b61f23cfe461f890ce1f4c4a86c906fd026833f980df9eb3418a82e3791b1ab3809cc546540e98e138c3a305d3c7⟩
private def x385 : Box := ⟨(68,⟨[1471,1951,4603,7103,8191,12241],[],2417907480569612278689163,82,12242⟩),unpack2331 118 0x23b0b58e56b5b07358b50e6de60a3e69fbe141c2e8f0cc07c30f0f4f0c03f344ff016f85b7f0a0d4aec43da7f3c867a9cd1ff039f87bc8679db00e93c3030d4f679f00546301b584ab7dcbfec404303cdf34d476b1cebbc925243bc8e7649c0fc3cf0f3de433873ff9f87bc867fc4867f69cfc3b21b5a7f73f649c07bf1a7c7f8d3edcf873c04500413f8448273a90b16f86c791cd27487ed3e069bfa186935149e180693a43f69f034dfd0c349cde949e196ff3a9b1458e7b4f83537fbcffe0730ff6900218020985267fb4c3ea559261d4ec5a6953d1a7f5be9b6fee63a3536dfa3813a4e183dd27496f69f06a6ff6c343a4d6f9ad3f5bfe7ae6a9f3a70fe1e4300746d4d8207c1b1bb289931fdbb7efcc56d3efd69faf07ce7f86187f8f4db7f07c36d87e60349c58521dbc693f1d26c5bfb51ece36328c47e0c08a8db701a7ef2296949cff69f448a7fe8922c73f016ffc03fbc867f08904fed39ffd8268317fc8904f49ae69bf3f3f68738e04e34f5365583b79fa803636250⟩
private def x386 : Box := ⟨(68,⟨[1471,1951,4603,8191,12241,14207],[],4836155367654861557558347,83,14208⟩),unpack2331 148 0x38027d2da29b796d4390c6d4480219f5c7edb0f3ffa9f16f449fa3d37ef2194df9b01f80b6d3ef229fa2653e07d376f996151b53fa269da7e3f49d2dd243bc8a7330d8d2418c06a8e0cc3ccdc8e78712190f6fa277f97be140149e00ed3e03049de433da6780867f93fce13c0410353e6cb78527c0f693d734dfe24329bf9b5bff844827b34fd230fc486730d4f3478207b62b69f691cb4f7e010cfa8f0edbb4f6dff90ff01e6dd276a073c0b4f9ffdfb4f8c3fc7f9e8f87de4303f3e093ecd3c69f087e77b86db0fcc20938ef5a7b6ded69eb10f2b8f0d999e03637b444ec546f2b27786f2181ea7965bfb6d3e1bdbd39687d23cb60a7d0b60a7c33fbeb3f9c9f86f229b4fc1e6a4fa062dfea79ae6539a1b7cff30db1da6a764f0ea762dcc5c6a4f0b73a6f6f92df53ca9a0114ff8904e76920d01b1b1f53490f9d27334f6b7ffcc8fc31219fc33208a9f9114d4a709ffc5b29844f3a4f825bf6ca458e7c2f229e7b050f3da1c7f85e453e10ff08dfe69a2433fcd3263f37d23f8448a43f21873ede9ab7a65437b748f4da48361c1ef03b6061f1b433fec02280208020802180209e076e3d0f99b8c14fc1e473f043f00ff80dff39af871229f0c6fe1a63fce3c130f9980f86c07fc4efc1e433f80de530a8dda8785b7f6843⟩
private def x387 : Box := ⟨(71,⟨[37,1471,1951,4603,6121],[1],2306690880441479421,62,6122⟩),unpack2331 140 0x794548b3b4d8ac02ae2e6db0521efdfb6f0db879b8bbf760b3fcd36fd43b00a8dc0482a36de05a79cfe7a81f98b8dcea056d5bfe3f38f871f861f69ab428b22a1b9ada380356680241bfee6036a1c876f5efabc3b361b0503ede7b1cf3d07dbe507fca790cf3687d1383e7260209c387d7a8fd71fb6c3f3ff35c7d43f89e1fb3df9a403fc7fe830fe3c3f790cfe53c8678607c22d87b63dbcefcd3e99be02d39b6f21e438f90e6c010fe030f3790ce619b6a01d241ab819f5914c3601eb2290ee8fa6914c3d0790e30f3c7c3ff81ffe1b0eddae067dd1c3ff5eba81164eb21201546e372c62328747994c259b6d1915fae7eaf229c38b70f33fe13fe109c0219fc5a9bb76fd4de71ea70d3bfbc8a6d3c5bb4fc486406c6cdb7e653d83cd203e7b7d7864c3e7faffb008200860082786f7ffc0219fc5bf80b7873ff016d376ed0c9cc8aa35bcb67fd070e2df3146cff8b7d683fa089cb58afc5c64237a78b5b54fbff08fff56556c5bb0ae6f9a854fcff86dff8b14bfe76e69a536574bea5ff3af6ebb1ebb729ad8dc65d1f0e9b98⟩
private def x388 : Box := ⟨(64,⟨[37,1151,1471,15607,16381,24481,24571,131071],[],324519862387319956726464878473123,109,131072⟩),unpack2331 127 0xd40fe47a93b023dd8546c3e9c9a24fed0293459ff1209f873429f9408914ff8037f9404c0a8df054c7fc23d9bea852df0ff39afdf00827f60c7867f0890cff819b04ff219a0ce150dc23a3120d3819f3c39f0fcd067e078f04cdfb40a4e82769adc549b1cfe08c64d3619ff031c0453f17190d0ffb1ff80e4d0673f109a0c866fda47e70e093e9311b62a1a6c73fe01ef8e8dc0e1cf241a023813fb640293439f8331fe0b769a14ffe4d1261f890ce1f9904f3f09a1cf920c78370274130fe448e7fcc13c081ff0680827cfe60aa04f6ff26c3137b7e5bff9c270336e1920dc9e0429cdfb63fc3372464837e055bd3f9929a7033b70f2305353c20527d3804130fdb9ffec04300413b4f3e7f0e243362a1b8180cb47827cd487363ed335263693d819a14fa34cda4e68339be148d0749d1cc39bce6873e1cf3fc3cffa890cfe2df987cc3f9f3f87cc04136da7e448676b4f8b7968d29241a23433e9bdcff9bb29b0cff890c0ef87862e32a79fe5323f4d890cfe9a98b4e6d2734198d8de66ace0614fb07e93639ffa7a6c53fcc48329b14fc36cd0a07edcf387db98f04f0cdcf30104fe1b6a8703f6f33419fe433419fe660ce827866f334180209e19b9cd067f4f7fdaa6833fed55409f6fcb4d0a7f8f7e0f2190f3e2433d387364ee6f60e277307d834df9f4dfe63f871b4dff3ff8904⟩
private def x389 : Box := ⟨(74,⟨[37,1151,1471,1531,1951],[1],144270174991436427,58,1952⟩),unpack2331 102 0x18b68d6c5a950723d5ad00abb4db6f91a6d6fb4d747234d9ba299c7cd368147c6b08a78f914dcf0f793f165b3eb0f04ffe3f6c39a4c06af3c360a703dfa1dbdfe60edf07876d87f8ffe50b7f40e00f6ed138e8de540f0ede7151aa9081b0a8d29899ef4dbc866093160f7d2423665b7458e26fe37cc3636de29aed0fd163987e24338733c3f33fc3421fc486781b73c39dba770e0008a008200827cf523873f3edc21fd8546e047bdb3024e3453878de1f1229e1c8b8d8e1fcf9c3f3ab76824f3587e2433c3c8df99ad3b7f0dbe0d54f9bc5cc153e9cdcf30aa7d39b9cf4ddbccd7f219afe0756010ccc1f06c6f1ffc873f87cffe2413b6d3ee7f3d44860b8d231b85437a6cb1ccc62f1bb7218cb56fef937d19c21e2ec03fbe4df80e114d87229b8f811ef43dc7f177b871ff1fedbf0ec1c79954796357b713741e51c93c4a7fd6867bac4a7fe2536d053ff⟩
private def x390 : Box := ⟨(78,⟨[37,23,61,383],[2,1],137960594307,38,384⟩),unpack2331 235 0x1479097002a01aba964224e0692290d2871374914e6654a58e61490c0104f89924330a506008240a524103c54b088052c3e765a14f905a140f5914fe63fa0271be660fefb07187e423f0c7ea73bde16dfa409fed39b060557a5067a4862df0023f365b14f4cc30f31e0c3f6914f0b6f969e7c1836314da186a7cac1c34a0caa07a278257af4264672d6b42bd2d6246144c8ebd4294b0e469b1f023c70f71fc5deff84ded23194569219c8d33a36e329a6fb0bd6177d7e536630bbe1e69b31194b685b988828ce54db33953b5f922316437f26b9daa5b0b55be5ae26419d98864768f0b50dc772ea6209581bc29209e9209d5422403ab6e5a56853c0d685012a5480b8d5c0ca6eb229a6f1741394ded378162d0a02d4b8ad8a7f2d0a7a5914eb65b145f3247eacdf23211acdbe8004546f3b2df5e1e3c8a7a90f0fed3e2453493aa73ff8904ed634f3560f53f39fa4c39fb4fcfaa4e2413879790c0ea7e339f498473ed3f73fe11229ff12081e931b4543799221ce0b4395a08e43c490cfba385b7a4860a8de769becb6df32408fba3e1fc3d45c0cfbe8b819fa7fe7e1fb3285f5d0fd8c3f367eed871fb0d6853ee8f9edfed0e6fe11fd25eff8ff81a40edbf982fac03f668f9e658e1db9e91a485526fd488180d52e8a2064546d463751f4d68249aa58261313df40dcc46e8450c6188cb914319dd4b65f3ab470104d72d76da5803d4bd5ac2c6f5dad75315a8966296531c12b2429920455997956ff1ab12d440c6469ee642c9ee5e9f217996ba09caa190b3a08954323bff8e9d8effeca4712b0ef0e63f98f445adece96ac2e32e55bc96775c485d59904e59819d54ff67552da329feb64c2759dfff23a338badbc6d5cdb723718464df2591ebf5ff31fcc7f31fcc547218a7508862822c0dfe76191b8ef3968e0b8d6cc58debb5c95de98e37192d7c221bf923fa1239b8dca11413aa9⟩
private def x391 : Box := ⟨(74,⟨[443,487,1471,4603],[1],1126265324153043,51,4604⟩),unpack2331 103 0x1cb2844244df25862f5914af8c38c23e0a8dac0a2b9edffa35efc70b9dfbd5b7ed58fe611f0e3e1fe11e59cf066ee3f5f57914e1c9fc861f9a129fb54ffcc0ff0cff0c3f65e81f353f87c003f69f42c9bec11f96f2e3afaeba6ee8f136e8e436de984a697812be743f30e74110ec03d87e980860082703ba21e61fbb43cda19876df30e6e1e8feb8fe83e7fca74ade396b61c23ecbed65ac5c1afd8339d965d04e8b2a638c5e9aa6db9a118796df1a6de4f69e7f69f16f49849f8d3cfc3f03f2d39f87bc867e7b209bd86a79ef61db7d9206c3e1ede3ca70de452530c1fa6fc4efe2d054e6f2b792222e3ffe53e6ca7b6fb6e297413cca76a377e4fc96ebeb6f5dd69bb6c8c5976df45f04904⟩
private def x392 : Box := ⟨(79,⟨[37,23,61],[2,1,1],1080631287,31,62⟩),unpack2331 114 0x1884324400a806a02a99c8c8b392c6459cc8322429d8e8329b87619e68ad6bf6b429d4e2ae066d4818afb4f147a5a7cfe69cedba9cd70330dd1a40e3fe83ea506076a602614a0ce19b8e462385307609dc24860770c35e77d3a53a9be84c440cf209209cc4123c66d7988661c9229d22067ed43f047a77f4feefe9f6e6e7facc8422cf92116704a148e76df9df89419c12433b716061e06a587aeb0fcc008607b603abf2486014e1b7610e80ef1fd62fa8fd1537e34df8ff2ffc732a7e07cb544df30cc43666d5503daacc8e5afd4c78cb6fa9a6190676620802090b8c433c8c81168464180208264e3404aea08e61727be48fe5cef490401046283224598862f1886571902431190a54c4330a4827289a2bc37d0dadaf4fa48268c4317a9862111d9c8c813c8c473462098e3204116e48f53104⟩
private abbrev G (x : Box) (rs : List Box) :=
  checkWith OMA.P61Rows.choices true (rs.map Prod.fst) x.1.1 x.1.2 x.2 = true
private def ticket (x : Box) (rs : List (Ticket true)) (ok : G x (rs.map Subtype.val)) : Ticket true :=
  give x rs (useExact (pool := OMA.P61Rows.choices) OMA.P61Rows.choices_eq_reference ok)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts0 :
  (((G x136 [] ∧ G x137 []) ∧ (G x138 [x137] ∧ G x139 [])) ∧ ((G x140 [] ∧ G x141 [x139,x140]) ∧ (G x142 [] ∧ G x143 [x141,x142]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c136 := ticket x136 [] facts0.1.1.1
private def c137 := ticket x137 [] facts0.1.1.2
private def c138 := ticket x138 [c137] facts0.1.2.1
private def c139 := ticket x139 [] facts0.1.2.2
private def c140 := ticket x140 [] facts0.2.1.1
private def c141 := ticket x141 [c139,c140] facts0.2.1.2
private def c142 := ticket x142 [] facts0.2.2.1
private def c143 := ticket x143 [c141,c142] facts0.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts8 :
  (((G x144 [] ∧ G x145 [x144]) ∧ (G x146 [] ∧ G x147 [])) ∧ ((G x148 [x146,x147] ∧ G x149 [x136,x138,x143,x145,x148]) ∧ (G x150 [] ∧ G x151 [x150]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c144 := ticket x144 [] facts8.1.1.1
private def c145 := ticket x145 [c144] facts8.1.1.2
private def c146 := ticket x146 [] facts8.1.2.1
private def c147 := ticket x147 [] facts8.1.2.2
private def c148 := ticket x148 [c146,c147] facts8.2.1.1
private def c149 := ticket x149 [c136,c138,c143,c145,c148] facts8.2.1.2
private def c150 := ticket x150 [] facts8.2.2.1
private def c151 := ticket x151 [c150] facts8.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts16 :
  (((G x152 [] ∧ G x153 []) ∧ (G x154 [] ∧ G x155 [])) ∧ ((G x156 [x154,x155] ∧ G x157 [x156]) ∧ (G x158 [x153,x157] ∧ G x159 [x152,x158]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c152 := ticket x152 [] facts16.1.1.1
private def c153 := ticket x153 [] facts16.1.1.2
private def c154 := ticket x154 [] facts16.1.2.1
private def c155 := ticket x155 [] facts16.1.2.2
private def c156 := ticket x156 [c154,c155] facts16.2.1.1
private def c157 := ticket x157 [c156] facts16.2.1.2
private def c158 := ticket x158 [c153,c157] facts16.2.2.1
private def c159 := ticket x159 [c152,c158] facts16.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts24 :
  (((G x160 [] ∧ G x161 [x160]) ∧ (G x162 [] ∧ G x163 [])) ∧ ((G x164 [] ∧ G x165 [x163,x164]) ∧ (G x166 [] ∧ G x167 [x166]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c160 := ticket x160 [] facts24.1.1.1
private def c161 := ticket x161 [c160] facts24.1.1.2
private def c162 := ticket x162 [] facts24.1.2.1
private def c163 := ticket x163 [] facts24.1.2.2
private def c164 := ticket x164 [] facts24.2.1.1
private def c165 := ticket x165 [c163,c164] facts24.2.1.2
private def c166 := ticket x166 [] facts24.2.2.1
private def c167 := ticket x167 [c166] facts24.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts32 :
  (((G x168 [] ∧ G x169 [x168]) ∧ (G x170 [] ∧ G x171 [x170])) ∧ ((G x172 [x167,x169,x171] ∧ G x173 []) ∧ (G x174 [x173] ∧ G x175 [x174]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c168 := ticket x168 [] facts32.1.1.1
private def c169 := ticket x169 [c168] facts32.1.1.2
private def c170 := ticket x170 [] facts32.1.2.1
private def c171 := ticket x171 [c170] facts32.1.2.2
private def c172 := ticket x172 [c167,c169,c171] facts32.2.1.1
private def c173 := ticket x173 [] facts32.2.1.2
private def c174 := ticket x174 [c173] facts32.2.2.1
private def c175 := ticket x175 [c174] facts32.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts40 :
  (((G x176 [] ∧ G x177 [x175,x176]) ∧ (G x178 [x177] ∧ G x179 [])) ∧ ((G x180 [x179] ∧ G x181 []) ∧ (G x182 [x181] ∧ G x183 [x182]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c176 := ticket x176 [] facts40.1.1.1
private def c177 := ticket x177 [c175,c176] facts40.1.1.2
private def c178 := ticket x178 [c177] facts40.1.2.1
private def c179 := ticket x179 [] facts40.1.2.2
private def c180 := ticket x180 [c179] facts40.2.1.1
private def c181 := ticket x181 [] facts40.2.1.2
private def c182 := ticket x182 [c181] facts40.2.2.1
private def c183 := ticket x183 [c182] facts40.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts48 :
  (((G x184 [x183] ∧ G x185 [x184]) ∧ (G x186 [x180,x185] ∧ G x187 [x172,x178,x186])) ∧ ((G x188 [] ∧ G x189 [x188]) ∧ (G x190 [] ∧ G x191 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c184 := ticket x184 [c183] facts48.1.1.1
private def c185 := ticket x185 [c184] facts48.1.1.2
private def c186 := ticket x186 [c180,c185] facts48.1.2.1
private def c187 := ticket x187 [c172,c178,c186] facts48.1.2.2
private def c188 := ticket x188 [] facts48.2.1.1
private def c189 := ticket x189 [c188] facts48.2.1.2
private def c190 := ticket x190 [] facts48.2.2.1
private def c191 := ticket x191 [] facts48.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts56 :
  (((G x192 [x190,x191] ∧ G x193 []) ∧ (G x194 [x192,x193] ∧ G x195 [x194])) ∧ ((G x196 [x189,x195] ∧ G x197 []) ∧ (G x198 [] ∧ G x199 [x196,x197,x198]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c192 := ticket x192 [c190,c191] facts56.1.1.1
private def c193 := ticket x193 [] facts56.1.1.2
private def c194 := ticket x194 [c192,c193] facts56.1.2.1
private def c195 := ticket x195 [c194] facts56.1.2.2
private def c196 := ticket x196 [c189,c195] facts56.2.1.1
private def c197 := ticket x197 [] facts56.2.1.2
private def c198 := ticket x198 [] facts56.2.2.1
private def c199 := ticket x199 [c196,c197,c198] facts56.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts64 :
  (((G x200 [] ∧ G x201 []) ∧ (G x202 [x200,x201] ∧ G x203 [x202])) ∧ ((G x204 [x161,x162,x165,x187,x199,x203] ∧ G x205 []) ∧ (G x206 [] ∧ G x207 [x205,x206]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c200 := ticket x200 [] facts64.1.1.1
private def c201 := ticket x201 [] facts64.1.1.2
private def c202 := ticket x202 [c200,c201] facts64.1.2.1
private def c203 := ticket x203 [c202] facts64.1.2.2
private def c204 := ticket x204 [c161,c162,c165,c187,c199,c203] facts64.2.1.1
private def c205 := ticket x205 [] facts64.2.1.2
private def c206 := ticket x206 [] facts64.2.2.1
private def c207 := ticket x207 [c205,c206] facts64.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts72 :
  (((G x208 [] ∧ G x209 [x208]) ∧ (G x210 [] ∧ G x211 [])) ∧ ((G x212 [] ∧ G x213 [x212]) ∧ (G x214 [x213] ∧ G x215 [x211,x214]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c208 := ticket x208 [] facts72.1.1.1
private def c209 := ticket x209 [c208] facts72.1.1.2
private def c210 := ticket x210 [] facts72.1.2.1
private def c211 := ticket x211 [] facts72.1.2.2
private def c212 := ticket x212 [] facts72.2.1.1
private def c213 := ticket x213 [c212] facts72.2.1.2
private def c214 := ticket x214 [c213] facts72.2.2.1
private def c215 := ticket x215 [c211,c214] facts72.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts80 :
  (((G x216 [x209,x210,x215] ∧ G x217 []) ∧ (G x218 [] ∧ G x219 [])) ∧ ((G x220 [x219] ∧ G x221 []) ∧ (G x222 [x218,x220,x221] ∧ G x223 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c216 := ticket x216 [c209,c210,c215] facts80.1.1.1
private def c217 := ticket x217 [] facts80.1.1.2
private def c218 := ticket x218 [] facts80.1.2.1
private def c219 := ticket x219 [] facts80.1.2.2
private def c220 := ticket x220 [c219] facts80.2.1.1
private def c221 := ticket x221 [] facts80.2.1.2
private def c222 := ticket x222 [c218,c220,c221] facts80.2.2.1
private def c223 := ticket x223 [] facts80.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts88 :
  (((G x224 [] ∧ G x225 [x224]) ∧ (G x226 [x225] ∧ G x227 [])) ∧ ((G x228 [] ∧ G x229 []) ∧ (G x230 [] ∧ G x231 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c224 := ticket x224 [] facts88.1.1.1
private def c225 := ticket x225 [c224] facts88.1.1.2
private def c226 := ticket x226 [c225] facts88.1.2.1
private def c227 := ticket x227 [] facts88.1.2.2
private def c228 := ticket x228 [] facts88.2.1.1
private def c229 := ticket x229 [] facts88.2.1.2
private def c230 := ticket x230 [] facts88.2.2.1
private def c231 := ticket x231 [] facts88.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts96 :
  (((G x232 [] ∧ G x233 []) ∧ (G x234 [x232,x233] ∧ G x235 [x231,x234])) ∧ ((G x236 [] ∧ G x237 []) ∧ (G x238 [x236,x237] ∧ G x239 [x235,x238]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c232 := ticket x232 [] facts96.1.1.1
private def c233 := ticket x233 [] facts96.1.1.2
private def c234 := ticket x234 [c232,c233] facts96.1.2.1
private def c235 := ticket x235 [c231,c234] facts96.1.2.2
private def c236 := ticket x236 [] facts96.2.1.1
private def c237 := ticket x237 [] facts96.2.1.2
private def c238 := ticket x238 [c236,c237] facts96.2.2.1
private def c239 := ticket x239 [c235,c238] facts96.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts104 :
  (((G x240 [x228,x229,x230,x239] ∧ G x241 []) ∧ (G x242 [x226,x227,x240,x241] ∧ G x243 [])) ∧ ((G x244 [] ∧ G x245 [x244]) ∧ (G x246 [x243,x245] ∧ G x247 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c240 := ticket x240 [c228,c229,c230,c239] facts104.1.1.1
private def c241 := ticket x241 [] facts104.1.1.2
private def c242 := ticket x242 [c226,c227,c240,c241] facts104.1.2.1
private def c243 := ticket x243 [] facts104.1.2.2
private def c244 := ticket x244 [] facts104.2.1.1
private def c245 := ticket x245 [c244] facts104.2.1.2
private def c246 := ticket x246 [c243,c245] facts104.2.2.1
private def c247 := ticket x247 [] facts104.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts112 :
  (((G x248 [] ∧ G x249 [x247,x248]) ∧ (G x250 [] ∧ G x251 [])) ∧ ((G x252 [] ∧ G x253 []) ∧ (G x254 [] ∧ G x255 [x217,x222,x223,x242,x246,x249,x250,x251,x252,x253,x254]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c248 := ticket x248 [] facts112.1.1.1
private def c249 := ticket x249 [c247,c248] facts112.1.1.2
private def c250 := ticket x250 [] facts112.1.2.1
private def c251 := ticket x251 [] facts112.1.2.2
private def c252 := ticket x252 [] facts112.2.1.1
private def c253 := ticket x253 [] facts112.2.1.2
private def c254 := ticket x254 [] facts112.2.2.1
private def c255 := ticket x255 [c217,c222,c223,c242,c246,c249,c250,c251,c252,c253,c254] facts112.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts120 :
  (((G x256 [] ∧ G x257 []) ∧ (G x258 [x256,x257] ∧ G x259 [])) ∧ ((G x260 [x258,x259] ∧ G x261 [x151,x159,x204,x207,x216,x255,x260]) ∧ (G x262 [] ∧ G x263 [x262]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c256 := ticket x256 [] facts120.1.1.1
private def c257 := ticket x257 [] facts120.1.1.2
private def c258 := ticket x258 [c256,c257] facts120.1.2.1
private def c259 := ticket x259 [] facts120.1.2.2
private def c260 := ticket x260 [c258,c259] facts120.2.1.1
private def c261 := ticket x261 [c151,c159,c204,c207,c216,c255,c260] facts120.2.1.2
private def c262 := ticket x262 [] facts120.2.2.1
private def c263 := ticket x263 [c262] facts120.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts128 :
  (((G x264 [] ∧ G x265 []) ∧ (G x266 [x264,x265] ∧ G x267 [])) ∧ ((G x268 [x267] ∧ G x269 []) ∧ (G x270 [x269] ∧ G x271 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c264 := ticket x264 [] facts128.1.1.1
private def c265 := ticket x265 [] facts128.1.1.2
private def c266 := ticket x266 [c264,c265] facts128.1.2.1
private def c267 := ticket x267 [] facts128.1.2.2
private def c268 := ticket x268 [c267] facts128.2.1.1
private def c269 := ticket x269 [] facts128.2.1.2
private def c270 := ticket x270 [c269] facts128.2.2.1
private def c271 := ticket x271 [] facts128.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts136 :
  (((G x272 [] ∧ G x273 [x272]) ∧ (G x274 [x273] ∧ G x275 [x266,x268,x270,x271,x274])) ∧ ((G x276 [] ∧ G x277 [x276]) ∧ (G x278 [x277] ∧ G x279 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c272 := ticket x272 [] facts136.1.1.1
private def c273 := ticket x273 [c272] facts136.1.1.2
private def c274 := ticket x274 [c273] facts136.1.2.1
private def c275 := ticket x275 [c266,c268,c270,c271,c274] facts136.1.2.2
private def c276 := ticket x276 [] facts136.2.1.1
private def c277 := ticket x277 [c276] facts136.2.1.2
private def c278 := ticket x278 [c277] facts136.2.2.1
private def c279 := ticket x279 [] facts136.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts144 :
  (((G x280 [x279] ∧ G x281 [x278,x280]) ∧ (G x282 [x263,x275,x281] ∧ G x283 [])) ∧ ((G x284 [x283] ∧ G x285 []) ∧ (G x286 [x285] ∧ G x287 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c280 := ticket x280 [c279] facts144.1.1.1
private def c281 := ticket x281 [c278,c280] facts144.1.1.2
private def c282 := ticket x282 [c263,c275,c281] facts144.1.2.1
private def c283 := ticket x283 [] facts144.1.2.2
private def c284 := ticket x284 [c283] facts144.2.1.1
private def c285 := ticket x285 [] facts144.2.1.2
private def c286 := ticket x286 [c285] facts144.2.2.1
private def c287 := ticket x287 [] facts144.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts152 :
  (((G x288 [x287] ∧ G x289 []) ∧ (G x290 [x289] ∧ G x291 [x288,x290])) ∧ ((G x292 [] ∧ G x293 []) ∧ (G x294 [x293] ∧ G x295 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c288 := ticket x288 [c287] facts152.1.1.1
private def c289 := ticket x289 [] facts152.1.1.2
private def c290 := ticket x290 [c289] facts152.1.2.1
private def c291 := ticket x291 [c288,c290] facts152.1.2.2
private def c292 := ticket x292 [] facts152.2.1.1
private def c293 := ticket x293 [] facts152.2.1.2
private def c294 := ticket x294 [c293] facts152.2.2.1
private def c295 := ticket x295 [] facts152.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts160 :
  (((G x296 [] ∧ G x297 []) ∧ (G x298 [] ∧ G x299 [])) ∧ ((G x300 [x296,x297,x298,x299] ∧ G x301 []) ∧ (G x302 [] ∧ G x303 [x302]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c296 := ticket x296 [] facts160.1.1.1
private def c297 := ticket x297 [] facts160.1.1.2
private def c298 := ticket x298 [] facts160.1.2.1
private def c299 := ticket x299 [] facts160.1.2.2
private def c300 := ticket x300 [c296,c297,c298,c299] facts160.2.1.1
private def c301 := ticket x301 [] facts160.2.1.2
private def c302 := ticket x302 [] facts160.2.2.1
private def c303 := ticket x303 [c302] facts160.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts168 :
  (((G x304 [x294,x295,x300,x301,x303] ∧ G x305 []) ∧ (G x306 [] ∧ G x307 [x305,x306])) ∧ ((G x308 [x304,x307] ∧ G x309 [x292,x308]) ∧ (G x310 [] ∧ G x311 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c304 := ticket x304 [c294,c295,c300,c301,c303] facts168.1.1.1
private def c305 := ticket x305 [] facts168.1.1.2
private def c306 := ticket x306 [] facts168.1.2.1
private def c307 := ticket x307 [c305,c306] facts168.1.2.2
private def c308 := ticket x308 [c304,c307] facts168.2.1.1
private def c309 := ticket x309 [c292,c308] facts168.2.1.2
private def c310 := ticket x310 [] facts168.2.2.1
private def c311 := ticket x311 [] facts168.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts176 :
  (((G x312 [x311] ∧ G x313 []) ∧ (G x314 [x313] ∧ G x315 [])) ∧ ((G x316 [x315] ∧ G x317 []) ∧ (G x318 [x314,x316,x317] ∧ G x319 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c312 := ticket x312 [c311] facts176.1.1.1
private def c313 := ticket x313 [] facts176.1.1.2
private def c314 := ticket x314 [c313] facts176.1.2.1
private def c315 := ticket x315 [] facts176.1.2.2
private def c316 := ticket x316 [c315] facts176.2.1.1
private def c317 := ticket x317 [] facts176.2.1.2
private def c318 := ticket x318 [c314,c316,c317] facts176.2.2.1
private def c319 := ticket x319 [] facts176.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts184 :
  (((G x320 [] ∧ G x321 [x320]) ∧ (G x322 [] ∧ G x323 [])) ∧ ((G x324 [x322,x323] ∧ G x325 []) ∧ (G x326 [x325] ∧ G x327 [x324,x326]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c320 := ticket x320 [] facts184.1.1.1
private def c321 := ticket x321 [c320] facts184.1.1.2
private def c322 := ticket x322 [] facts184.1.2.1
private def c323 := ticket x323 [] facts184.1.2.2
private def c324 := ticket x324 [c322,c323] facts184.2.1.1
private def c325 := ticket x325 [] facts184.2.1.2
private def c326 := ticket x326 [c325] facts184.2.2.1
private def c327 := ticket x327 [c324,c326] facts184.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts192 :
  (((G x328 [] ∧ G x329 []) ∧ (G x330 [x328,x329] ∧ G x331 [x330])) ∧ ((G x332 [] ∧ G x333 []) ∧ (G x334 [x332,x333] ∧ G x335 [x331,x334]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c328 := ticket x328 [] facts192.1.1.1
private def c329 := ticket x329 [] facts192.1.1.2
private def c330 := ticket x330 [c328,c329] facts192.1.2.1
private def c331 := ticket x331 [c330] facts192.1.2.2
private def c332 := ticket x332 [] facts192.2.1.1
private def c333 := ticket x333 [] facts192.2.1.2
private def c334 := ticket x334 [c332,c333] facts192.2.2.1
private def c335 := ticket x335 [c331,c334] facts192.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts200 :
  (((G x336 [] ∧ G x337 [x318,x319,x321,x327,x335,x336]) ∧ (G x338 [] ∧ G x339 [])) ∧ ((G x340 [] ∧ G x341 [x340]) ∧ (G x342 [x338,x339,x341] ∧ G x343 [x312,x337,x342]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c336 := ticket x336 [] facts200.1.1.1
private def c337 := ticket x337 [c318,c319,c321,c327,c335,c336] facts200.1.1.2
private def c338 := ticket x338 [] facts200.1.2.1
private def c339 := ticket x339 [] facts200.1.2.2
private def c340 := ticket x340 [] facts200.2.1.1
private def c341 := ticket x341 [c340] facts200.2.1.2
private def c342 := ticket x342 [c338,c339,c341] facts200.2.2.1
private def c343 := ticket x343 [c312,c337,c342] facts200.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts208 :
  (((G x344 [] ∧ G x345 [x344]) ∧ (G x346 [] ∧ G x347 [])) ∧ ((G x348 [x347] ∧ G x349 [x346,x348]) ∧ (G x350 [] ∧ G x351 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c344 := ticket x344 [] facts208.1.1.1
private def c345 := ticket x345 [c344] facts208.1.1.2
private def c346 := ticket x346 [] facts208.1.2.1
private def c347 := ticket x347 [] facts208.1.2.2
private def c348 := ticket x348 [c347] facts208.2.1.1
private def c349 := ticket x349 [c346,c348] facts208.2.1.2
private def c350 := ticket x350 [] facts208.2.2.1
private def c351 := ticket x351 [] facts208.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts216 :
  (((G x352 [] ∧ G x353 [x351,x352]) ∧ (G x354 [x353] ∧ G x355 [x354])) ∧ ((G x356 [x355] ∧ G x357 []) ∧ (G x358 [x356,x357] ∧ G x359 [x358]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c352 := ticket x352 [] facts216.1.1.1
private def c353 := ticket x353 [c351,c352] facts216.1.1.2
private def c354 := ticket x354 [c353] facts216.1.2.1
private def c355 := ticket x355 [c354] facts216.1.2.2
private def c356 := ticket x356 [c355] facts216.2.1.1
private def c357 := ticket x357 [] facts216.2.1.2
private def c358 := ticket x358 [c356,c357] facts216.2.2.1
private def c359 := ticket x359 [c358] facts216.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts224 :
  (((G x360 [] ∧ G x361 [x360]) ∧ (G x362 [x361] ∧ G x363 [x362])) ∧ ((G x364 [x345,x349,x350,x359,x363] ∧ G x365 [x284,x286,x291,x309,x310,x343,x364]) ∧ (G x366 [] ∧ G x367 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c360 := ticket x360 [] facts224.1.1.1
private def c361 := ticket x361 [c360] facts224.1.1.2
private def c362 := ticket x362 [c361] facts224.1.2.1
private def c363 := ticket x363 [c362] facts224.1.2.2
private def c364 := ticket x364 [c345,c349,c350,c359,c363] facts224.2.1.1
private def c365 := ticket x365 [c284,c286,c291,c309,c310,c343,c364] facts224.2.1.2
private def c366 := ticket x366 [] facts224.2.2.1
private def c367 := ticket x367 [] facts224.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts232 :
  (((G x368 [] ∧ G x369 []) ∧ (G x370 [] ∧ G x371 [x368,x369,x370])) ∧ ((G x372 [x371] ∧ G x373 []) ∧ (G x374 [] ∧ G x375 [x373,x374]))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c368 := ticket x368 [] facts232.1.1.1
private def c369 := ticket x369 [] facts232.1.1.2
private def c370 := ticket x370 [] facts232.1.2.1
private def c371 := ticket x371 [c368,c369,c370] facts232.1.2.2
private def c372 := ticket x372 [c371] facts232.2.1.1
private def c373 := ticket x373 [] facts232.2.1.2
private def c374 := ticket x374 [] facts232.2.2.1
private def c375 := ticket x375 [c373,c374] facts232.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts240 :
  (((G x376 [x375] ∧ G x377 []) ∧ (G x378 [] ∧ G x379 [x378])) ∧ ((G x380 [x379] ∧ G x381 []) ∧ (G x382 [x377,x380,x381] ∧ G x383 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c376 := ticket x376 [c375] facts240.1.1.1
private def c377 := ticket x377 [] facts240.1.1.2
private def c378 := ticket x378 [] facts240.1.2.1
private def c379 := ticket x379 [c378] facts240.1.2.2
private def c380 := ticket x380 [c379] facts240.2.1.1
private def c381 := ticket x381 [] facts240.2.1.2
private def c382 := ticket x382 [c377,c380,c381] facts240.2.2.1
private def c383 := ticket x383 [] facts240.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts248 :
  (((G x384 [] ∧ G x385 []) ∧ (G x386 [] ∧ G x387 [x384,x385,x386])) ∧ ((G x388 [] ∧ G x389 [x387,x388]) ∧ (G x390 [x282,x365,x366,x367,x372,x376,x382,x383,x389] ∧ G x391 []))) :=
  ⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c384 := ticket x384 [] facts248.1.1.1
private def c385 := ticket x385 [] facts248.1.1.2
private def c386 := ticket x386 [] facts248.1.2.1
private def c387 := ticket x387 [c384,c385,c386] facts248.1.2.2
private def c388 := ticket x388 [] facts248.2.1.1
private def c389 := ticket x389 [c387,c388] facts248.2.1.2
private def c390 := ticket x390 [c282,c365,c366,c367,c372,c376,c382,c383,c389] facts248.2.2.1
private def c391 := ticket x391 [] facts248.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facts256 :
  G x392 [x149,x261,x390,x391] :=
  (by decide +kernel)
private def c392 := ticket x392 [c149,c261,c390,c391] facts256
theorem certified : Closed true (79,⟨[37,23,61],[2,1,1],1080631287,31,62⟩) := c392.property
end OMA.ElevenPresent211PairP61

/-! This wrapper follows the exact statement proposed in CBaquero's PR 82796. -/
namespace OMA.ElevenPair211Bridge

theorem registered61 {fuel : ℕ} (done : ElevenGuidedFullChunks.Closed true
    (fuel, ⟨[37,23,61],[2,1,1],1080631287,31,62⟩)) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.H2 := by
  refine ⟨261, ?_⟩
  intro a S _ ha _ pr bal excluded total small two _
  exact (minimum61 done ha pr bal (fun r hr => (excluded r hr).2.2) total small two).elim

end OMA.ElevenPair211Bridge

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.ElevenPair211Bridge.registered61 OMA.ElevenPresent211PairP61.certified
