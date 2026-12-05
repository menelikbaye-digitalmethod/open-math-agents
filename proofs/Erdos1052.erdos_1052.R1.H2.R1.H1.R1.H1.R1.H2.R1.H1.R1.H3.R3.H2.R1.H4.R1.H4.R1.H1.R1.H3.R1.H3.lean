import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1

/-! Exclude the exceptional ordinary-prime triple in the ones charge profile. -/

/-
# Two certified partitions in the exponent-eleven branch of Erdős problem 1052

This file is self-contained over the accepted parent reduction. It covers the
normalized balance with five factors of three remaining, at exponent a ≥ 262.
If 37 is present, its removal leaves at least two primes with successors divisible
by three. If 37 is absent, removing the forced 23 and 31 still leaves at least
two such primes. The exact partitions [5] and [4], respectively, are excluded.

The proof classifies the remaining three-adic valuations, enumerates all possible
least primes in a finite interval, and bounds the weight of every possible
completion. The recursive Boolean checker has a proved soundness theorem.
Two closed kernel computations finish the single-part jobs. The theorem
`OMA.ElevenVerifiedCensus.normalized_from_remaining` identifies the six present
jobs and four absent jobs still required for this route to the full bound.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

Verified with Lean 4.33.1 and formal-conjectures commit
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

def threshold : ℕ := 2^131 * 2^131

theorem threshold_le {a : ℕ} (ha : 262≤a) : threshold≤2^a := by
  have floor : 131≤a-131 := by omega
  have powers : (2:ℕ)^131≤2^(a-131) := Nat.pow_le_pow_right (by decide) floor
  calc
    threshold = (2:ℕ)^131*2^131 := rfl
    _ ≤ 2^(a-131)*2^131 := Nat.mul_le_mul_right _ powers
    _ = 2^a := by rw [←pow_add]; congr 1; omega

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
  have Hle : threshold≤2^a := threshold_le ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (by unfold threshold; positivity : 0<threshold) Hle r.small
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
  have Hle : threshold≤2^a := threshold_le ha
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
    exact threshold_le ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; positivity : 0<threshold) Hle r.small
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


end OMA.ElevenReplaySound


/- The q = 47 starting profiles and their least residual primes. The census and forest lemmas are by @kaleidoKurt. -/


/- Restore the H4 balance after the first two residual primes 31 and 47.
The forest and the census of @kaleidoKurt supply the verified transition. -/

/- The q = 47 starting profiles and their least residual primes. The census and forest lemmas are by @kaleidoKurt. -/


/- Restore the H4 balance after the first two residual primes 31 and 47.
The forest and the census of @kaleidoKurt supply the verified transition. -/
namespace OMA.FortySeven
open Finset OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenCensusReplay

def along (parts ps : List ℕ) : Node := ps.foldl after (start true parts)
theorem restore {a : ℕ} {R : Finset ℕ}
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5) :
    let T := insert 37 (insert 31 (insert 47 R))
    InitialPrime T ∧ ElevenPartitionStart.balance a T ∧
    (∀ p∈T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) ∧
    (∃! p, p∈T ∧ 19∣p+1) ∧ (∑ p∈T,cost p) = 5 := by
  dsimp only
  have absent {x : ℕ} (hx : x≤47) : x∉R := fun h => (not_lt_of_ge hx) (pr x h).1
  have h47 : 47∉R := absent (by decide)
  have h31 : 31∉insert 47 R := by simp [absent (by decide : 31≤47)]
  have h37 : 37∉insert 31 (insert 47 R) := by simp [absent (by decide : 37≤47)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · decide
    · decide
    · decide
    · obtain ⟨_,pp,p2,off⟩ := pr p hp
      refine ⟨pp,p2,?_⟩
      simp only [mem_insert,mem_singleton,not_or] at off ⊢
      tauto
  · unfold ElevenPartitionStart.balance
    simp only [prod_insert h37,prod_insert h31,prod_insert h47]
    calc
      _ = 19*((2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1))) := by ring
      _ = _ := by rw [bal]; ring
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · decide
    · decide
    · decide
    · exact ⟨(unused p hp).1,(unused p hp).2.2⟩
  · refine ⟨37,⟨by simp,by decide⟩,?_⟩
    rintro p ⟨hp,hd⟩
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · rfl
    · exact ((by decide : ¬19∣31+1) hd).elim
    · exact ((by decide : ¬19∣47+1) hd).elim
    · exact ((unused p hp).2.1 hd).elim
  · simp only [sum_insert h37,sum_insert h31,sum_insert h47,cost,
      show (37+1 : ℕ).factorization 3=0 by decide +kernel,
      show (31+1 : ℕ).factorization 3=0 by decide +kernel,
      show (47+1 : ℕ).factorization 3=1 by decide +kernel,zero_add]
    simpa only [show (47+1 : ℕ).factorization 3=1 by decide +kernel,Nat.add_comm] using budget

theorem live_from_h4 {a : ℕ} {R : Finset ℕ}
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5) :
    let profile := encode (partition (insert 31 (insert 47 R)))
    profile∈jobs true ∧ Realizes true a (along profile [31,47]) R := by
  let T := insert 37 (insert 31 (insert 47 R))
  have absent {x : ℕ} (hx : x≤47) : x∉R := fun h => (not_lt_of_ge hx) (pr x h).1
  have h47 : 47∉R := absent (by decide)
  have h31 : 31∉insert 47 R := by simp [absent (by decide : 31≤47)]
  have h37 : 37∉insert 31 (insert 47 R) := by simp [absent (by decide : 37≤47)]
  obtain ⟨prT,balT,noT,_,sumT⟩ := restore pr bal unused budget
  obtain ⟨hj,r⟩ := present_start (T:=T) prT balT (fun p hp => (noT p hp).2) sumT (by simp [T])
  have e37 : T.erase 37 = insert 31 (insert 47 R) := erase_insert h37
  rw [e37] at hj r
  have l31 (p : ℕ) (hp : p∈insert 31 (insert 47 R)) : 31≤p := by
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|hr
    · decide
    · decide
    · have := (pr p hr).1; omega
  have r31 := after_realizes r (mem_insert_self 31 _) l31 (by decide)
  rw [erase_insert h31] at r31
  have l47 (p : ℕ) (hp : p∈insert 47 R) : 47≤p := by
    rcases mem_insert.mp hp with rfl|hr
    · exact le_rfl
    · exact (pr p hr).1.le
  have r47 := after_realizes r31 (mem_insert_self 47 _) l47 (by decide)
  rw [erase_insert h47] at r47
  exact ⟨hj,r47⟩

end OMA.FortySeven

namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
theorem raise_floor {side a s S} (r : Realizes side a s S) {k : ℕ}
    (hs : ∀ p∈S,k≤p) : Realizes side a {s with first:=max s.first k} S :=
  {r with lower := fun p hp => max_le (r.lower p hp) (hs p hp),
          first_two := r.first_two.trans (le_max_left _ _)}

def raised (s : Node) (W : ℕ) : Node := {s with first:=max s.first (W+1)}

def may_take (s : Node) (p : ℕ) : Bool :=
  s.denominator % ((p+1)/2^(valuation 2 128 (p+1))) == 0

theorem may_take_true {side a s S p} (r : Realizes side a s S) (hp : p∈S)
    (least : ∀ q∈S,p≤q) (limit : p+1<2^128) : may_take s p=true := by
  obtain ⟨_,_,shape,dvd,_,_⟩ := advance r.state hp least
  have v := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have eq : (p+1)/2^((p+1).factorization 2)=oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  simpa only [may_take,v,eq,r.den,beq_iff_eq] using Nat.mod_eq_zero_of_dvd dvd

def hasWindow (s : Node) : Bool :=
  decide (2^s.twos<2*s.denominator ∧ 2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128)

theorem window_data {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (safe : hasWindow s=true) :
    (∀ p∈S,floor s≤p) ∧ ∃ p∈S,p≤ceiling s := by
  obtain ⟨up,gap,limit⟩ : 2^s.twos<2*s.denominator ∧
      2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128 := of_decide_eq_true safe
  obtain ⟨p,hp,hs,least,_⟩ := next_live r ha up gap limit
  obtain ⟨lo,hi⟩ := choice_bounds hp
  exact ⟨fun q hq => lo.trans (least q hq),p,hs,hi⟩

def binaryRoot (p : ℕ) : Bool := p+1 == 2^(p+1).log2

end OMA.SixtyOneWindow

namespace Core243Event

def windowDoubles (H L fuel z : ℕ) : List ℕ :=
  if z=0 then [] else
    let k := if z≤L then (L/z).log2+1 else 0
    if fuel≤k then [] else doubles H (fuel-k) (z <<< k)

def fastCandidates (K b lo hi : ℕ) (slots : List ℕ) : List ℕ :=
  let js := List.range (b+1)
  (products (hi+1) slots).flatMap fun d =>
    js.flatMap fun j =>
      (windowDoubles (hi+1) (lo+1) K (2*(3^j*d))).map (fun z => z-1)

private theorem doubles_empty {H z : ℕ} (fuel : ℕ) (above : H<z) :
    doubles H fuel z=[] := by cases fuel <;> simp [doubles,Nat.not_le.mpr above]

private theorem doubles_bounds {H fuel z x : ℕ} (mem : x∈doubles H fuel z) :
    z≤x ∧ x≤H := by
  induction fuel generalizing z with
  | zero => simp [doubles] at mem
  | succ f ih =>
    rw [doubles] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl|rest
      · omega
      · have := ih rest
        omega
    · contradiction

private theorem filter_skip {H L : ℕ} (fuel z k : ℕ)
    (skip : ∀ t<k, z*2^t≤L) :
    (doubles H fuel z).filter (fun x => decide (L<x)) =
      (doubles H (fuel-k) (z*2^k)).filter (fun x => decide (L<x)) := by
  induction k generalizing fuel z with
  | zero => simp
  | succ k ih =>
    have drop : z≤L := by simpa using skip 0 (Nat.succ_pos _)
    have tail : ∀ t<k, (2*z)*2^t≤L := by
      intro t ht
      have h := skip (t+1) (by omega)
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
    cases fuel with
    | zero => simp [doubles]
    | succ f =>
      have head : (doubles H (f+1) z).filter (fun x => decide (L<x)) =
          (doubles H f (2*z)).filter (fun x => decide (L<x)) := by
        by_cases hz : z≤H
        · simp [doubles,hz,show ¬L<z by omega]
        · rw [doubles_empty _ (by omega),doubles_empty _ (by omega)]
      rw [head,ih f (2*z) tail]
      simp only [Nat.succ_sub_succ_eq_sub,pow_succ,mul_assoc,mul_comm]

theorem windowDoubles_eq (H L fuel z : ℕ) :
    windowDoubles H L fuel z = (doubles H fuel z).filter (fun x => decide (L<x)) := by
  by_cases zero : z=0
  · subst z
    simp only [windowDoubles]
    induction fuel with
    | zero => rfl
    | succ n ih => simpa [doubles] using ih
  let k := if z≤L then (L/z).log2+1 else 0
  have pos : 0<z := Nat.pos_of_ne_zero zero
  have dropped : ∀ t<k, z*2^t ≤ L := by
    intro t ht
    by_cases low : z≤L
    · simp only [k,low,if_true] at ht
      have dp : L/z ≠ 0 := (Nat.div_pos low pos).ne'
      have le : 2^t ≤ L/z := (Nat.le_log2 dp).mp (by omega)
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le pos).mp le
    · simp [k,low] at ht
  have first : L<z*2^k := by
    by_cases low : z≤L
    · simp only [k,low,if_true]
      have lt : L/z < 2^((L/z).log2+1) := Nat.lt_log2_self
      simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul pos).mp lt
    · simpa [k,low] using (Nat.lt_of_not_ge low)
  rw [filter_skip fuel z k dropped]
  have all : (doubles H (fuel-k) (z*2^k)).filter (fun x => decide (L<x)) =
      doubles H (fuel-k) (z*2^k) :=
    List.filter_eq_self.mpr fun x hx => by simpa using first.trans_le (doubles_bounds hx).1
  rw [all]
  unfold windowDoubles
  rw [if_neg zero]
  change (if fuel≤k then [] else doubles H (fuel-k) (z <<< k)) = _
  rw [Nat.shiftLeft_eq]
  split
  · rename_i short
    rw [Nat.sub_eq_zero_of_le short]
    rfl
  · rfl

private theorem window_pred (lo hi : ℕ) (xs : List ℕ) (upper : ∀ x∈xs, x≤hi+1) :
    (xs.filter (fun z => decide (lo+1<z))).map (fun z => z-1) =
      (xs.map (fun z => z-1)).filter (fun p => decide (lo<p ∧ p≤hi)) := by
  rw [List.filter_map]
  apply congrArg (List.map (fun z : ℕ => z-1))
  apply List.filter_congr
  intro x hx
  have ub := upper x hx
  have same : (lo+1<x) ↔ (lo<x-1 ∧ x-1≤hi) := by omega
  simp only [Function.comp_apply,same]

theorem fastCandidates_eq (K b lo hi : ℕ) (slots : List ℕ) :
    fastCandidates K b lo hi slots = candidates K b lo hi slots := by
  unfold fastCandidates candidates shifts
  simp only [List.map_flatMap,List.filter_flatMap]
  congr 1
  funext d
  congr 1
  funext j
  rw [windowDoubles_eq]
  exact window_pred lo hi _ (fun _ hx => (doubles_bounds hx).2)

end Core243Event

namespace OMA.FortySevenCatalog
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge ElevenReplayCap
open SixtyOneWindow (hasWindow window_data)

private def row (s : Node) (ps : List ℕ) (p w : ℕ) :=
  ps.contains p || !validShape s.parts p || (excluded true).contains p ||
    decide (1<w ∧ w<p ∧ w∣p) || excludesComposite p

def rows (s : Node) (ps : List ℕ) : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | p::xs,w::ws => row s ps p w && rows s ps xs ws

private theorem rows_sound {a s S p ps xs ws} (r : Realizes true a s S) (hp : p∈S)
    (shape : validShape s.parts p=true) (mem : p∈xs) (ok : rows s ps xs ws=true) : p∈ps := by
  have pp := (r.state.future p hp).1
  induction xs generalizing ws with
  | nil => simp at mem
  | cons q qs ih =>
    cases ws with
    | nil => simp [rows] at ok
    | cons w ws =>
      simp only [rows,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|next
      · have exc : p∉excluded true := fun h => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr h) hp
        have pr : excludesComposite p=false := Bool.eq_false_iff.mpr fun h => excludesComposite_sound h pp
        have nodiv : ¬(1<w ∧ w<p ∧ w∣p) := by
          rintro ⟨one,lt,dv⟩
          rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega
        simpa [row,shape,exc,nodiv,pr] using ok.1
      · exact ih next ok.2

def raw (s : Node) (h : ℕ) := Core243Event.fastCandidates 128 s.parts.sum (floor s-1) h s.openPrimes

private theorem named {a s S p h ps ws} (r : Realizes true a s S) (hp : p∈S) (_lim : p+1<2^128)
    (mem : p∈choices true s (floor s) h) (ok : rows s ps (raw s h) ws=true) : p∈ps := by
  simp only [choices,List.mem_insertionSort,List.mem_filter] at mem
  have shape := mem.2
  simp only [Bool.and_eq_true] at shape
  apply rows_sound r hp shape.1.2 _ ok
  simpa only [raw,Core243Event.fastCandidates_eq] using mem.1

private theorem custom_cap {a s S h q qs ws} (r : Realizes true a s S)
    (lo : ∀p∈S,floor s≤p) (bound : h+1<2^128)
    (order : (q::qs).Pairwise (·≤·)) (range : ∀p∈q::qs,2≤p ∧ p≤h)
    (ok : rows s (q::qs) (raw s h) ws=true) (within : ∃p∈S,p≤h) :
    (∏p∈S,ElevenForest.AW p) ≤ val (cap (q::qs) s q h) := by
  have original := choices_catalog (present:=true) r.state r.nodup (r.first_two.trans (le_max_left _ _))
    lo bound (fun p hp next lim => choice_mem r hp next lim)
  apply cap_sound r.state _ r.nodup rfl (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (bounded_cost (r.state.total.le.trans r.small)) within
  constructor
  · exact List.pairwise_map.mpr order
  · rintro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact range p hp
  · intro p hp ph old
    obtain ⟨v,hv,tagEq⟩ := List.mem_map.mp (original.cover p hp ph old)
    have key : v=p := congrArg ElevenRemainingWeight.Entry.p tagEq
    subst v
    exact List.mem_map.mpr ⟨p,named r hp (by omega) hv ok,tagEq⟩

def capCut (s : Node) (h q : ℕ) (qs : List ℕ) :=
  let v := cap (q::qs) s q h
  decide (2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold))

private theorem cut_sound {a s S h q qs} (r : Realizes true a s S) (ha : 262≤a)
    (wt : (∏p∈S,ElevenForest.AW p) ≤ val (cap (q::qs) s q h))
    (ok : capCut s h q qs=true) : False := by
  let v := cap (q::qs) s q h
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  have bound : (v.denominator:ℚ)*W ≤ v.numerator := by
    change W ≤ (v.numerator:ℚ)/v.denominator at wt
    by_cases zero : v.denominator=0
    · simp [zero]
    · simpa only [mul_comm] using (le_div_iff₀ (show (0:ℚ)<v.denominator by exact_mod_cast Nat.pos_of_ne_zero zero)).mp wt
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have relate : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ ((2^s.twos:ℕ):ℚ)*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(((2^s.twos:ℕ):ℚ)*W*((threshold:ℚ)+1)) := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring
  have no : s.denominator*v.denominator*(2*threshold)≤2^s.twos*v.numerator*(threshold+1) := by exact_mod_cast relate
  exact (not_lt_of_ge no) (of_decide_eq_true ok)

inductive ProofTree where
  | above
  | split (ws : List ℕ) (next : List (ℕ×ProofTree))
  | bound (H : ℕ) (ps ws : List ℕ)
  | exit

def sameNode (s t : Node) :=
  s.first==t.first && s.twos==t.twos && s.denominator==t.denominator && s.parts==t.parts && s.openPrimes==t.openPrimes

private theorem sameNode_sound {s t} (h : sameNode s t=true) : s=t := by
  cases s;cases t
  simp only [sameNode,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def validate (exits : List Node) : ℕ → Node → ProofTree → Bool
  | 0,_,_ => false
  | _fuel+1,s,.above => decide (2*s.denominator≤2^s.twos)
  | _fuel+1,s,.exit => exits.any (sameNode s)
  | fuel+1,s,.split ws next =>
    hasWindow s && rows s (next.map Prod.fst) (raw s (ceiling s)) ws &&
      next.all (fun z => validate exits fuel (after s z.1) z.2)
  | _fuel+1,s,.bound H ps ws => hasWindow s && decide (ceiling s≤H ∧ H+1<2^128) &&
    rows s ps (raw s H) ws && match ps with
      | [] => decide (H=ceiling s)
      | q::qs => decide ((q::qs).Pairwise (·≤·) ∧ ∀p∈q::qs,2≤p ∧ p≤H) && capCut s H q qs

theorem validate_sound {a : ℕ} (ha : 262≤a) (ends : List Node)
    (closed : ∀s∈ends,∀S,¬Realizes true a s S) (fuel : ℕ) {s t S}
    (ok : validate ends fuel s t=true) (r : Realizes true a s S) : False := by
  induction fuel generalizing s t S with
  | zero => simp [validate] at ok
  | succ f ih =>
    cases t with
    | above => exact (not_le_of_gt (below_two r ha)) (of_decide_eq_true ok)
    | exit =>
      obtain ⟨u,hu,ss⟩ := List.any_eq_true.mp ok
      exact closed u hu _ ((sameNode_sound ss) ▸ r)
    | split ws next =>
      simp only [validate,Bool.and_eq_true] at ok
      obtain ⟨⟨win,tab⟩,children⟩ := ok
      simp only [hasWindow,decide_eq_true_eq] at win
      obtain ⟨p,choice,mem,least,short⟩ := next_live r ha win.1 win.2.1 win.2.2
      obtain ⟨⟨q,k⟩,hq,eq⟩ := List.mem_map.mp (named r mem short choice tab)
      dsimp only at eq
      subst q
      exact ih (List.all_eq_true.mp children (p,k) hq) (after_realizes r mem least short)
    | bound H ps ws =>
      simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨win,bounds⟩,tab⟩,numeric⟩ := ok
      have info := window_data r ha win
      obtain ⟨p,hp,ph⟩ := info.2
      have inside : p≤H := ph.trans bounds.1
      cases ps with
      | nil =>
        have eq : H=ceiling s := of_decide_eq_true numeric
        subst H
        have code := win
        simp only [hasWindow,decide_eq_true_eq] at code
        obtain ⟨t,choice,member,_,short⟩ := next_live r ha code.1 code.2.1 code.2.2
        exact List.not_mem_nil (named r member short choice tab)
      | cons q qs =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at numeric
        exact cut_sound r ha (custom_cap r info.1 bounds.2 numeric.1.1 numeric.1.2 tab ⟨p,hp,inside⟩) numeric.2

end OMA.FortySevenCatalog

namespace OMA.FortySevenWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound SixtyOneWindow

theorem window_budget {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈S.filter (fun p => p≤W),AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.length) *
        (((W:ℚ)+1)/(W-3))) := by
  classical
  let small := S.filter (fun p => p≤W)
  let far := S \ small
  let pool := s.openPrimes.toFinset ∪ small
  let spent := small.biUnion used
  let O := pool \ spent
  have ss : small⊆S := filter_subset _ _
  have sk : small⊆K := by
    intro p hp
    exact complete p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have farS : far⊆S := sdiff_subset
  have tail (p : ℕ) (hp : p∈far) : W<p := by
    by_contra! le
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨farS hp,le⟩)
  obtain ⟨edges,unique,square⟩ := graph r.state
  have spentPool : spent⊆pool := by
    intro c hc
    obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hc
    obtain ⟨pp,n2,n3,dv⟩ := used_iff.mp hc
    rcases mem_union.mp (edges _ (ss hp) _ pp n2 n3 dv) with old|future
    · exact mem_union_left _ old
    · have pg := (r.state.future p (ss hp)).1
      have five := (r.state.future p (ss hp)).2
      have odd := Nat.odd_iff.mp (pg.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have cop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pp).mpr n2.symm
      have hl := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd even dv)
      exact mem_union_right _ (mem_filter.mpr ⟨future,(show c≤p by omega).trans (mem_filter.mp hp).2⟩)
  have dis : Disjoint O far := by
    apply disjoint_left.mpr
    intro p hp hf
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact disjoint_left.mp r.state.disjoint ho (farS hf)
    · exact (mem_sdiff.mp hf).2 hs
  have oldPrime (p : ℕ) (hp : p∈O) : p.Prime ∧ 5≤p := by
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact r.state.old _ ho
    · exact r.state.future _ (ss hs)
  have futureEdges (p : ℕ) (hp : p∈far) (c : ℕ) (pc : c.Prime) (c2 : c≠2) (c3 : c≠3)
      (dv : c∣p+1) : c∈O∪far := by
    have fresh : c∉spent := by
      intro hc
      obtain ⟨q,hq,child⟩ := mem_biUnion.mp hc
      have eq := unique p (farS hp) q (ss hq) c pc c2 c3 dv (used_iff.mp child).2.2.2
      exact (mem_sdiff.mp hp).2 (eq ▸ hq)
    rcases mem_union.mp (edges p (farS hp) c pc c2 c3 dv) with old|future
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ old,fresh⟩)
    · by_cases hs : c∈small
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ hs,fresh⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨future,hs⟩)
  have cap := geometric_far_weight O far W (far.filter (fun p => 3∣p+1)).card hw oldPrime (fun p hp => r.state.future _ (farS hp))
    dis futureEdges (fun p hp q hq => unique p (farS hp) q (farS hq)) le_rfl tail
  let roots := small.filter (fun p => binaryRoot p=true ∨ 3∣p+1)
  have rootsK : roots ⊆ (K.filter (fun p => binaryRoot p=true))∪small.filter (fun p => 3∣p+1) := by
    intro p hp
    obtain ⟨hs,h|h⟩ := mem_filter.mp hp
    · exact mem_union_left _ (mem_filter.mpr ⟨sk hs,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)
  have consumes (p : ℕ) (hp : p∈small\roots) : (used p).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro em
    have hs := (mem_sdiff.mp hp).1
    have no3 : ¬3∣p+1 := fun hd => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hs,Or.inr hd⟩)
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd no3
    have shape := candidate_shape (square p (ss hs))
    rw [em,prod_empty,mul_one,zero,pow_zero,mul_one] at shape
    apply (mem_sdiff.mp hp).2
    apply mem_filter.mpr
    refine ⟨hs,Or.inl ?_⟩
    have lg := congrArg Nat.log2 shape
    rw [Nat.log2_two_pow] at lg
    exact beq_iff_eq.mpr (shape.trans (congrArg (fun k : ℕ => 2^k) lg.symm))
  let choose (p : ℕ) : ℕ := if hn : (used p).Nonempty then (used p).min' hn else 0
  have member (p : ℕ) (hp : p∈small\roots) : choose p∈used p := by
    simp only [choose,dif_pos (consumes p hp)]
    exact min'_mem _ _
  have inject : (small\roots).card ≤ spent.card := by
    apply card_le_card_of_injOn choose
    · intro p hp
      exact mem_biUnion.mpr ⟨p,(mem_sdiff.mp hp).1,member p hp⟩
    · intro p hp q hq eq
      obtain ⟨pc,c2,c3,dv⟩ := used_iff.mp (member p hp)
      exact unique p (ss (mem_sdiff.mp hp).1) q (ss (mem_sdiff.mp hq).1) _ pc c2 c3 dv
        ((eq.symm ▸ used_iff.mp (member q hq)).2.2.2)
  have cardO : O.card+(far.filter (fun p => 3∣p+1)).card ≤
      s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.length := by
    have c1 := card_sdiff_add_card_eq_card spentPool
    have c2 := card_sdiff_add_card_eq_card (show roots⊆small from filter_subset _ _)
    have c3 : pool.card ≤ s.openPrimes.toFinset.card+small.card := card_union_le _ _
    have c4 := (card_le_card rootsK).trans (card_union_le _ _)
    have small3 : small.filter (fun p => 3∣p+1) ⊆ S.filter (fun p => 3∣p+1) := by
      intro p hp
      exact mem_filter.mpr ⟨ss (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    have split3 : far.filter (fun p => 3∣p+1) =
        S.filter (fun p => 3∣p+1) \ small.filter (fun p => 3∣p+1) := by
      ext p
      simp only [far,mem_filter,mem_sdiff]
      tauto
    have counted := (length_eq r).trans (recipient_count S (bounded_cost (r.state.total.le.trans r.small)))
    have c5 := card_sdiff_add_card_eq_card small3
    rw [←split3,←counted] at c5
    change (pool\spent).card+_ ≤ _
    omega
  have wpos : 0<(W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ)≤((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0≤((W:ℚ)+1)/(W-3) := by
    have : (4:ℚ)≤W := by exact_mod_cast hw
    apply div_nonneg <;> linarith
  have farCap := cap.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base
    (by simpa only [Nat.add_zero] using cardO)) tailpos)
  rw [← prod_sdiff (f:=AW) ss,mul_comm]
  exact mul_le_mul_of_nonneg_left farCap (Finset.prod_nonneg (fun p _ => by unfold AW;positivity))

end OMA.FortySevenWindow


/- Integer finite-window checks with a constant bound for the unknown tail. -/
namespace OMA.FortySevenWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound SixtyOneWindow

def chosen (S : Finset ℕ) : List ℕ → ℚ
  | [] => 1
  | p::xs => if p∈S then AW p*chosen S xs else chosen S xs

private theorem chosen_ge (S : Finset ℕ) (xs : List ℕ) : 1≤chosen S xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [chosen]
    split
    · have h : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
      exact one_le_mul_of_one_le_of_one_le h ih
    · exact ih

private theorem aw_times {p : ℕ} (pos : 0<p) : AW p*(p:ℚ)=(p:ℚ)+1 := by
  have nz : (p:ℚ)≠0 := by exact_mod_cast pos.ne'
  unfold AW
  field_simp

def numerator (xs : List ℕ) := (xs.map (·+1)).prod

private theorem chosen_bound (S : Finset ℕ) (xs : List ℕ) (pos : ∀p∈xs,0<p) :
    chosen S xs*(xs.prod:ℚ) ≤ (numerator xs:ℚ) := by
  induction xs with
  | nil => simp [chosen,numerator]
  | cons p ps ih =>
    have pp := pos p List.mem_cons_self
    have bound := ih (fun q hq => pos q (List.mem_cons_of_mem _ hq))
    change _≤(((p+1)*numerator ps:ℕ):ℚ)
    rw [List.prod_cons]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    simp only [chosen]
    split
    · calc
        _ = (AW p*(p:ℚ))*(chosen S ps*(ps.prod:ℚ)) := by ring
        _ ≤ _ := by rw [aw_times pp];exact mul_le_mul_of_nonneg_left bound (by positivity)
    · calc
        _ = (p:ℚ)*(chosen S ps*(ps.prod:ℚ)) := by ring
        _ ≤ (p:ℚ)*(numerator ps:ℚ) := mul_le_mul_of_nonneg_left bound (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem chosen_erase (S : Finset ℕ) (p : ℕ) (xs : List ℕ) (absent : p∉xs) :
    chosen (S.erase p) xs=chosen S xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    have ne : q≠p := fun eq => absent (eq ▸ List.mem_cons_self)
    have rest := ih (fun h => absent (List.mem_cons_of_mem _ h))
    simp [chosen,ne,rest]

theorem chosen_eq (S : Finset ℕ) (xs : List ℕ) (nd : xs.Nodup) :
    chosen S xs = ∏p∈xs.toFinset.filter (·∈S),AW p := by
  induction xs with
  | nil => simp [chosen]
  | cons p ps ih =>
    obtain ⟨off,nd⟩:=List.nodup_cons.mp nd
    by_cases hp : p∈S <;> simp [chosen,hp,Finset.filter_insert,ih nd,off]

def enough (n d P Q u v : ℕ) := decide (d≤n ∨ n*P*u<d*Q*v)

private theorem enough_sound {n d u v : ℕ} {S : Finset ℕ} {xs : List ℕ}
    (pos : ∀p∈xs,0<p) (upper : (n:ℚ)*chosen S xs<d)
    (lower : (d:ℚ)*v≤(n:ℚ)*chosen S xs*u) (test : enough n d (numerator xs) xs.prod u v=true) : False := by
  obtain h|h := of_decide_eq_true test
  · have first : (n:ℚ) ≤ (n:ℚ)*chosen S xs := le_mul_of_one_le_right (by positivity) (chosen_ge ..)
    exact (not_le_of_gt (first.trans_lt upper)) (by exact_mod_cast h)
  · have num := chosen_bound S xs pos
    have qpos : 0≤(xs.prod:ℚ) := by positivity
    have cross : (d:ℚ)*xs.prod*v ≤ (n:ℚ)*numerator xs*u := calc
      _ = (d:ℚ)*v*xs.prod := by ring
      _ ≤ (n:ℚ)*chosen S xs*u*xs.prod := mul_le_mul_of_nonneg_right lower qpos
      _ = ((n:ℚ)*u)*(chosen S xs*xs.prod) := by ring
      _ ≤ ((n:ℚ)*u)*(numerator xs:ℚ) := mul_le_mul_of_nonneg_left num (by positivity)
      _ = _ := by ring
    have nat : d*xs.prod*v≤n*numerator xs*u := by exact_mod_cast cross
    exact (not_lt_of_ge nat) h

theorem actual_shape {present a s S p} (r : Realizes present a s S) (hp : p∈S)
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

def runWindow (W u v : ℕ) (finish : Node→Bool) : List ℕ→Node→ℕ→ℕ→ℕ→ℕ→Bool
  | [],s,n,d,P,Q => enough n d P Q u v || finish (raised s W)
  | p::ps,s,n,d,P,Q => enough n d P Q u v ||
    (let f := P/(p+1); let g := Q/p
     runWindow W u v finish ps s n d f g &&
       (!(may_take s p && validShape s.parts p) || runWindow W u v finish ps (after s p) (n*(p+1)) (d*p) f g))

theorem window_run_sound {a W u v : ℕ} {finish : Node→Bool}
    (limit : W+1<2^128) (hend : ∀ s S,Realizes true a s S → finish s=true → False)
    (ps : List ℕ) (s : Node) (S : Finset ℕ) (r : Realizes true a s S)
    (sorted : ps.Pairwise (·<·)) (below : ∀p∈ps,p≤W) (positive : ∀p∈ps,0<p)
    (covered : ∀p∈S,p≤W → p∈ps) (n d : ℕ) (upper : (n:ℚ)*chosen S ps<d)
    (lower : (d:ℚ)*v≤(n:ℚ)*chosen S ps*u)
    (ok : runWindow W u v finish ps s n d (numerator ps) ps.prod=true) : False := by
  induction ps generalizing s S n d with
  | nil =>
    simp only [runWindow,Bool.or_eq_true] at ok
    rcases ok with cut|done
    · exact enough_sound positive upper lower cut
    · have far (p : ℕ) (hp : p∈S) : W+1≤p := by
        by_contra! h
        exact List.not_mem_nil (covered p hp (by omega))
      exact hend _ _ (raise_floor r far) done
  | cons p qs ih =>
    have pp := positive p List.mem_cons_self
    have chN : numerator (p::qs)/(p+1)=numerator qs := by
      change ((p+1)*numerator qs)/(p+1)=_
      exact Nat.mul_div_cancel_left _ (Nat.succ_pos _)
    have chD : (p::qs).prod/p=qs.prod := by
      rw [List.prod_cons,Nat.mul_div_cancel_left _ pp]
    simp only [runWindow,Bool.or_eq_true,Bool.and_eq_true,chN,chD] at ok
    rcases ok with cut|⟨no,more⟩
    · exact enough_sound positive upper lower cut
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp sorted
    have bd := fun q (hq : q∈qs) => below q (List.mem_cons_of_mem _ hq)
    have po := fun q (hq : q∈qs) => positive q (List.mem_cons_of_mem _ hq)
    by_cases mem : p∈S
    · have least (q : ℕ) (hq : q∈S) : p≤q := by
        by_cases short : q≤W
        · rcases List.mem_cons.mp (covered q hq short) with rfl|rest
          · rfl
          · exact (head q rest).le
        · have := below p List.mem_cons_self;omega
      have short : p+1<2^128 := (Nat.succ_le_succ (below p List.mem_cons_self)).trans_lt limit
      have allow := may_take_true r mem least short
      have fits := actual_shape r mem short
      rcases more with missing|yes
      · simp [allow,fits] at missing
      have covered' (q : ℕ) (hq : q∈S.erase p) (le : q≤W) : q∈qs :=
        (List.mem_cons.mp (covered q (mem_of_mem_erase hq) le)).resolve_left (mem_erase.mp hq).1
      have different : p∉qs := fun h => (lt_irrefl _) (head p h)
      have target := chosen_erase S p qs different
      have weight := aw_times pp
      simp only [chosen,if_pos mem] at upper lower
      have A : ((n*(p+1):ℕ):ℚ)*chosen (S.erase p) qs = (p:ℚ)*((n:ℚ)*(AW p*chosen S qs)) := by
        push_cast
        rw [target,←weight];ring
      have primePositive : 0<(p:ℚ) := by exact_mod_cast pp
      apply ih (after s p) (S.erase p) (after_realizes r mem least short) tail bd po covered' _ _ _ _ yes
      · rw [A];push_cast;simpa only [mul_comm] using mul_lt_mul_of_pos_left upper primePositive
      · rw [A];push_cast;nlinarith only [mul_le_mul_of_nonneg_left lower primePositive.le]
    · simp only [chosen,if_neg mem] at upper lower
      exact ih s S r tail bd po (fun q hq le => (List.mem_cons.mp (covered q hq le)).resolve_left
        (fun eq => mem (eq ▸ hq))) n d upper lower no

end OMA.FortySevenWindow

namespace OMA.FortySevenWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound SixtyOneWindow
def windowExponent (s : Node) (K : List ℕ) :=
  s.openPrimes.toFinset.card+(K.toFinset.filter (fun p => binaryRoot p=true)).card+s.parts.length

def tailNum (W k : ℕ) := (W+2)^k*(W+1)
def tailDen (W k : ℕ) := W^k*(W-3)

end OMA.FortySevenWindow

namespace OMA.FortySevenHint
open OMA.FortySevenWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound SixtyOneWindow

private theorem from_slots {side a s S} (r : Realizes side a s S)
    {slots : List ℕ} {p L H : ℕ} (hp : p∈S)
    (incl : used p ⊆ slots.toFinset) (nd : slots.Nodup) (pos : ∀ x∈slots, 0<x)
    (low : L≤p) (high : p≤H) (limit : H+1<2^128) :
    p∈Core243Event.candidates 128 s.parts.sum (L-1) H slots := by
  let choose := fun c => decide (c∈used p)
  have selected : (slots.filter choose).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (incl hc),hc⟩⟩
  have prodEq : (slots.filter choose).prod = ∏ c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := r.state.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans r.state.total.le
  apply Core243Event.candidate_of_form choose pos twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph r.state).2.2 p hp)

/- Every actual prime up to H belongs to K provided the eligible generated
successors of the old primes together with K up to H already belong to K.
The certificate may use any independently proved primality rejection. -/
private theorem flexible_complete {side a s S} (r : Realizes side a s S)
    (K : List ℕ) {L H : ℕ} (lower : ∀ p∈S,L≤p) (limit : H+1<2^128)
    (nd : (s.openPrimes++K).Nodup) (positive : ∀ p∈K,0<p)
    (closure : ∀ p∈Core243Event.candidates 128 s.parts.sum (L-1) H (s.openPrimes++K),
      p≤H → p∈S → p.Prime → p∉excluded side → p∈K) :
    ∀ p∈S,p≤H → p∈K := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp bound
    have inc : used p ⊆ (s.openPrimes++K).toFinset := by
      intro c hc
      obtain ⟨pc,c2,c3,dvd⟩ := used_iff.mp hc
      rcases mem_union.mp ((graph r.state).1 p hp c pc c2 c3 dvd) with old | future
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp old))
      · have pp := (r.state.future p hp).1
        have five := (r.state.future p hp).2
        have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have coprime : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pc).mpr c2.symm
        have grow := Nat.le_of_dvd (Nat.succ_pos p) (coprime.mul_dvd_of_dvd_of_dvd even dvd)
        have less : c<p := by omega
        exact List.mem_toFinset.mpr (List.mem_append_right _ (ih c less future (less.le.trans bound)))
    have pos (c : ℕ) (hc : c∈s.openPrimes++K) : 0<c := by
      rcases List.mem_append.mp hc with h|h
      · exact (r.state.old c (List.mem_toFinset.mpr h)).1.pos
      · exact positive c h
    exact closure p (from_slots r hp inc nd pos (lower p hp) bound limit)
      bound hp (r.state.future p hp).1 (fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp)

private def row (s : Node) (ps : List ℕ) (p w : ℕ) :=
  decide (1<w ∧ w<p ∧ w∣p) || ps.contains p || !validShape s.parts p ||
    (excluded true).contains p || excludesComposite p

def rows (s : Node) (ps : List ℕ) : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | p::xs,w::ws => row s ps p w && rows s ps xs ws

private theorem rows_sound {a s S p ps xs ws} (r : Realizes true a s S) (hp : p∈S)
    (shape : validShape s.parts p=true) (mem : p∈xs) (ok : rows s ps xs ws=true) : p∈ps := by
  have pp := (r.state.future p hp).1
  induction xs generalizing ws with
  | nil => simp at mem
  | cons q qs ih =>
    cases ws with
    | nil => simp [rows] at ok
    | cons w ws =>
      simp only [rows,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|next
      · have exc : p∉excluded true := fun h => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr h) hp
        have pr : excludesComposite p=false := Bool.eq_false_iff.mpr fun h => excludesComposite_sound h pp
        have nodiv : ¬(1<w ∧ w<p ∧ w∣p) := by
          rintro ⟨one,lt,dv⟩
          rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega
        simpa [row,shape,exc,nodiv,pr] using ok.1
      · exact ih next ok.2

private theorem catalogue_sound {a s S W ws} (r : Realizes true a s S) (K : List ℕ)
    (bound : ∀p∈S,floor s≤p) (lim : W+1<2^128) (nd : (s.openPrimes++K).Nodup)
    (pos : ∀p∈K,0<p) (hc : rows s K (Core243Event.fastCandidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)) ws=true) : ∀p∈S,p≤W → p∈K := by
  apply flexible_complete r K bound lim nd pos
  intro p mem le hp pr exc
  apply rows_sound r hp (actual_shape r hp (by omega)) _ hc
  simpa only [Core243Event.fastCandidates_eq] using mem

private theorem window_initial {a s S W} (r : Realizes true a s S) (ha : 262≤a)
    (K : List ℕ) (hw : 4≤W) (nd : K.Nodup) (below : ∀p∈K,p≤W)
    (complete : ∀p∈S,p≤W → p∈K) :
    let k := windowExponent s K
    (((2^s.twos:ℕ):ℚ)*chosen S K < ((2*s.denominator:ℕ):ℚ)) ∧
    (((2*s.denominator:ℕ):ℚ)*((tailDen W k*threshold:ℕ):ℚ) ≤
      ((2^s.twos:ℕ):ℚ)*chosen S K*((tailNum W k*(threshold+1):ℕ):ℚ)) := by
  let k := windowExponent s K
  let P := 2^s.twos
  let D := 2*s.denominator
  let H := tailNum W k
  let J := tailDen W k
  have castD : (D:ℚ)=2*(s.denominator:ℚ) := by simp [D]
  have equal : K.toFinset.filter (·∈S)=S.filter (fun p=>p≤W) := by
    ext p
    simp only [mem_filter,List.mem_toFinset]
    exact ⟨fun ⟨hk,hs⟩=>⟨hs,below p hk⟩,fun ⟨hs,bd⟩=>⟨complete p hs bd,hs⟩⟩
  have exactW : chosen S K=∏p∈S.filter (fun p=>p≤W),AW p := (chosen_eq S K nd).trans (by rw [equal])
  have near := window_budget r hw K.toFinset (fun p hp bd => List.mem_toFinset.mpr (complete p hp bd))
  have qw : 0<(W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have qw3 : 0<(W:ℚ)-3 := by
    have l : (3:ℚ)<W := by exact_mod_cast (by omega : 3<W)
    linarith
  have jd : 0<J := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.sub_pos_of_lt (by omega))
  have jp : 0<(J:ℚ) := by exact_mod_cast jd
  have ratio : (((W:ℚ)+2)/W)^k*(((W:ℚ)+1)/(W-3))=(H:ℚ)/(J:ℚ) := by
    dsimp only [H,J,tailNum,tailDen]
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega : 3≤W)]
    push_cast
    rw [div_pow]
    field_simp
  change _ ≤ _ * ((((W:ℚ)+2)/W)^k*(((W:ℚ)+1)/(W-3))) at near
  rw [ratio,←exactW] at near
  obtain ⟨wlo,whi⟩ := weight_bounds r ha
  rw [←castD] at wlo whi
  change (D:ℚ)*threshold/((threshold:ℚ)+1) ≤ (P:ℚ)*(∏p∈S,AW p) at wlo
  change (P:ℚ)*(∏p∈S,AW p)<D at whi
  have small : chosen S K≤∏p∈S,AW p := by
    rw [exactW]
    apply Finset.prod_le_prod_of_subset_of_one_le (filter_subset ..)
    · intro p hp;unfold AW;positivity
    · intro p hp off;unfold AW;exact le_add_of_nonneg_right (by positivity)
  change (P:ℚ)*chosen S K<D ∧ (D:ℚ)*((J*threshold:ℕ):ℚ) ≤ (P:ℚ)*chosen S K*((H*(threshold+1):ℕ):ℚ)
  refine ⟨(mul_le_mul_of_nonneg_left small (by positivity)).trans_lt whi,?_⟩
  have l : (D:ℚ)*threshold ≤ ((P:ℚ)*(chosen S K*((H:ℚ)/J)))*((threshold:ℚ)+1) :=
    (div_le_iff₀ (by positivity)).mp (wlo.trans (mul_le_mul_of_nonneg_left near (by positivity)))
  have last := mul_le_mul_of_nonneg_right l jp.le
  push_cast
  calc
    _ = (D:ℚ)*threshold*J := by ring
    _ ≤ _ := last
    _ = _ := by field_simp

def windowCore (s : Node) (W : ℕ) (K ws : List ℕ) (done : Node→Bool) :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·<·) ∧ ∀p∈K,p≤W) && rows s K (Core243Event.fastCandidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)) ws &&
  let k := windowExponent s K
  runWindow W (tailNum W k*(threshold+1)) (tailDen W k*threshold) done K s
    (2^s.twos) (2*s.denominator) (numerator K) K.prod

theorem windowCore_sound {a s S} (r : Realizes true a s S) (ha : 262≤a)
    (W : ℕ) (K ws : List ℕ) (done : Node→Bool) (closed : ∀u V,Realizes true a u V → done u=true → False)
    (h : windowCore s W K ws done=true) : False := by
  simp only [windowCore,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨win,hw,lim,nd,pos,ord,below⟩,ok⟩,yes⟩:=h
  have complete := catalogue_sound r K (window_data r ha win).1 lim nd pos ok
  have near := window_initial r ha K hw (ord.imp (fun h => ne_of_lt h)) below complete
  exact window_run_sound lim closed K s S r ord below pos complete _ _ near.1 near.2 yes

end OMA.FortySevenHint

namespace OMA.FortySevenCompact
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow FortySevenWindow

def same (s t : Node) : Bool :=
  s.denominator==t.denominator && s.first==t.first && s.twos==t.twos &&
  s.parts==t.parts && s.openPrimes==t.openPrimes

theorem same_sound {s t : Node} (h : same s t=true) : s=t := by
  cases s; cases t
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl



structure RawRow where
  width : ℕ
  parent : ℕ
  profile : ℕ
  slots : ℕ
  primes : ℕ
  children : ℕ
  deriving Inhabited

def decode (bits : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | fuel+1,x => if x=0 then [] else
      ((x &&& (2^bits-1))-1)::decode bits fuel (x >>> bits)

structure Book where
  size : ℕ
  initialFloor : ℕ
  widthPrime : ℕ
  widthChild : ℕ
  palette : ℕ → ℕ
  raw : ℕ → RawRow

def profile : ℕ → List ℕ
  | 1 => [1]
  | 2 => [1,1]
  | 3 => [1,1,1]
  | 4 => [3]
  | 5 => [3,1]
  | 6 => [2]
  | 7 => [2,1]
  | _ => []

def Book.state (b : Book) (i : ℕ) : Node :=
  let row := b.raw i
  let slots := (decode b.widthPrime 128 row.slots).map b.palette
  let parts := profile row.profile
  let den := 257*3^parts.sum*slots.prod
  let first := if row.parent=0 then b.initialFloor else (b.raw (row.parent-1)).width+1
  ⟨slots,parts,den,(2*den).log2,first⟩

def Book.next (b : Book) (i : ℕ) : List ℕ :=
  (decode b.widthChild b.size (b.raw i).children).filter (fun j => decide (i<j ∧ j<b.size))



def Covers (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ (i : ℕ), lo ≤ i → i < hi → f i = true

def interval (f : ℕ→Bool) (lo hi : ℕ) : Bool :=
  (List.range (hi-lo)).all fun d => f (lo+d)

theorem certify_interval {f : ℕ→Bool} {lo hi : ℕ} (h : interval f lo hi=true) :
    Covers f lo hi := by
  intro i low high
  have mem : i-lo ∈ List.range (hi-lo) := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp h (i-lo) mem
  have eq : lo + (i - lo) = i := by omega
  simpa only [eq] using ok

theorem join_intervals {f : ℕ→Bool} {lo mid hi : ℕ} (a : Covers f lo mid)
    (b : Covers f mid hi) : Covers f lo hi := by
  intro i low high
  by_cases lt : i < mid
  · exact a i low lt
  · exact b i (Nat.le_of_not_gt lt) high



theorem compare_rows (s : Node) (ps xs ws : List ℕ) :
    FortySevenHint.rows s ps xs ws = FortySevenCatalog.rows s ps xs ws := by
  induction xs generalizing ws with
  | nil => rfl
  | cons p xs ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      change ((decide (1<w ∧ w<p ∧ w∣p) || ps.contains p || !validShape s.parts p ||
        (excluded true).contains p || excludesComposite p) && FortySevenHint.rows s ps xs ws) =
        ((ps.contains p || !validShape s.parts p || (excluded true).contains p ||
        decide (1<w ∧ w<p ∧ w∣p) || excludesComposite p) && FortySevenCatalog.rows s ps xs ws)
      rw [ih]
      cases (decide (1<w ∧ w<p ∧ w∣p)) <;> cases ps.contains p <;>
        cases validShape s.parts p <;> cases (excluded true).contains p <;> rfl


end OMA.FortySevenCompact

/- Certified single traversal of an arithmetic catalog. An auxiliary small wheel
discharges common composites before a table lookup. Each proposed divisor is
logically checked once, by the proof that the supplied function divides its input. -/
namespace OMA.FortySevenSinglePass
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow FortySevenWindow FortySevenCompact

def wheel (p : ℕ) : ℕ := Nat.gcd p 100280245065

def rows (divisor : ℕ → ℕ) (s : Node) (ps : List ℕ) : List ℕ → Bool
  | [] => true
  | p::xs =>
    (decide (1<wheel p ∧ wheel p<p) || ps.contains p || !validShape s.parts p ||
     (excluded true).contains p || decide (1<divisor p ∧ divisor p<p) || excludesComposite p) &&
      rows divisor s ps xs

theorem rows_witness {divisor : ℕ → ℕ} (dvd : ∀p,divisor p∣p)
    (s : Node) (ps xs : List ℕ) (ok : rows divisor s ps xs = true) :
    ∃ ws, FortySevenHint.rows s ps xs ws = true := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons p xs ih =>
    simp only [rows,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨ws,rest⟩ := ih ok.2
    have good (w : ℕ) (h : (((((1<w ∧ w<p ∧ w∣p) ∨ ps.contains p=true) ∨
        (!validShape s.parts p)=true) ∨ (excluded true).contains p=true) ∨ excludesComposite p=true)) :
        FortySevenHint.rows s ps (p::xs) (w::ws)=true := by
      change (_ && FortySevenHint.rows s ps xs ws)=true
      rw [rest,Bool.and_true]
      change ((((decide (1<w ∧ w<p ∧ w∣p) || ps.contains p) || !validShape s.parts p) ||
        (excluded true).contains p) || excludesComposite p)=true
      simpa only [Bool.or_eq_true,decide_eq_true_eq] using h
    rcases ok.1 with ((((h|h)|h)|h)|h)|h
    · exact ⟨wheel p::ws,good _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨h.1,h.2,Nat.gcd_dvd_left _ _⟩))))⟩
    · exact ⟨1::ws,good _ (Or.inl (Or.inl (Or.inl (Or.inr h))))⟩
    · exact ⟨1::ws,good _ (Or.inl (Or.inl (Or.inr h)))⟩
    · exact ⟨1::ws,good _ (Or.inl (Or.inr h))⟩
    · exact ⟨divisor p::ws,good _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨h.1,h.2,dvd p⟩))))⟩
    · exact ⟨1::ws,good _ (Or.inr h)⟩

namespace FasterRows

def twoRows (H : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, z => if z ≤ H then f (z-1) && twoRows H f k (2*z) else true

theorem twoRows_sound {H k z x : ℕ} {f : ℕ → Bool} (ok : twoRows H f k z = true)
    (mem : x ∈ Core243Event.doubles H k z) : f (x-1) = true := by
  induction k generalizing z with
  | zero => simp [Core243Event.doubles] at mem
  | succ k ih =>
    by_cases hz : z ≤ H
    · simp only [twoRows, if_pos hz, Bool.and_eq_true] at ok
      simp only [Core243Event.doubles, if_pos hz, List.mem_cons] at mem
      rcases mem with rfl | later
      · exact ok.1
      · exact ih ok.2 later
    · simp [Core243Event.doubles,hz] at mem

def band (H L fuel : ℕ) (f : ℕ → Bool) (z : ℕ) : Bool :=
  if z=0 then true else
    let k := if z ≤ L then (L/z).log2+1 else 0
    if fuel ≤ k then true else twoRows H f (fuel-k) (z <<< k)

theorem band_sound {H L fuel z x : ℕ} {f : ℕ → Bool} (ok : band H L fuel f z = true)
    (mem : x ∈ Core243Event.windowDoubles H L fuel z) : f (x-1) = true := by
  by_cases empty : z = 0
  · simp [Core243Event.windowDoubles,empty] at mem
  let k := if z ≤ L then (L/z).log2+1 else 0
  unfold band at ok
  rw [if_neg empty] at ok
  change (if fuel ≤ k then true else twoRows H f (fuel-k) (z <<< k)) = true at ok
  unfold Core243Event.windowDoubles at mem
  rw [if_neg empty] at mem
  change x ∈ (if fuel ≤ k then [] else Core243Event.doubles H (fuel-k) (z <<< k)) at mem
  by_cases tooFar : fuel ≤ k
  · simp [tooFar] at mem
  · rw [if_neg tooFar] at ok mem
    exact twoRows_sound ok mem

def threeRows (H L fuel : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, z => band H L fuel f z
  | k+1, z => band H L fuel f z && threeRows H L fuel f k (3*z)

theorem threeRows_select {H L fuel b j z : ℕ} {f : ℕ → Bool}
    (ok : threeRows H L fuel f b z = true) (hj : j ≤ b) :
    band H L fuel f (3^j*z) = true := by
  induction b generalizing j z with
  | zero =>
    have h : j = 0 := by omega
    simpa [h,threeRows] using ok
  | succ b ih =>
    simp only [threeRows,Bool.and_eq_true] at ok
    cases j with
    | zero => simpa using ok.1
    | succ j =>
      have next := ih (j:=j) (z:=3*z) ok.2 (by omega)
      simpa [pow_succ,Nat.mul_assoc] using next

def productRows (H : ℕ) (f : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], a => f a
  | c::cs, a => productRows H f cs a &&
      (if 0<c ∧ a*c≤H then productRows H f cs (a*c) else true)

theorem product_sublist {H d : ℕ} {slots : List ℕ} (mem : d ∈ Core243Event.products H slots) :
    ∃ qs : List ℕ, qs.Sublist slots ∧ qs.prod=d := by
  induction slots generalizing d with
  | nil =>
    by_cases one : 1 ≤ H
    · have eq : d=1 := by simpa [Core243Event.products,one] using mem
      exact ⟨[], .slnil, by simp [eq]⟩
    · simp [Core243Event.products,one] at mem
  | cons c cs ih =>
    rw [Core243Event.products] at mem
    rcases List.mem_append.mp mem with old | grown
    · obtain ⟨qs,sub,p⟩ := ih old
      exact ⟨qs, sub.cons c, p⟩
    · rcases List.mem_map.mp (List.mem_filter.mp grown).1 with ⟨q,hq,rfl⟩
      obtain ⟨qs,sub,p⟩ := ih hq
      exact ⟨c::qs, sub.cons_cons c, by simp [p]⟩

theorem productRows_sublist {H a : ℕ} {f : ℕ → Bool} {cs qs : List ℕ}
    (ok : productRows H f cs a = true) (sub : qs.Sublist cs)
    (positive : 0 < qs.prod) (fit : a*qs.prod ≤ H) : f (a*qs.prod) = true := by
  induction sub generalizing a with
  | slnil => simpa [productRows] using ok
  | cons c sub ih =>
    simp only [productRows,Bool.and_eq_true] at ok
    exact ih ok.1 positive fit
  | @cons_cons qs cs c sub ih =>
    simp only [productRows,Bool.and_eq_true] at ok
    simp only [List.prod_cons] at positive fit ⊢
    have cp : 0 < c := by
      by_contra h
      have eq : c=0 := by omega
      simp [eq] at positive
    have qp : 0 < qs.prod := by
      by_contra h
      have eq : qs.prod=0 := by omega
      simp [eq] at positive
    have below : a*c ≤ H := (Nat.le_mul_of_pos_right _ qp).trans (by simpa [Nat.mul_assoc] using fit)
    have allowed : 0<c ∧ a*c≤H := ⟨cp,below⟩
    have next : productRows H f cs (a*c) = true := by simpa only [if_pos allowed] using ok.2
    simpa [Nat.mul_assoc] using ih next qp (by simpa [Nat.mul_assoc] using fit)

theorem double_range {H fuel a y : ℕ} (h : y ∈ Core243Event.doubles H fuel a) : a≤y ∧ y≤H := by
  induction fuel generalizing a with
  | zero => simp [Core243Event.doubles] at h
  | succ k ih =>
    by_cases small : a ≤ H
    · simp only [Core243Event.doubles,if_pos small,List.mem_cons] at h
      rcases h with rfl | more
      · exact ⟨le_rfl,small⟩
      · obtain ⟨left,right⟩ := ih more
        exact ⟨by omega,right⟩
    · simp [Core243Event.doubles,small] at h

def accepts (divisor : ℕ → ℕ) (s : Node) (ps : List ℕ) (p : ℕ) : Bool :=
  decide (1<wheel p ∧ wheel p<p) || ps.contains p || !validShape s.parts p ||
    (excluded true).contains p || decide (1<divisor p ∧ divisor p<p) || excludesComposite p

def checked (divisor : ℕ → ℕ) (s : Node) (ps : List ℕ) (fuel b lo hi : ℕ) (slots : List ℕ) : Bool :=
  productRows ((hi+1)/2) (fun d => threeRows (hi+1) (lo+1) fuel (accepts divisor s ps) b (2*d)) slots.reverse 1

theorem rows_of_mem {divisor : ℕ → ℕ} {s : Node} {ps xs : List ℕ}
    (ok : ∀p∈xs, accepts divisor s ps p = true) : rows divisor s ps xs = true := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change (accepts divisor s ps p && rows divisor s ps xs) = true
    simp only [Bool.and_eq_true]
    exact ⟨ok p (by simp), ih (fun q hq => ok q (by simp [hq]))⟩

theorem checked_sound {divisor : ℕ → ℕ} {s : Node} {ps slots : List ℕ} {fuel b lo hi : ℕ}
    (ok : checked divisor s ps fuel b lo hi slots = true) :
    rows divisor s ps (Core243Event.fastCandidates fuel b lo hi slots) = true := by
  apply rows_of_mem
  intro p mem
  rcases List.mem_flatMap.mp mem with ⟨d, hd, later⟩
  rcases List.mem_flatMap.mp later with ⟨j, hj, later⟩
  rcases List.mem_map.mp later with ⟨z, hz, rfl⟩
  have positive : 0 < d := by
    by_contra h
    have eq : d=0 := by omega
    simp [eq,Core243Event.windowDoubles] at hz
  have inRange := hz
  rw [Core243Event.windowDoubles_eq] at inRange
  obtain ⟨startLimit, lastLimit⟩ := double_range (List.mem_filter.mp inRange).1
  have scaled : d≤3^j*d := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  have bound : d≤(hi+1)/2 := by omega
  obtain ⟨qs,sub,eq⟩ := product_sublist hd
  have pos : 0<qs.reverse.prod := by simpa [List.prod_reverse,eq] using positive
  have fits : 1*qs.reverse.prod≤(hi+1)/2 := by simpa [List.prod_reverse,eq] using bound
  have bandAt : threeRows (hi+1) (lo+1) fuel (accepts divisor s ps) b (2*d) = true := by
    simpa [List.prod_reverse,eq] using productRows_sublist (a:=1) ok sub.reverse pos fits
  apply band_sound (H:=hi+1) (L:=lo+1) (fuel:=fuel) (z:=2*(3^j*d)) _ hz
  simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
    threeRows_select (j:=j) bandAt (by have := List.mem_range.mp hj; omega)

end FasterRows


def longBound (divisor : ℕ → ℕ) (info : Node → ℕ × List ℕ) (s : Node) : Bool :=
  let aux := info s
  let H := ceiling s * (4^aux.1)
  hasWindow s && decide (ceiling s≤H ∧ H+1<2^128) &&
    FasterRows.checked divisor s aux.2 128 s.parts.sum (floor s-1) H s.openPrimes && match aux.2 with
    | [] => decide (H=ceiling s)
    | q::qs => decide ((q::qs).Pairwise (·≤·) ∧ ∀p∈q::qs,2≤p ∧ p≤H) &&
      FortySevenCatalog.capCut s H q qs

theorem longBound_sound {divisor : ℕ → ℕ} (dvd : ∀p,divisor p∣p) {info : Node → ℕ × List ℕ}
    {a s V} (ha : 262≤a) (r : Realizes true a s V) (done : longBound divisor info s=true) : False := by
  let H := ceiling s * (4^(info s).1)
  simp only [longBound,Bool.and_eq_true] at done
  obtain ⟨⟨hw,rr⟩,cap⟩ := done
  obtain ⟨ws,hws⟩ := rows_witness dvd _ _ _ (FasterRows.checked_sound rr)
  rw [compare_rows] at hws
  apply FortySevenCatalog.validate_sound ha [] (fun _ h => (List.not_mem_nil h).elim) 1 (t:=.bound H (info s).2 ws) _ r
  simp only [FortySevenCatalog.validate,Bool.and_eq_true]
  exact ⟨⟨hw,hws⟩,cap⟩

def bound (divisor : ℕ→ℕ) (hint : Node→ℕ×List ℕ) (s : Node) : Bool :=
  if ceiling s < s.first then hasWindow s else longBound divisor hint s

theorem bound_sound {divisor : ℕ→ℕ} (dvd : ∀p,divisor p∣p) {hint : Node→ℕ×List ℕ}
    {a s R} (ha : 262≤a) (r : Realizes true a s R)
    (ok : bound divisor hint s=true) : False := by
  unfold bound at ok
  split at ok
  · rename_i gap
    obtain ⟨_,p,hp,near⟩ := window_data r ha ok
    exact (not_lt_of_ge (r.lower p hp)) (near.trans_lt gap)
  · exact longBound_sound dvd ha r ok


def cell (divisor : ℕ → ℕ) (info : Node → ℕ × List ℕ) (s : Node) (W : ℕ)
    (K : List ℕ) (next : List Node) : Bool :=
  let done := fun t => next.any (same t) || bound divisor info t
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀p∈K,0<p) ∧ K.Pairwise (·<·) ∧ ∀p∈K,p≤W) &&
    FasterRows.checked divisor s K 128 s.parts.sum (floor s-1) W (s.openPrimes++K) &&
  let k := windowExponent s K
  runWindow W (tailNum W k*(threshold+1)) (tailDen W k*threshold) done K s
    (2^s.twos) (2*s.denominator) (numerator K) K.prod

theorem cell_sound {divisor : ℕ → ℕ} (dvd : ∀p,divisor p∣p) {info : Node → ℕ × List ℕ}
    {s W K next} (ok : cell divisor info s W K next=true) {a : ℕ} (ha : 262≤a)
    (prior : ∀t∈next,∀V,¬Realizes true a t V) (V : Finset ℕ) (r : Realizes true a s V) : False := by
  simp only [cell,Bool.and_eq_true] at ok
  obtain ⟨⟨hw,rr⟩,ran⟩ := ok
  obtain ⟨ws,hws⟩ := rows_witness dvd _ _ _ (FasterRows.checked_sound rr)
  apply FortySevenHint.windowCore_sound r ha W K ws
    (fun t => next.any (same t) || bound divisor info t) ?_ ?_
  · intro t U live checked
    rcases Bool.or_eq_true_iff.mp checked with nextCase|done
    · obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp nextCase
      exact prior j hj U (same_sound eq ▸ live)
    · exact bound_sound dvd ha live done
  · simp only [FortySevenHint.windowCore,Bool.and_eq_true]
    exact ⟨⟨hw,hws⟩,ran⟩

end OMA.FortySevenSinglePass

/- Induction on the ordered states of a finite q=47 cohort. -/
namespace OMA.FortySevenSinglePass
open ElevenCensusReplay ElevenReplaySound FortySevenCompact

def test (b : Book) (divisor : ℕ→ℕ) (hint : Node→ℕ×List ℕ) (i : ℕ) : Bool :=
  let row := b.raw i
  let primes := (decode b.widthPrime 128 row.primes).map b.palette
  cell divisor hint (b.state i) row.width primes ((b.next i).map b.state)

theorem closed (b : Book) {divisor : ℕ→ℕ} (dvd : ∀p,divisor p∣p)
    {hint : Node→ℕ×List ℕ} (checked : Covers (test b divisor hint) 0 b.size)
    {a : ℕ} (ha : 262≤a) {i : ℕ} (inside : i<b.size) (V : Finset ℕ)
    (r : Realizes true a (b.state i) V) : False := by
  have descend (k : ℕ) : ∀j<b.size, b.size-j≤k → ∀U,¬Realizes true a (b.state j) U := by
    induction k with
    | zero => intro j lo hi; omega
    | succ k ih =>
      intro j insideJ rem V current
      apply cell_sound dvd (checked j (Nat.zero_le _) insideJ) ha _ V current
      intro s member U live
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp member
      have ord : j<z ∧ z<b.size := of_decide_eq_true (List.mem_filter.mp hz).2
      exact ih z ord.2 (by omega) U live
  exact descend (b.size-i) i inside le_rfl V r

theorem point {f : ℕ → Bool} {i : ℕ} (h : f i = true) : Covers f i (i+1) := by
  intro j lower upper
  have same : j = i := by omega
  simpa only [same] using h

end OMA.FortySevenSinglePass

/- Split a charged q=47 window along a prescribed prefix of membership decisions.
The two pieces reconstitute precisely the original Boolean scan, including early
weight cuts and the ternary eligibility of each selected prime. -/
namespace OMA.FortySevenSinglePass
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow FortySevenWindow FortySevenCompact

def trace (W u v : ℕ) (finish : Node→Bool) :
    List Bool → List ℕ → Node → ℕ → ℕ → ℕ → ℕ → Bool
  | [],ps,s,n,d,P,Q => runWindow W u v finish ps s n d P Q
  | _::_,[],s,n,d,P,Q => runWindow W u v finish [] s n d P Q
  | pick::bits,p::ps,s,n,d,P,Q => enough n d P Q u v ||
      (let f := P/(p+1); let g := Q/p
       if pick then !(may_take s p && validShape s.parts p) ||
         trace W u v finish bits ps (after s p) (n*(p+1)) (d*p) f g
       else trace W u v finish bits ps s n d f g)

theorem trace_split (W u v : ℕ) (finish : Node→Bool) (bits : List Bool)
    (ps : List ℕ) (s : Node) (n d P Q : ℕ) :
    trace W u v finish bits ps s n d P Q =
      (trace W u v finish (bits++[false]) ps s n d P Q &&
       trace W u v finish (bits++[true]) ps s n d P Q) := by
  induction bits generalizing ps s n d P Q with
  | nil =>
    cases ps with
    | nil => simp [trace]
    | cons p ps =>
      cases h : enough n d P Q u v <;> simp [trace,runWindow,h]
  | cons pick bits ih =>
    cases ps with
    | nil => simp [trace]
    | cons p ps =>
      cases pick <;> cases h : enough n d P Q u v <;>
        cases shape : may_take s p && validShape s.parts p <;>
        simp only [List.cons_append,trace,h,shape,Bool.false_or,Bool.true_or,Bool.not_true,
          Bool.not_false,Bool.and_self,Bool.false_eq_true,if_false,if_true] <;>
        apply ih

def windowPrimes (b : Book) (i : ℕ) :=
  (decode b.widthPrime 128 (b.raw i).primes).map b.palette

def header (b : Book) (divisor : ℕ→ℕ) (i : ℕ) : Bool :=
  let s := b.state i
  let W := (b.raw i).width
  let K := windowPrimes b i
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀p∈K,0<p) ∧ K.Pairwise (·<·) ∧ ∀p∈K,p≤W) &&
    FasterRows.checked divisor s K 128 s.parts.sum (floor s-1) W (s.openPrimes++K)

def piece (b : Book) (divisor : ℕ→ℕ) (info : Node→ℕ×List ℕ) (i : ℕ) (bits : List Bool) : Bool :=
  let s := b.state i
  let W := (b.raw i).width
  let K := windowPrimes b i
  let next := (b.next i).map b.state
  let done := fun t => next.any (same t) || bound divisor info t
  let k := windowExponent s K
  trace W (tailNum W k*(threshold+1)) (tailDen W k*threshold) done bits K s
    (2^s.twos) (2*s.denominator) (numerator K) K.prod

theorem join_piece {b : Book} {divisor : ℕ→ℕ} {info : Node→ℕ×List ℕ} {i : ℕ} {path : List Bool}
    (left : piece b divisor info i (path++[false])=true)
    (right : piece b divisor info i (path++[true])=true) :
    piece b divisor info i path=true := by
  unfold piece at left right ⊢
  rw [trace_split]
  exact Bool.and_eq_true_iff.mpr ⟨left,right⟩

theorem window_checked {b : Book} {divisor : ℕ→ℕ} {info : Node→ℕ×List ℕ} {i : ℕ}
    (start : header b divisor i=true) (scan : piece b divisor info i []=true) :
    test b divisor info i=true := Bool.and_eq_true_iff.mpr ⟨start,scan⟩

inductive SplitTree where
  | leaf
  | fork (skip take : SplitTree)

def SplitTree.Evidence (go : List Bool → Bool) (path : List Bool) : SplitTree → Prop
  | .leaf => go path=true
  | .fork left right => left.Evidence go (path++[false]) ∧ right.Evidence go (path++[true])

theorem at_leaf {go : List Bool → Bool} {path : List Bool} (h : go path=true) :
    SplitTree.leaf.Evidence go path := h

theorem SplitTree.proven {b : Book} {divisor : ℕ→ℕ} {info : Node→ℕ×List ℕ} {i : ℕ}
    (tree : SplitTree) (path : List Bool) (w : tree.Evidence (piece b divisor info i) path) :
    piece b divisor info i path=true := by
  induction tree generalizing path with
  | leaf => exact w
  | fork left right ihl ihr =>
    exact join_piece (ihl _ w.1) (ihr _ w.2)

end OMA.FortySevenSinglePass

/- Proper-divisor lookup for the archived candidate windows. -/
namespace OMA.FortySevenH3Wheels
def wheel0 : Array ℕ := #[0x27fff2a4ea836ccdb73833b3d4e507,0x59c310b222e3336e54ccc1c169720b1230f26b858056e041f65c9d7ac3a2aa06388fe1aff1,0x57b5a9940d20e9817a84adc06b7b9fc3f430aa89134a228b,0x1597f82cb2d4ff2e6b24897ddfa4a9a3e4c77e2a1a3115169b11e2001be2301c195bc118ead83567bb,0x367df18fe95288726e8789c83197ef1c6c5885c1cf9220352b6f8cddad,0x18cc7113805c0b805d6bd629d2a3da4616b92e58680b2f3d064166fbb439,0xedbf33dc9347a1459eadd28f2866837a43335a778647141817229e23d485366216b4543c4d5b9c214a3e8a6ee176295,0x5345886efc880e90428766b69d424c793d00b7fbbca47d2cd247e48afa1fc03ac1cbec77cd36c2265ee7,0x34c8765b2ca517fe39fffd4cec7f88acc3d4800da01052f00668aa26602408a2a649604b,0x52dc62f6ff0a873ca3d15b3a3b5bf82846bfe3dfaea499dacb339e46030fb480b2a2d892eaf9ed67e747,0x94d30b1f07990a2f5abd76210d3c8902eee6a803d6872d9f5a70ef0a19208fd95b9f,0x2ad09353c69ed2a659390d3774d7f5527a8772bfac346655cd92d0c6c671,0x1c6cd43f67c358048e3d58ec22bed1e70f6f3d614e412a62ffc8b2ceb7092886c8cb9f09,0x504bf1af15c15441d5cf7da5ab162c5b87ce317c443dbbaf3a79785ecf797736945560006b6a21bdc21,0x2fa65de94148c3ff9acb75fa4277afc9dd7f2a6dc122ab3cb09260cd5811cf36bd4a024203b0800e0b5,0x1cd1aab5cabc245089ed4421a4abd82d31578d9c0eae1d81584dc707,0x2a82b7bed1cbc74bd19500815bc758607a2fa2f2598111f9b1f44e8511031d6b7a69f925efc77,0x45a711d7f7707eee731ae8331818c79c7dafa3409fcb7f78f2bbd5224e5f48a4e5bd67f3b8177c8bcc05b7,0x8d120bdd762a31709d4c2e77084f104967820eb73b5146699ab1637b6d7,0x403f7ac159440b545de50e3364566b5078751459dc93193982332555cfa32beb235,0x22a7ea30ffd4c5c8fa34029b189c201ad209fa186f6c17cbbc8e4da440d,0x1b0dae0c43ffe141a997387fbfc5ec2fb5a788ef5576a7f06e330e145745607fbf83553ed234be8e1d2e4f56f0a99c6564cc3,0x12469e38760b19100010eec10a2b90cc11a1a320cb0dd6d1ea1b7214100908333d4b6fee52c12b38234adcec71e15722636ec5,0x3ad16f1bc7006f39ebf27735991f8642799559927c5626810aec03dee7ca8b7deab86c73b86e37,0x84cd423888b21478c4bb65a7a875c603a3ec1dc3b989e5c5206f2b463ff7b7a28b7205,0x16e4e4f8ad3ff8426266570e750c8b7356e1495e2f560e54e639cd3ae6807804b810701fb5c4a9,0xe332e5798922ea61c130c9520d98722c87a2a24aa73c7579ee1e468b041706d756517a89926fd,0x26bd658d574574f3d83f649f36458201b352957a2da456ea37f9f6d5fdb6615d840d7960ddc48852ccf5e922ce9c588dac98a3379c41a6fb2b4455,0x6214aea0f1dc0b65d7bfe002812f51583b124789311ca1ce875f3debe924e7cc7cda2ff,0x89b2bbbc07133ef2d14b027b3fdcb9858523392c05ecebdacde26d727d90c5218943f,0x763528fdb4b3294a1df110a873118b3c8bf36439b7af38bce50d5ac3b06d2a35ad05f1b7baba9c936ec5,0x24a784733066504997be3afceadabcaa39f0aa009c7ab1b84d24a0ab3d,0x68a934bf2804c35a714da6a5229a88d8cd3d2f11c0523feb4fd092d5ea6ac40b63b2d90f5,0x299c80f9d79a454085abe21c5da88454e3b5b8d6701bfcf7647cafaa39940d9c14afe616954d19eeb,0x781f46dcc5ddbf5db293407079e3ed5fb8726a54470abfe49dfb13ab4ffa438399,0x7b5f3de4f652071c3d80536bda427b71592d9bfcfac484473e6e5a954265d4466b9ff170ad27535b15,0x73d80527182cf40050e0ea948c94fa34de7327cd799ec3cabaaa565fd1f1984e99,0x105ad26982610d555e336f97fdce956c41929df7258c11dc9ede107b035557df702f3a3,0xd7bbc9a119fc58763bc63a85701b923655566395d80eed30572842f56bf920b5b22a1c7,0x91c865cd65d94a9909ab671a4399f51835340c583e81336faab047547eda175723f51a6b26c9b,0xa2eda36bf432e8337f8e42e771ebd049389a2e7ac882f67aed336c44326dd7db79663,0x25bb794f2e5f4eb79643c92f611917d0f6a8b035125c98673bcfb2406f2a2cd5,0xa0a12274cb4f4b207ac17101e32e15aaf56cb28a141244f8c0b76dbfaac7da05c602ad8764a1d00cf7076c55d2b,0x67e3ecbaccdc2adbd32870b1444e886874230b17ddf27371ee78a6c5eef71919609f5383c70256c9e4723e09,0x44c5a113760cdc57e0186514a888194f6800b5a0288e45c1af0fde14bd35035b55d6db15e75de9269ce7c6d1741f26cde7,0x9333f2ac652281ba1615e60776b3be6dfc0b5b79bd85456c012587a0291d,0x5ea38079dd4bfae0aab7696efaa0f3f2742c0061e18ae9a2a2574dce04fada38dc51f,0x5297245d0d55b25816408ce9c2e054782afe8794a8772547c14f9a75bb6ccb03,0x4b038a360178745c314aa356d8f6e33d2bbb11ab7f7ac7eef9ceca2f213cca750cd04854c51b1239fff57f7,0x262a8f7c5f4128e39ed633ee98baefceb1d7ed3eadb7a379cfeadff8e59aefe3a48c6fb1d2bdd97,0x118ffa03c01f06c41eaa15f4f27e5d152f4766ac1e38aaa3eaa145,0x102ffb191214aa5caf3c6c09f1a630966067590cff99ffb6485d19a027d022c9b28a4319666a672b,0x35826708b359596b936be5ddf8bc5dbe8acc4ba9cdf2c3f896a66e96b5b,0x18ff5887546d78860c5969417902d21ab6942741af39516f4a5165d47c48edc65f66579997d3,0x3810123456dffa8889af5a0ccb5a68a857e3c36a7330064821343,0x939591b0920f28bacd6c0018e74aac6ee38d97620c2db02a1f5c1520618bb5679b5dc665b5fd319b9,0xf71304c6bffa96ca52738db099d752bb6be7f2db2b73434ddf5105cf8792cf9b9abdaec4f,0x170f88627e3f06a59696bf7d682cf550444b507327c21baa2cc40136a55d1de2842a63,0x18020129aff1db8e1e8193da01e1ce57646d8e1089103619bdab57f7786abbbf0d6c6ca55536f9421a0238453b,0x169446db5a421aa1bc936d7c0a25846255f62398da5394931a9b7b2727f15f0e4d,0x24f2b729207824418770d3244e191d44a079257cec7ecb504d1c4f27b54f76ec4d04385ee179b2cf,0x15d26d11b05df8971c5870675b71ed049a1d4b4fcbeab8aeeae9458d8e2adff9d788d3d516a3513,0x53a0f2acbfc87884fcf5ccdd30f54ae64ea5300969aa37f2ad458f20ff7a26cc271874d2e7977,0xd2dcd447ae1885866537e24b4c1fb6feef96deb2e2e0e515a8c9edf419e27d980d513e9307,0x5a55047346b5af2e9f045e53031b4e670408d04770dfc509cd1516876bd0a3a9b7d,0xb6b8ca1ab319ef735781e7c134c2742ab42b66b3b45cb681e95ab044b447d3e62691ef052703977f1e7ed4d,0x66e9fd75dcbfb969a893ed33388f65e2fabd81bb7ad24883,0x28b41d9975ed152de9ae0537e900296e5d6caa8601c0daecc8e8e95,0x1b34ecf864e0cc57971ef0bfe58368d0aeba7e13f4583cb52bbbf73796dc672c97517cf62efad7cf1863b6565aa05,0x406ab95b346363f77a3ad7f9cffa5a93490c08296b5016b120206a2095f9ce6659e494e880e3083676f5d8d,0x278298c4e790863a08c3ba6145c20aa666b5ef2c3c3cf75e0e19f,0x164fa17e3308ced68414d1de420f984dbbe7cac4c7855be2683475aa25448a3a6f,0x1a6f4e1125c7eb0c1326bc124f5e0f0fc82943b6c2e6ed8689aa824f7cb61b,0x21b85173d5e6700cfc440da52793e1d14e2cdeea791fd224f1,0x1acb5f3e773f64de020ebc71ad15bb9387bf3552ae3f5abbb05f8356a38564d157341a9ad0cf35,0xaaacb803b64d9ec38c89a99d64bfffb661bc4e153dec2a5e75f5421d4788f65de73c0452b,0x33ffa5552386e55e1fb131d5a7f1b1e27de5024e068e9b829878a9e8abdf6e19515300f503f23,0x2418b5e9f01b04a3f460b0d4e8dc25b5ca796bc1569ee0d7be89957b15e1dc42fd51f9301cb8dd7dfbcdd63cbd9889,0x30f3880c16553c98a2f94f17bd97320df91f9ce9882703ef1443558a865f9cc2e00ca9d7852fe58e721e11cab47648b0a6915,0x50ebe759a6b01b05a1fa77a21435d2665c5f0728fb526dbf01ce54575b6ced4c7ddf9,0x45eca101fe7f48757e30b07c9c2f1ddd4bb1117612e4a89863d8499ae41c9222522443,0x5b0f2d2e04924a0ad3002666e8180fa1c3c7d146abd7f61d647a626339efeb2c1bdaf25210d,0x69a96f7c9e4a2f4691c0371e781c695f1dd4314c0778776fdeedaaf857,0x491a57c59c0f4bb86b63f1744e4fea531ce2a8cb1bc1182941721e66104b32184e01,0x159f37fa114e2e8fbe4d55d4cb2b8bb6a82355c4cd7ee169a534b52c3a23a0105469ed42ae676ee1d2e140fb,0x2d9e13f032676143c5c7f866ad1ba4444eacf8f5abdb5efc292468f002bea0ad841eb5087,0x962b9ab7fbcc140514c409a7332eb2a85f2176dcc9008123e6ee1a95dc44bc522f867ea3f667af16b408829,0x1f5b367a465a4519c819763074eaf74126f96fc96cffabfe7028577bed2235997cf9318cf40e79a8cfc7d533,0x2aaa879a6aa86be41e1b7c20b513fa3c55b763b74a73bd0ae39e496df077e78c5c32e00c4a8b65897b5,0x52240c8f44338e982da9212ee47d6603ac283c51e0e3c06fa5702d487e1ad39b6dcfefffe37c5f886c0e051fcd9,0x1aa134962ad5bf11528700914e917221d830e1a85b9477d22410b4a4faaf2444d854c3905935a73aca08892751c86d3a9458766e61f,0x2e6bb8a6069792385c43a1002aa3431de8bdbb4487da93a0934f05d945ba9182853c608e4d275ca9f,0x6318a3a18234fa5ab143bf3468f8765ad578f651830738dfe4ecb47e1044b5dd981cc30871,0x6f92b41fbb3e5119d5023016d672e680a90d3ad30354270bd61cec1ea150548f478d,0x40ec82541b17d25a0ff1379f4337cd476c75fd83427e28efcc07ac0c1c7e646299c1af,0xc38e04744e5b75723241c42f2091785ca69f5011199b17c776c497b638bf0322e2df0a894b70b5a2b9c5fca392f2e9d9,0xa251caa4dc26304d6a6106db10b1c43b1b610c375d28b5493d5c1e5a45365926db17046de5d946f,0x1992965d56d5d09bf7cebd8105a2151be5a1b17b189983e2db26531f3169f0af31b8a8b79df40f12b40c5da0b,0x87182bdd1f0dafa6510b56a1b8f8457a9410995d7283afc2c874d03c183a779edd8cc429,0xdfcc4baef2c87230f21237532878c19ada67dbbb61f0689bfb6cc2cf0097f37e012b85b6d,0x752c48b7565883003391edc24e87fb7b009328ea79b246ff0549dc820b2f582915961c438c9f990f769,0x9bf1e916fb1a1a047841c4e80e0d1513ad78670258a3ab15c980f3d8db78bc1cc7ca58dd59d68c7d,0x80e3f0d2fe4f2b7d2eaef322b203407cb88fbd1362a96da74af3ed1e3e0285f8f241bd8a7704c6c1494f1f,0x1d9ed68482f682f7d81afefd74c5ba1e4b876a0a95e17b53941e0d871180ec55f9eb12062c5d6fa6069411,0x13ada9f8180503c11d5d6e247123b98d8b99f401770864fa9bd7ada488f44856eb8289e9848f,0x558682b87391ba9800500d28fac6a78b28cc21,0x9bebe98ec3360b93ecfd17eb417af4032ff37b980af9c8662794e0d1ebb5,0x336d8419305e4a36d019ac7b18f2e4eeadc13a44ed663e987940b6010dbbd8c4839fc56d2e1,0x1ff48c1dd6ec52e1e7b3073731f868b69b187fabdf67ac2f7e41cd0a000744e4bc14f050d8639ac146bbb,0x586b8b7158a88c1b88f0b9a0bff0659743fd977d59d955d242f3b3d198ff29bed1273a6154e118396abaac0967f7a78748804e0a4739,0x273d6e1ccc8433b94769ea7d597d3522ae2036f7eeb6fa9b54868cc5770e5c4003,0x4a293160cbdc26870d7e7272128097ee7c977e31ce4bc54a3714703d0f74b,0x54d13d6def6ce2cd61812c9748bae235008852225163376e5f6653cf13484b265fd22140daa6d368be534b7133,0x115a8b67e79e9c800503399329ffd83dfa6d2817e2d022a193f90aa61185e7cd4141eb1ef91cb7677b96e7fc87,0x8ab5246ce2e922f828567eb34c08252a476b4e288d4aba366bf8f9c11b1f9a805c3b5d96acf5d72ebeee27f691cf53a63,0x9d405e827252ac98e736d3ae9f06a8df64d7a4c5865d7c3bf2a07b2c772796da5189,0x8aba87ce87e85350cc937f8716ab313e16222a370d2e783e95fb6c3283089575b73dea85,0x57e330cf3fde5507f6836d512282851fc780ee32a04b3fd38c755d,0x1251814a96f4003d51dbdf46dd438c7578bf5c06e1e7dde25d5bd0f2987cdefb,0x1f19fe178758da86aa8d3adcbe713c91769a50eda3346fa0430e073f14f4e8a5d7eed5526fcfef89fdc551,0x2f13f2cb13d0867a11dd59ce1e01220d40e97651e49cd7081e25d5997baecec75d9,0x11454ce44c40ce67295911fe6411dba9a017fcfdcf124caec9c48ddbd6f13b51170f93b025cde805,0xa383d2b1d83ecc7bdd61bd7b5700b85ab67f2ef4d359723a46e9b8b0e4a717b886e0ca4b82f072e0bee5,0x1f5a74a1b3477f9f501a3d377faa599bbfc751aa743a6c04a51,0x39447659789f04437875dec64dc54e31615e7ce581e0c767bafbccc53,0x13b5c16f972f80249871e14507c5bede94b96c5693d7c34d6b8f64875f37394fbf5c26bf69,0x327061a478f31b6f9aaeb97eb44788ae75024296301df99e560af0e9624838aa48df7f4f00d027bd8bf9db039b,0x15f80d5007f0babd958296a61569e4c84032006034bf25fd5e18af64ae6e8be0d527fd0727631503,0x6384e5b7946062cb82895dbe0eb1fb8cacac4df0e287bbb3bf93fc797edf538d75a0300ffc450a1af3d78ae02ef,0x7e819c0f19e7ab5ac847ee84e82d94292c54ce0f6313784e8acf,0x341f632b5ee1bcf513dea866f53bb4afbc8028356823e3a00744b771f55befee45,0x40a3f1ec6534b40497326e2f1ceccdfa3fb369630089bd82f3dfde252e33ec917,0x275f7264500d0d6da597bad6bd862c87718a5d3f2afd52b724b310653cfc505909,0x141ae65d42d4ee63f737940ac969e1ebd517ae2581acd385b4a4c612adf7bd077,0x83a4d65dd9e3dc5c308c22a4f0305c938a5add1daf60161ec68f71e078630a9be678e221561,0x85b5d4307af2c24136ae5f5e96e86dc20fd69ce93ca05119abf46c5e1b367c3b722ed2e7b6c64cfdb,0x16570fe1fa01aa18dec6653fcf1e68573526382f7a0de6fc8874fd386238666f02ef20c36c42d1051f4dfda2b,0x59ca3dedd63466bc5fa57d529c0430699bf20e96dc248102e1150cd35cb24aca68ad1bc7046e765e62421cbf,0xf53d7d46b63e04f4de817813bce39b23eb2195797a7f3deda9ce72eee0d70a41c305777,0x320e14a4af01e399480a6649e9a75b9e6d0866d92b3976c22d26a0f9720818ecd0419a78aa704b300a3d6fbce192827decfbf1836d6fe60d750939,0x271e747d14673f070f2dc1185b6fda7dbe52306e9f86c203f083e92966b27d62eaaa8285f834f162d0719934f19,0x29cedbede690f404b595f77bc0a904dc3d2dbc8c8ddb98f2ee3664aa597119e42f7b1c1d8b557c7be0e5a3c51a17,0x24ca977c3722aa3e87f13cdd41ae5a009009fb98d0ec49c26bd3f89867e07df9ac17d126089,0x86dccd7ef994a33dc4b2487b9afd214e66133ef9431fc710783f84210fd80958cd36d2c00ba0817c3d45ac8932a3f347,0x5cd92784986713c1cadeb70a56f4c7b372fcf9751a71a1e8015febf0d9ed89c2664013625a73b92d,0xcf027309ff4096096c0ced6197ccec1ee71cc6c597dc5329d2334a488eaea8e65234ec5c17a6d37ca6cb7dd51,0x10904d68f757a3f524ae89a449aab1982fccf00512842e3025ebe87cad259dbb2bc617f59a98c5,0x70f1069e7ef97ebf724cc8390951552e8f5caa462132cbec451065267fb6613ec9e2218a3699c0962f55,0x2f0a74688bab8b3058f413e5f7ae7b2c22c86c31a69d648d9eea5aaf1,0xa5eb6cb4f2f7cb2722bfed892bebe58a0a79f6291ad81d096be65b6ea2a031ebafdd32b8b903dc6539b3f,0x486c00e0145466403e173ce4a065128f0b5c5f9b73d968c0de143ca306150e3bc36062ca8b3793805a1d1e7833447f,0x6476d89b82da294802710530a1994bcff12e1157c24bb18c70680ed2085c68c5916ea567c3c03,0x1499b55523106ea7f78f5ef3bd2316813d07a72e5c3f52255e5ecbd2ad3e38b8c1cfe529,0x14fbd055c180ad0781cfc3df55ae14ce8cb737bbe65e0b149227a1,0x6f2c2f45e4b5a97a1f1a614e8d5d96ea9a088ce9817b85c36a4bd36672a97,0x224ff4353dacafda4212055b49af804843b1013fc574ad5cc44c4e37bc6efe18df47,0x2cfa9cc715fd0ace46848234b9903c2e2cc25ee350da64e85eaf87c290c0e4a97,0x5a3fe7fc46e3b7ab2dbd5ddb52f233e925a4dc688a2c045dc47e4854c26fd617ddf15a323eab,0x5582d99265b030d15066c668ab71196602c31452b369a79b31cbc93469015b551a55,0x207a1c7515318d371cd1cc104c92eff1d82f813d30685a531652b66fe5959e92b8b5d813cbc7b062e31,0xfa0e0c428fc085f3d93942b973609d56559e087a34e911cf8df63c092fc0f7eca3120234455f07fa2d1a627213b081,0x14a787f20d3585a75a48711ed0d86ec18a5d5862d2ae5db202b12ef7f35eb4622863f98cbac2bbda407,0x1c651326b85a33c356af0fab24accd1bbb7ca4bca7ac04aa5bf6aa36f,0x714280a3086927849f820bb5b6eba5280f6e7546cdf79a358c2d29f5523bbcc8d7204ffea8529a05934b3d,0xafeea77f87765593dfde86b7db348dc425081f4dd63a62106e5b0564542550af1bf31b,0x7abd758bd909ebd1448b31b91fd7ea81daf08b6a15b29852f69a72d6da6571414a6b1,0x55d3dabf71134a68725ba6f5be126389014c0743bb942be6c26fa0394ece21b80b333c20a5d6dcd400fbab8e509,0xbae38f213afbe77023631ab522aa3941866c222837fc26e7fa397197bc8d7d,0x190c2afb3bda74d2699fc9236ed8fba98277b831b0cc86692bb62596cf1a040e80d67a74f25,0x30dcdb5d9e6c209065f75c4104801210ccfadfa74569514a83bc5714c55a09f2146ab69d9493,0x3a08553e576fb7dd40c4cec58c51e5c07b8c7a781af460d3949e7013e6d8e0f959188fc0eca0d,0x9889a1ad1f28927220f9e082941fee5c72084a80de7370efc05ceb1c5b086241553366ff05266bd4d5a0d,0x11e3f80c8de2efb7f7aa850a3a3a7ecefbf2386959cf29c9009b5a8e75b0b4457f58d,0x151c72e713e23a4488fe63643affea87e81d4cf49b234d1be372354b5b2c71557,0x5d6e2ba615974a33a8a03a7785ede37e8d045f3d2e0293de8f83097f7b2033868bf0799eca129f46f25b,0x7a607021bc500c99cb99f087855f6b6909f9c0ff359393e7a2a45dfc5272cbd13d,0x3059a1896a81d73e2fae06777430603de5cff07c422965166b3b03ef331bd7fe8a8329f4c5b562f95ccee7bb1,0xee01c53959359af3f32d3b95a2a172b9b62b7444608b708ba1d56d9fcb7fe2e4f010c5b,0xc1045578f643e40839c104d7b303f38669cdf36ef5b810a910a5965732f31ac18bddc79ec5,0x1521d2615dde91de2b7a19adbddcd5f46606886dce8bbecb2d8ee6cab58567a8ab6b,0x1bf20e435deb196c71da3353443cf7ab700c61d6fc1818b6f3fec042834af856a7e1f0552b40a35,0x26c982d57badada37fcff8c6d3b39f089421af8f3cf7eea2f9217e7db348129823c02aaa6bb410d9886642cdbb3f8169cbad65,0x90672affbd4baf7181ac68b32d18feb1511adc62662aa8670f091,0xfbf52982b0aeca825c9fbbb4fbd8c18a2163cc995e25518a706dcb0b86848f83d70caef273eb18513da48a5,0x8710e375c1a44b2b688b11bc28e31058b4cc2deb448ec03b560036edfe1b22c3d5f15f8f3bb134bc4db8c0e4d7,0x1fe67408f8cca370fd2023643c08a86822cd0b8c0af79533beec432217db5a59cfd311c9c5ec907d666395,0x164c4e5773b803181480f47928d07acf9fbb602a1fc08d5fb4ec59819c09391b8c54303,0x43cd1eb49ea60ffc1b8bdfaa2cfdc34f661cfb29aa4d796c78116c23c78387ae99aef6c4a0c7abb83d5199f6f1,0x23491ff395306652b56c84caf9d8da786753e4e19eb37b65f158158a19cbdd56486fec56dd8b994401f37b,0x257960efb2d979cd675bfbe3cfd947fd9f72d4414570ce9cb4c4ef345e93f25ae28192288a4200cf01c9df1f,0x4df212b18ede1b8f7528658891523a50967da8c5ba54eee5155ad08e9c27abe5b79b9477,0xb247a06e78d429a97ab0bae69fdb9443d203551546a78d8f7af,0xbe740950c8686fd9c138398f79784ddd6dcb9e5fbf322373b4d750219a785b0190e92e3c07,0xc655ac63ab2fee96b9e89c227e8ab22d3dfae6d4a9126078b4b2c352787e435b6bdd047804fdfcd7f,0xbb5a8f9ea6ab36e354fac86f560bfc8c962b5a4e247836d85b08a9a16e30a3c041229030f,0x1fbe7c7bf15a56eb608fd3b0ca917d9467d42ad108421e43fe124d747a104631,0x5ebb50f1d414ef172e9a3207863e86de0b9bae6ff2908b734af0664f9b337d48496ffd679f6837807b61,0x4c63352494e8c6a1f80e271baccef8a1112ab9d0a985d7c50d50fef8747de19b69f,0x112ac71a66eb922c8c0573b98cfe6ffe39c808a1326f7a6d2c977a3127e6277c5d30e153,0xbddb8be77504353f047c57ca8f6a0fea35a440f6c98a05e1d3f187e034b584de1963a81406434c7bcb9,0xe3116c53a73c73fcc7d804aab73199260b2a776ca91cf3621804d9b4b5acc3ca8b75b58f975,0xb2337dba8514afec139993e2917e6adfab4a384353f89bef177d3e2c683f1fcf0b1e69dbb039c63,0x2dd4541e5501feace83779861145a5323520c317a7cd9663b34636d3b5b13,0x171bacdf78a0da8e1009460ec7a16b558a9f02fd0a9b9f02a6240bf0de0a2822bb,0x578ab60b63f9a8f4b750aea8b8b1e46edf5ae0954b960f32fa5b06a1c49cfb8d264bc1d09f6da2793ca6b7af1,0x1f04f48d6d52a4c6faf611dcb4948d6b63f441982b0d74d0e8b43cedbad0e2d2ed8a36adc73,0xa2d54cdf8cda485cdf2aa3470ea847e3d622f96f9297c54b8c7aa43b942cc0484240a4c628e4a589,0x21dce5203450308933bd85337905f099c5ea1e9319f62ed639c4da69c2c28fc475a8cf768cd5b,0x36adbc783a80cbe6a5e3515ed1c28cb0f82b761172f725caf7d1d2844281cd8b238d6c40990fdaec7cdf,0x39e67275b7631019697f9c98e22561cf72dc0faa28841aad4a4f5ab30c3e0b,0x2ebc3eaf4ead1d84b1f9ee181c097aec74cce462b85ca7cd4e8aa927b329b,0x286eaaf5de13f6b4dd04644e8912e897add16dd748de863def74a3527,0x2417645ba96e7b49948e1c3fe0b73084adaaf1c7f616000e0dcf60e809,0xd299fc8f5c2e6093440939a4f01ade236127ac910b6e9182e4c67bba33228311d0ccfc50adcce4c3679541e3,0x4e390eaa7c151002a3488b71080eef30e1e772cc84835e538ce9daa147,0x458828ee44ea0ce035db31c78ef7bf7f98ea5f1292becf4097fbbbb0d1bb48655c797a58e61ec8f6b0d02ac2476119,0x387a3eb78af7a913fb0eb14e0d72dcff4b07fcfb289a03f48764467a108b5096d5c71f28d1ec6e9325944d3f9,0xdbf65c3ae707bb307101f808a829a61ccb78c00496273b994b7533ac6047ce09414b1259,0x10a6da681d52d8b95344cb5a0933be5622471a5730cf8c3ecfe78000e580b,0x7a50cc75a01f376abbd2e8a0ac9561d22599603315ef91875a62bdb1aa4b2afd828379ff2e7723,0x352ab3943f28198a9e2a7092be73030a85b74da3fb0dbfd73e7694805d387a63472d51531d,0x1ad7db41ae93ee77417db6f76c3bf2bf88d00c97aae1a055c13f,0x866e4dfb2927cfa3de602bafa1d9f6144e85e2c64eef04516fb9766b48440667de8b4c9,0x3c66df56a53e70631f6d32e92a74e185b8b2bf659aff63af478015dfb7def0f570972638519,0x259a86360186c4aa396b64db7be3976ad3b90f7f76aff9fca981b006629c97196377838282bc8180acaefd,0x3ef800bfb25ba4c39df9d25fdad9ffe07eb6045a8451329a2fc910a22f364dfa2aee3a94bb,0x15a25b3615e5a19b4fb40feae1bf9c37a3174cc54cd8986319003ec3c7ab3738b2de6075295dd32d3,0x1c100e8add276e06576c6430b0a6dd9b16ae89d28188e9627bbd4b1ba9c11ec61abf57,0x310f7dbfc1e11f1aa5e58f8436e40f97f96902b3fd56c312e3ca320c4a6ae651615e33f6c520a0f54af6856693,0xe0fd4acf6f212b8d4bd455169542d6221692e869d0df3c4820216e63ebfb0aa88145bf4e89ba4dff355b6ecf1935,0x4f18bf53804a1692434f7013a505ee35da1d9d71b7907f07c064e396e3f8a799241ceb721a3aff495d,0x112dfdda1fd76c7dfff199bafb98bb5b1a491732f1d2e24d73c6e860f4c2abb4cbe0d853,0x9c73c327e18a719697294c8a2ef681972ee9d70b696e188c9a474abf1b11e803463b01cf68c2dd967527b,0x3fe568d6b1b42fd9c9956f32c961020e8082a812629323f08bb132bb3264fff292a6c97,0x117216219785716f7f6bca769f856bc6d683aaee3ef9453562026da82343474ce83cc41177a80e6f1,0xb80832df918d61fe0c3cc3fa6c61c8f795e4cfcbc16bb60aab259436ccc784d757a745607171,0x4c982ac00d3d8007c91b4bfbcd3ff8ca7e5979ffb5f4d5593a1247b764698de1435df561928a3b57f084e6e8da757,0x5ee52c65362ce8632977ea407fd981ac3e15b0f1b73d9e314a929e2c9ef079f56514a81c2a5d77197,0x161f38a9d1a992c0fe500dc8db714e65bf5220b116b41d1e7d4565c66543204022cb7409cb4ca8b7bd30debad5409,0x90eddf02b98f4fe26d8c517cb43c943bf257597a8f439a7236fb1acb8085f975ee258a1537d042a17,0x274bb6ec4dc2529435b85b58ae407c4a54c3431e3d6d6bbca380182f21d4c6a120473d916e278039,0xc413a9a8fcaf60af35a924f5ccbc617cde8eac3efc290f1d714db692b9779cba8cc6d115c44e3,0x50dff584f79325870ec5a3119dda87fbbe04af231cbd81fead9e6fb10cfbef60a9ea26f73,0x998150e2d16b42c10f62b3885928d7c23e63e0da898017169478c3756be3abb25f8e3,0x7bc9d6ae0e4ab1bacf8cb811b2ad5e81086fc40ff8cc8fc7abfd10773c795481f3f,0x1c5d46a5dffaaec74593867b88e490134eb593e0c0145ab0976814d1959ebc9b55e5e72d6cec07610ce491d4cef663,0x366d93a8938d10f730e0e65ea91e6b554ac413ff9cfe97a9a3c287587c6aeb,0x2776f47470a527d74eaee2ad7e7e1307903cf2079697f566f6c36ed1a02d72b8f9,0x274b008599ad27e9d4bd11c4ef02df44c7a38ee70664108b72a05f6bbef8a50628b6861f83,0xa34e2d617312473f035d0ace851a4ba5c1867e3499605ebc5e1add181fae7c4304891,0x1]
def wheel1 : Array ℕ := #[0x1,0x39,0x165,0xd,0x3,0x7,0x1,0x3,0x45,0x1,0x3,0x85b,0x3,0x1f,0xd,0x2f,0x3,0x69,0x15,0x1,0x7,0x5,0x1,0x1,0x21,0x1,0x1,0x1,0x7,0x1,0x3,0x49,0x1,0x1,0x1,0x1c1,0x1d1,0x1,0x1,0x1,0x3,0x1,0x1,0xb,0x1,0x3,0x39b,0x1,0x3,0x1,0x1,0x11,0x1,0x1e5,0x1,0x1,0x1,0x5,0x1,0x1,0x1]
def factor (p : ℕ) : ℕ :=
  let g := Nat.gcd p (wheel0[p%251]?.getD 1)
  if g != p then g else
    let g := Nat.gcd p (wheel1[p/251%61]?.getD 1)
    g
theorem factor_dvd (p : ℕ) : factor p ∣ p := by
  simp only [factor]
  repeat' split
  all_goals exact Nat.gcd_dvd_left _ _
end OMA.FortySevenH3Wheels

/- Packed input for the previously checked finite q=47 windows. -/
namespace OMA.FortySevenOnes
open FortySevenCompact ElevenCensusReplay ElevenReplaySound
def primeAt0 : Array ℕ := #[47,61,73,191,281,383,487,563,751,1123,1531,1951,0x8cb,0x8f9,0xb6f,0xbf5,0xd2b,0x11e7,0x16d3,0x17e9,0x17ff,0x1a51,0x1fff,0x23e3,0x247f,0x2fd1,0x34af,0x3cdf,0x3cf7,0x3ffd,0x47c3,0x5fa1]
def primeAt1 : Array ℕ := #[0x5ffb,0x6943,0x6947,0x6d7f,0x8f3f,0xb69f,0xb6ef,0xbf5f,0xd2bf,0x11e6f,0x11f0b,0x14083,0x16d2f,0x16d39,0x16d3f,0x17e87,0x17eff,0x1a50f,0x1a57f,0x1e0c5,0x1ffff,0x2317f,0x23cfb,0x23dcb,0x247ff,0x2da7b,0x2fd7f,0x2ffe7,0x3676f,0x3cf7f,0x3ffdf,0x456f7]
def primeAt2 : Array ℕ := #[0x479bf,0x47c5f,0x5ad63,0x5b4bf,0x5b4e3,0x5fa1f,0x5ffb7,0x68273,0x68d37,0x695fb,0x78161,0x79edf,0x7ffbd,0x7ffff,0x85a3b,0x8f857,0x8f873,0x9d3d3,0x9e0f9,0xa0417,0xa3b71,0xa43e7,0xb6e7f,0xbf43d,0xbf47f,0xbff5f,0xbffff,0xc8759,0xd2bff,0xd6de1,0xd9dbf,0xdaf9f]
def primeAt3 : Array ℕ := #[0xf0623,0xfff7f,0xffffd,0x10b475,0x118bf7,0x11d913,0x11e7d7,0x11ee53,0x11f0bf,0x11f0ff,0x13a7a7,0x13c1e7,0x14082d,0x146c99,0x16dcf9,0x17e87f,0x17feff,0x1a420b,0x1a51ff,0x1a57ef,0x1b5fbf,0x1e0c47,0x1e6f7f,0x1ffefd,0x221051,0x23af2b,0x23dd7f,0x23e1f3,0x2744dd,0x28edc3,0x2d0845,0x2db939]
def primeAt4 : Array ℕ := #[0x2fd7ff,0x2ffe6f,0x2ffff9,0x34aeff,0x34afdd,0x34affb,0x36be49,0x36be7b,0x36be7f,0x3c0835,0x3c0b0f,0x3c188f,0x3cf7ff,0x3fffdf,0x47b8bf,0x47b94b,0x47c2b7,0x47c3e7,0x4e9e93,0x51b267,0x51db85,0x521db9,0x5b4bff,0x5b4e3f,0x5fa1e7,0x5ffcf9,0x5fffed,0x643ac3,0x6947c9,0x6947cf,0x6b1671,0x6b95f1]
def primeAt5 : Array ℕ := #[0x781069,0x78313f,0x884143,0x88415f,0x8adedf,0x8b1377,0x8c5fb7,0x8f3fff,0x8ffff3,0x9d17f1,0x9d3d27,0xa03d9b,0xa36085,0xa3b445,0xb449a9,0xb69c5f,0xb69cff,0xb6e4e3,0xbf41ff,0xbf47ff,0xbff9ed,0xc87587,0xd21057,0xd285ff,0xd2877f,0xd62cef,0xd74ac7,0xda2747,0xdaf497,0xdaf927,0xdafdf7,0xf020d7]
def primeAt6 : Array ℕ := #[0xf02c3b,0xf0623f,0xffffdf,0x10b431b,0x110ee2f,0x1125bab,0x11e6fff,0x11e770b,0x11e7d7f,0x11ee2fb,0x11f0ff9,0x11ff69f,0x11fffe7,0x13a2fe1,0x13b188f,0x13bd7f3,0x13c1fe1,0x1403239,0x14083ff,0x14876e3,0x14876e7,0x16b58ff,0x16c0f9f,0x16d2fff,0x16d39ff,0x16d3d7f,0x17ebdff,0x17fefff,0x190eb3f,0x1a39df7,0x1a51fff,0x1a572d3]
def primeAt7 : Array ℕ := #[0x1ae958f,0x1b46e7f,0x1b5fbff,0x1d7b78f,0x1e0c47f,0x1f0fd4d,0x1ffe7ff,0x1fffef7,0x2168635,0x216df09,0x220fb0d,0x221057b,0x224aeab,0x22c4ddf,0x23b1f83,0x23dd7ef,0x23e0813,0x23e1cff,0x23e1ff3,0x23fffab,0x247ffff,0x2744ddf,0x277aed9,0x2806471,0x28075ff,0x280f66f,0x2d1268f,0x2d7c48f,0x2d81b71,0x2d90157,0x2da5dc1,0x2db9ff3]
def primeAt8 : Array ℕ := #[0x2fd0dff,0x2fd2815,0x3411337,0x3412975,0x3412c4f,0x34a3e49,0x34afbff,0x34affbf,0x3582d73,0x358a4d3,0x35d2b1b,0x35d2ec7,0x3676fff,0x368a3f7,0x3c188bf,0x3cf5245,0x3cf6f7f,0x3d4431d,0x3fffdff,0x4420a17,0x443a6d7,0x443b8bf,0x4441bd9,0x456f7ff,0x479ca47,0x47baf9f,0x47bafff,0x47c3e7f,0x47c3fff,0x4e9e407,0x4e9e9bf,0x5050d4b]
def primeAt9 : Array ℕ := #[0x5050d99,0x51b267f,0x51db227,0x521d6d7,0x59acee7,0x5b73fff,0x5fa1fff,0x5fad027,0x5faffdf,0x5ffbfff,0x5ffce7f,0x5ffff39,0x68252e9,0x68bb703,0x6947c8f,0x6947ffb,0x6947fff,0x695cb4b,0x6b14f9f,0x6bfff63,0x6bfff69,0x6ceddff,0x6cedf7f,0x6d13a37,0x6d7cf5f,0x6d7fcff,0x75eddc7,0x75ede9f,0x783136f,0x78313ff,0x79efdff,0x85a18d7]
def primeAt10 : Array ℕ := #[0x85b7c27,0x87373eb,0x884147f,0x887717f,0x88839dd,0x88f5bf9,0x8f33863,0x8f37dff,0x8f3a07f,0x8f717ff,0x8fffeab,0x91f927f,0x986eab9,0x9d3c80d,0x9d3d26f,0x9d3d3ff,0x9d8a15f,0x9debb67,0xa36084f,0xa3b4ced,0xa3b6e93,0xb449a9f,0xb607cf7,0xb635b9d,0xb69c5ff,0xb6ca9a9,0xb6e7eff,0xbf41fff,0xbf43cdf,0xbf4a057,0xbfff9c9,0xbfffe3f]
def primeAt11 : Array ℕ := #[0xcf38923,0xd1773ff,0xd21057f,0xd2877ff,0xd28f91d,0xd28f927,0xd60b5cf,0xd62934f,0xd6d9483,0xdaf6d6d,0xdaff9ff,0xdaffedb,0xef2235b,0xf0623bf,0xf37bf7f,0xf3dffff,0xf87ea67,0x1107e45f,0x110ec483,0x110ee2fb,0x11106f67,0x11626edf,0x11e670c5,0x11e7291b,0x11e7f70b,0x11ee2fe7,0x11f0bfff,0x11f0f9ff,0x11fffe7f,0x123f7fff,0x130dd571,0x13a79913]
def primeAt12 : Array ℕ := #[0x13a7a4bf,0x13a7a681,0x1403239f,0x14082dff,0x14143663,0x14143667,0x1476dd27,0x1599aea9,0x16654609,0x16be83ff,0x16d39fef,0x16d39fff,0x16dcf9ff,0x16dcffff,0x17df380b,0x17e840b7,0x17e940a7,0x17ff3e7f,0x17fff3ff,0x17fffb3f,0x18ed46ab,0x190e34ab,0x190e4a7b,0x19f14e8f,0x1a135d17,0x1a51f24f,0x1a57ee7f,0x1ac5950b,0x1b492f6d,0x1b5e6505,0x1b5e90b7,0x1b5edad9]
def primeAt13 : Array ℕ := #[0x1b5fbfff,0x1b5ffdb5,0x1c94ae7b,0x1de446b5,0x1e0c437f,0x1e1e4fc1,0x1e6f0115,0x1e7bfffd,0x1fffeff7,0x216e7439,0x22101c4f,0x2220e773,0x22b6aa41,0x22b72dff,0x2317ffff,0x231ffb9b,0x23c40d09,0x23cce189,0x23cce18f,0x23cdffdf,0x23ce523f,0x23cfbfff,0x23e1ff2f,0x247ddc07,0x247ff927,0x261b8f81,0x274615cf,0x274f497d,0x274f4d01,0x277aeb5f,0x280f66ff,0x28107fdf]
def primeAt14 : Array ℕ := #[0x28d78c47,0x28d8213f,0x28d933f9,0x28edba4b,0x290edf3f,0x2cd667e1,0x2cd66a13,0x2d126bcf,0x2d8d39df,0x2da73fbf,0x2db9ff2f,0x2fd07fff,0x2fd0f7ff,0x2fd2814d,0x2fd7bfdf,0x2ffe6fff,0x2fffe723,0x2fffe727,0x2fffe7f3,0x2ffff9ff,0x332ca8f3,0x332ca8f9,0x33ce248f,0x34a1dae3,0x34a3e49b,0x34a3e4ff,0x34affbff,0x34afffff,0x3581580d,0x3676eff7,0x3a14b1c1,0x3bc8664b]
def primeAt15 : Array ℕ := #[0x3bc89a9b,0x3be67b87,0x3c08d8e3,0x3c1876ff,0x3cf5245f,0x3cf60901,0x3fffdedf,0x42d0c69f,0x42d0c6ff,0x4420389d,0x4420a3ff,0x4587d447,0x4589bbdf,0x463ff2d3,0x475b5bff,0x479ca47f,0x479dc2ff,0x47c3fe7f,0x48fc93f7,0x48fff6df,0x4c440d27,0x4e35c08f,0x4e5d0fd9,0x4e5d18d3,0x4e8bf87f,0x4e9d21ff,0x4e9e6d43,0x4e9e92f9,0x4ef5fff3,0x500c3f89,0x501d3e73,0x5020ffff]
def primeAt16 : Array ℕ := #[0x51ae3eb3,0x521dbe7f,0x5343db7f,0x59accfc1,0x5a24d67f,0x5ad63fff,0x5af891df,0x5b1c5b7f,0x5b1eac5f,0x5b4bb83f,0x5b4e7ffb,0x5b4ff495,0x5b73e7fb,0x5fa1e6f7,0x5fa1ffff,0x5ffaf7ff,0x5ffcddff,0x5ffce7ef,0x5ffcffff,0x5fffce7f,0x63b51aaf,0x643929eb,0x684da623,0x68bb703f,0x68e0e97f,0x69449b6d,0x6b148e8f,0x6b16542b,0x6b6fff3f,0x6ba5dbe7,0x6d1181f1,0x6d147edf]
def primeAt17 : Array ℕ := #[0x6d249b7f,0x6d7b6fff,0x6d7fcfef,0x75edeff3,0x7790d28f,0x77cceb19,0x7811b1c5,0x7812d5b9,0x783136ff,0x79bfc31f,0x79efdfff,0x7a8b9be7,0x7ffbc001,0x7fffe7ff,0x7fffffff,0x85a18d3d,0x85a18d7f,0x87cfd42f,0x883f22ff,0x8840713f,0x886f78ff,0x8873e723,0x88839ddf,0x8adeffdf,0x8c7b9bff,0x8ec8703f,0x8f37b863,0x8f3fe3a5,0x8f6d0473,0x8f717fef,0x8f857fff,0x8f87ffff]
def primeAt18 : Array ℕ := #[0x8ffb76f9,0x8fffe379,0x91fb4b7f,0x9d17f1ff,0x9d3d3113,0x9d3d3407,0x9d3d37df,0xa04167ff,0xa041fffd,0xa35b4dff,0xa3607713,0xa36085ff,0xa364fedb,0xa43fb7f3,0xa687b6fd,0xab7c16e1,0xb32a34df,0xb359a83d,0xb359a843,0xb359cabf,0xb3b3a26f,0xb5f123ff,0xb604d27f,0xb607931f,0xb638872d,0xb69cfff5,0xb69ebf7f,0xb69fe92b,0xbeffdc2f,0xbf43a05d,0xbf47ffff,0xbf59c501]
def primeAt19 : Array ℕ := #[0xbf5fffff,0xbff7a003,0xbfff9cff,0xbfffe7ff,0xc895063f,0xd044cd1b,0xd04d126d,0xd1a072c7,0xd2105b9b,0xd2873139,0xd2891c89,0xd28f93fb,0xd2bbffff,0xd2bf5fff,0xd2bffffb,0xd605efad,0xd62934ff,0xd72a3fe7,0xd74bb7f3,0xd74bfb19,0xd9dbffff,0xda2747ff,0xdaf497ff,0xef2235bf,0xf023638f,0xf0623bff,0xf062497f,0xf062969f,0xf37bf7ff,0xf37f8271,0xf3dfffff,0xfff38005]
def primeAt20 : Array ℕ := #[0x10b431bff,0x10b475fff,0x10b6f0b11,0x10b6f61e7,0x10b6f84df,0x110828ffb,0x11082bfff,0x110e7ce45,0x110ec483f,0x115b966df,0x11626edff,0x11626ef7f,0x11e6fffff,0x11e7d7fff,0x11e7dfff7,0x11ee2ffdd,0x11f0ff9cf,0x11f0ff9fb,0x11fff6ae9,0x123f24f6d,0x123f6c49f,0x123ff68dd,0x123ffdb7f,0x13905c493,0x13a26ef7f,0x13a2fe3fd,0x13a323ed7,0x13a32dfe7,0x13a7a7dcd,0x13b17c4a9,0x13b188969,0x13bd7ffcf]
def primeAt21 : Array ℕ := #[0x14030fe27,0x14032387f,0x14082dfff,0x146c99fbf,0x14731f4e7,0x1487f6fcf,0x166b3509f,0x16b52fc0f,0x16be2183f,0x16c092b41,0x16c0f263d,0x16d2ee0fb,0x16dc0b2c1,0x16dcfd245,0x16dcfdfdf,0x17df3ec2f,0x17e8340bd,0x17e8740b9,0x17e87ffff,0x17e8ffdff,0x17e8ffffd,0x17eac0f17,0x17eb37a77,0x17fedff3f,0x17fef4005,0x17ff39fbf,0x17ff3fffb,0x17fffb3ff,0x17fffb7ff,0x19ae13eaf,0x19f0e1723,0x1a135d17f]
def primeAt22 : Array ℕ := #[0x1a2ee7fdf,0x1a5126db3,0x1a5772d43,0x1a57effff,0x1ac523a3f,0x1adabda9f,0x1ae547fcf,0x1ae97f633,0x1b44e8db7,0x1b5e6505f,0x1b5edad9f,0x1c94ae7af,0x1c94ae7bf,0x1d7b7bfcb,0x1ddd77d9f,0x1e0c477df,0x1e6ffc31f,0x1e7b0c1ff,0x1e7b7bf7f,0x1ea2e6f9b,0x1ea2e6f9f,0x1ffefdfff,0x216e7c739,0x221051fbf,0x221057fff,0x2220db01f,0x223d6fe7f,0x22c4d966d,0x22c4ddef7,0x22c4ddefd,0x231ed9d3f,0x23cdffdff]
def primeAt23 : Array ℕ := #[0x23ce91827,0x23cedee37,0x23dc016ff,0x23dc5ffbf,0x247e49ed9,0x247ecc007,0x25633aeb7,0x262206937,0x27440767f,0x274647daf,0x27625dfbf,0x2779ba48d,0x28074b77f,0x28106e6ff,0x28d6d37ff,0x28d933f7d,0x28e63e9cf,0x290fedfcb,0x2bf8e7c8b,0x2cd66a0f3,0x2cd672aff,0x2d12653e7,0x2d6a5f81d,0x2d8125681,0x2da7292c5,0x2da73e7cf,0x2da73e7ff,0x2db8183ff,0x2db9f3fd7,0x2db9f3ff9,0x2db9fbfff,0x2fcfc227f]
def primeAt24 : Array ℕ := #[0x2fd07d701,0x2fd3e815f,0x2fd7a8141,0x2ffdfdfff,0x2ffdfff7f,0x2ffe73f7d,0x2ffff67fd,0x2ffff9ffb,0x3223d3bff,0x3225ae557,0x33ce2cb1f,0x3413449b7,0x3469a5cb1,0x34a1b680f,0x34a3f96b7,0x34afdfffd,0x34afe4d53,0x34aff61ef,0x34affffff,0x3582eef57,0x35ca8ff99,0x35d2feaff,0x35d2fedf3,0x3688c0f87,0x368b87fff,0x36bda000f,0x36bdb5b3d,0x36bdca03f,0x36bfe7fbf,0x3bbaefb3d,0x3c188efff,0x3c18a5a7b]
def primeAt25 : Array ℕ := #[0x3cdff495f,0x3cf7eff7f,0x3cf7fffff,0x3d44323f9,0x3d97e4fb1,0x42d0c69e7,0x42d0c69ff,0x42dbe11ff,0x4439d5167,0x443b8607f,0x444143c9b,0x4496edfcf,0x45878fb21,0x462fdce7f,0x479d03f7f,0x479f5c303,0x47b7ffe2d,0x47b802dfd,0x47c3e7fbf,0x47c3fe5df,0x47fff6ff9,0x48fc93f7f,0x4ac6724bb,0x4c42cc609,0x4c42ccc87,0x4cf900e7f,0x4e88a0abb,0x4e8bf87ff,0x4e8c8f0ed,0x4ec6225a3,0x4ef5fff3f,0x500c65711]
def primeAt26 : Array ℕ := #[0x5020b3ff7,0x50274db13,0x51af1886d,0x51af87f51,0x51afb103f,0x51b1c97ff,0x5997b9bb1,0x5b024ad07,0x5b1a6481f,0x5b1c5b7ff,0x5b4b18477,0x5b73f4913,0x5b73fe5df,0x5f7cfb0bf,0x5f9e02f7f,0x5faf7fbdf,0x5fafffff7,0x5ffce7fff,0x5fffedfff,0x5ffff38ff,0x644a831f7,0x67c386637,0x68bb703ff,0x68e0737f1,0x694254427,0x6943ec433,0x695c65027,0x695fafff7,0x6b04bf6d7,0x6b951ff2d,0x6b951ff3b,0x6cea988ff]
def primeAt27 : Array ℕ := #[0x6cedd03ff,0x6ceddffff,0x6d10a6f7f,0x6d1181f1f,0x6d147edb7,0x6d170f6df,0x6d796b091,0x6d7b6ffff,0x6d7cfff9f,0x6d7fcfeff,0x71ba4ba2b,0x7772bca2f,0x79bdfbf7f,0x79bfc1387,0x79ea489ff,0x79ec25117,0x79efffffd,0x8873aa2cd,0x88836c07f,0x88a61bf39,0x8b1376ff7,0x8b1377fff,0x8c596b7ff,0x8c5fb7fff,0x8c5fede79,0x8eb35c503,0x8ec897fff,0x91f739617,0x91fb66dff,0x9d17f0fdf,0x9d17f1fff,0x9d8be2547]
def primeAt28 : Array ℕ := #[0x9de6d566b,0xa018d401f,0xa03d9bfff,0xa041ebf7b,0xa15fafed9,0xa28b23d03,0xa2c83a0df,0xa35f1909f,0xa364cfe4f,0xa364fedbf,0xa3b43177f,0xb5ac5ffff,0xb5f41ff7f,0xb638872df,0xb638b402d,0xb638b6fdf,0xb69cf9fff,0xb6e7cfe7f,0xb6e7fffff,0xbf3c05efd,0xbf43dffff,0xbf43ffdff,0xbf59f909f,0xbf5f60501,0xbf5ffffff,0xbff7a0027,0xbff9e800b,0xbfffe7fbf,0xbffffffff,0xc896b955b,0xcf386729b,0xcf38923ff]
def primeAt29 : Array ℕ := #[0xd1a6972c7,0xd2b566201,0xd2b60f00b,0xd2bf5ffed,0xd9d5311fd,0xd9dbefdff,0xda2956f7f,0xda298fdb7,0xda48d7501,0xdaf6dfdb7,0xf3d4913fd,0xf3d4917ff,0xf3d82407f,0xffff7ffff,0x10b431a7ff,0x110e7aa783,0x110ee2b267,0x1161f511ff,0x116239801f,0x11d600edeb,0x11d6777d03,0x11d90e07df,0x11d9139d83,0x11e7d7ffff,0x11e7ddc303,0x11ed9c12f3,0x11ee2708db,0x11f0f9ffff,0x123f24f6c7,0x12b19a2acf,0x12b19c92ef,0x13972cbf1f]
def primeAt30 : Array ℕ := #[0x13a2fe3ffd,0x13a323bac3,0x13a323ed7f,0x13a32dfe7f,0x13a79b50ff,0x13b12eb7bf,0x13b17c4a9f,0x1403a5977f,0x140825fbe7,0x14083fef7f,0x145b9acfff,0x146b776db7,0x146bc0243f,0x146be1fd47,0x146bec40ff,0x146c0ee25f,0x16be2477ff,0x16c5fd59f7,0x16c68db1ff,0x16c6b55447,0x16dc4917ff,0x16dcf9ffcf,0x16dcffffe7,0x17df380bff,0x17e83e7a27,0x17e83fdfff,0x17e840b7ff,0x17e8ffffdf,0x17eb409fff,0x17ebdfffff,0x17ebffffdf,0x17ebfffffd]
def primeAt31 : Array ℕ := #[0x17febdffff,0x17ff39fbe7,0x17ff39fffb,0x17fff3ffff,0x17fffb7ffb,0x19e71245ff,0x19e71247fd,0x19e7165531,0x1a08995a81,0x1a2edc0fff,0x1a420b735f,0x1a50db4077,0x1a50ed717f,0x1a50f26e3b,0x1a51fffbff,0x1a56acc401,0x1a577fffdf,0x1b45b80b7f,0x1b491aea01,0x1de37da93f,0x1df354677f,0x1e041adb7f,0x1e7a84851f,0x1e7a91b005,0x1e7b0c1fff,0x1e7bffffdf,0x1ffe70009f,0x1ffefdffff,0x1fffef7fff,0x2168635fff,0x216ddf7a87,0x216df09fff]
def primeAt32 : Array ℕ := #[0x216e7439ff,0x220faab83f,0x221d80140f,0x224b7bb677,0x22b7bff0c7,0x22c4d966df,0x22c55e9d47,0x2317fb79e7,0x231ff9697f,0x23b1f83fff,0x23cfbfffff,0x23dad8d677,0x247fed1b9f,0x2711fe2d03,0x27447e503f,0x274647daef,0x2752d762ef,0x28060d8591,0x28106e6fff,0x28b21a776d,0x28d78a914b,0x28d7d881f7,0x28d7d881fd,0x28d8213fff,0x28d937ea55,0x28e63e9cef,0x2d6a5f81df,0x2d6b1fdfff,0x2d7c48ffff,0x2d7d07fd03,0x2d8cb3fbdf,0x2d8d6aa88d]
def primeAt33 : Array ℕ := #[0x2db6de59ff,0x2db9f3fd7f,0x2db9ff2fff,0x2fd068179f,0x2fd07e72df,0x2fd0dfffff,0x2fd7fef7ff,0x2ffd7fffff,0x2fffe7ffff,0x2ffff9ffbf,0x2fffffff9f,0x31e2d16e8b,0x3225a1c75f,0x345db81ffd,0x3469a5cb1f,0x34a3e4ffff,0x34affbffff,0x35825fb6b7,0x36753eaa3f,0x368b6b8701,0x36bcbc5c5f,0x3bbad47887,0x3c08742b23,0x3cdff495ff,0x3cdff8271f,0x3cdfffffff,0x3cf51290d7,0x3cf7ffffbd,0x3cf7ffffff,0x3e7065df6d,0x3ffce0013d,0x3ffde0007f]
def primeAt34 : Array ℕ := #[0x3ffde7ffff,0x3ffde80041,0x42d0c69e7f,0x42dce873fd,0x43e7d3626f,0x4588e6007f,0x4589bbdfff,0x458adff927,0x462c95c17f,0x462dc7eb7f,0x462fd2d705,0x462fdbac27,0x4759212223,0x479beff7ff,0x479da823ff,0x479dc2ffff,0x479f52921d,0x479ff1d27f,0x48fc93f7ff,0x48fdda5d07,0x48fdf2505f,0x48ffffff6d,0x4e8be05551,0x4e8bf8ff7f,0x4e8cb7f9cf,0x4ec5f12a37,0x500c65711f,0x516434eed9,0x51af188dff,0x51af87f51f,0x5343f060f7,0x5343ffdb7f]
def primeAt35 : Array ℕ := #[0x59aca561ff,0x5ad63fffff,0x5b024ad01f,0x5b1ad0fb7f,0x5b73e7ff3b,0x5b73fffbff,0x5b73ffff9b,0x5d2bb801f7,0x5f7ff40fff,0x5f9eeb077f,0x5fa102dfff,0x5fa3d02dff,0x5facf9877f,0x5ffbffefdf,0x5ffcd0017f,0x5ffcffffff,0x5fffcffbff,0x68bb703fff,0x68e2e47477,0x69447fc1af,0x69449b6cff,0x6adc4bec0f,0x6ceb03ffff,0x6cedc988ff,0x6cedd03fff,0x6cedffdfff,0x6d7cc9417f,0x7550a9cefb,0x79bc31ffff,0x79ea20907f,0x79ec08e201,0x79ec307fff]
def primeAt36 : Array ℕ := #[0x7c3f77db7f,0x7ffbdfffff,0x85a3a6f14b,0x85b7c27fff,0x85b9d0e7f9,0x892ddbfed9,0x8adcb366df,0x8b0f167cb5,0x8b113329d7,0x8b11f07fff,0x8b15bfc307,0x8c5fa5ae09,0x8c5fe5adff,0x8c7fb747bf,0x8eb3a41d03,0x8ee38c44bd,0x8f33427307,0x8f37dfffff,0x8f3ea52439,0x8f7005bfff,0x8fffedff3f,0x91fffffed9,0x9d17f0fdff,0x9d17f0ffdf,0x9d191f6bbf,0xa018cae23d,0xa0412d5e39,0xa041b9bfff,0xa2bed9260f,0xa35bbb7fff,0xa35e311fff,0xb5f10bf03f]
def primeAt37 : Array ℕ := #[0xb60495a07f,0xb631d2877f,0xb638b402df,0xb6e0296301,0xb6e7748c17,0xb6e7ffff35,0xb6e7ffffef,0xbeff9d83ff,0xbf3b08705d,0xbf3dce0f41,0xbf47e757b7,0xbf47fffe7f,0xbf59b31105,0xbfef000003,0xbff1c84241,0xbff5effff7,0xbff9a0017f,0xbfffe7ffff,0xbfffffffff,0xcf870cad83,0xd9dbe4c183,0xda2dc05bf7,0xdaf9efffff,0xdaf9ffffff,0xeeeb51e21f,0xef22132c7f,0xf02599f3ff,0xf3d85d001f,0xf3dfffffff,0xfff7d00101,0xfff7effff7,0xfffefc0041]
def primeAt38 : Array ℕ := #[0xffff500017,0xffff7fffff,0x10f1766fd03,0x11626ef7e7f,0x118ff6e8f7d,0x11d67483fff,0x11d6777d03f,0x11d90e07dff,0x11e770bfffb,0x11e770bffff,0x11f01d5b851,0x123ff7fffff,0x123ffdb7fff,0x12b19d1ae9b,0x12ce1caac39,0x130d77a047f,0x130dd085c3f,0x138fbf2fcff,0x13a2fe1ffff,0x1403195c47f,0x14039cf6047,0x14083737ffd,0x146bc623d03,0x146c6848147,0x1599b277c31,0x166544f6eff,0x166581bba17,0x16b52fc0e7f,0x16b52fc0fff,0x16dc4917fef,0x17ded5908f3,0x17dee1740ff]
def primeAt39 : Array ℕ := #[0x17df3ec2fff,0x17dffb85d03,0x17e83e7a27f,0x17e83fdffff,0x17e87bfffdf,0x17e87ffbfdf,0x17ebf403459,0x17fde00bfff,0x17fef4005ff,0x17ff36fffff,0x17ff3d0017f,0x17fffb3ffff,0x1912d0e3aff,0x197d02670bf,0x19f0d642edb,0x1a37e68d8b7,0x1a502bd2eff,0x1a50fffffff,0x1a51bffffff,0x1ab712fb03f,0x1ab82ab606b,0x1ac175fc37f,0x1e046c71dff,0x1e7a91b005f,0x1e7bf0c1fff,0x1ffef800305,0x1fffeff7fff,0x2168634f7ff,0x224a6da3fe7,0x224b7ffffcf,0x22c4ddef7ff,0x2317eb9d01f]
def primeAt40 : Array ℕ := #[0x23b22740fff,0x23ce868ea47,0x23cff8e93f7,0x23cffb85fff,0x23cffffffff,0x256a13b3c09,0x2744b76e61b,0x2779afe8a19,0x2806473dce7,0x28a2c8ffd03,0x28afb64983f,0x2ccb037742d,0x2d7c48effdf,0x2db6d48ae07,0x2db8750aa47,0x2db9dd2305b,0x2db9e921183,0x2db9fffffbf,0x2fbfe74860f,0x2fbff9d83ff,0x2fd068179ff,0x2fd07d701ff,0x2fd0f7fffbd,0x2fd0fff7fbd,0x2fd66cc4417,0x2fd67cc3bf7,0x2ffe6dffff3,0x2ffe7a002bf,0x2fffe7fffef,0x31da961ffff,0x345b5b9a3ff,0x345db817fff]
def primeAt41 : Array ℕ := #[0x358187b02df,0x367566c53ef,0x3676e3eaa3f,0x3688e577fff,0x368b87b6f7f,0x3cdefdfbf7f,0x3cdfe07d1c7,0x3cf7e183ffd,0x3cf7f4917ff,0x3ffce0013df,0x42d0c69ffff,0x42dce873fdf,0x43f7f491d83,0x44531fe7fff,0x4496fffff99,0x4588f83c307,0x4589bbdffff,0x462fd2d7047,0x462fd6f3d41,0x462fd73a03d,0x473e3f4dc43,0x479d03d03ff,0x479dc2fffff,0x48fd85c107f,0x48fd937101f,0x48fdda5d07f,0x48ffd697041,0x4e3efcbf3ff,0x501e2b774f1,0x51af188dfff,0x51b042fb85f,0x533f700b701]
def primeAt42 : Array ℕ := #[0x5b02675907f,0x5b197fdffff,0x5b73f4917ff,0x5f7d03fffff,0x5f7fce923ff,0x5f7fd03ffff,0x5f7fee1740f,0x5f7ff40ffff,0x5f9e02f7fff,0x5fa0d02f7ff,0x5fa3c6af741,0x5ffbcfc2001,0x5ffcf4005fb,0x65f4099c2ff,0x67c378ced4b,0x68b68776bcf,0x68b8246cadb,0x68bb6ba22ff,0x69436cbbd01,0x6d1181f1fff,0x6d170f6defd,0x7811b1c5fff,0x79ec2e800f7,0x79ede9235ff,0x7ffbf7fffb7,0x7fffe7fffff,0x85a18d3fffd,0x85b9d0e7fbd,0x85b9d0e7fff,0x87bee9db40f,0x8c5fade7a81,0x8eb6b7ff40f]
def primeAt43 : Array ℕ := #[0x91fb26e203d,0x91ffad2e081,0x9d129c90fcf,0x9d17b7b6b87,0x9d17f1fffff,0xa0191cf739f,0xa36084fffff,0xb5f41ff7fff,0xb631d2877ff,0xb6346a92f1f,0xbef9d83ffff,0xbf3c05efffd,0xbf41a05e7ff,0xbf5fffffe7f,0xbff9ecfffff,0xd16d0ecd7b7,0xd17065b081f,0xd170a0a2459,0xd176d48ffff,0xd1773ffffff,0xd1c165eb37f,0xd286c53e847,0xd9cee79f7cf,0xd9d59b14fbf,0xd9dba07ffdf,0xf023638bffd,0xf3d851c1fff,0xf3d860fff7f,0xf3dffffffff,0x10b73a1cfffd,0x118b24aa6947,0x118bf7ffffff]
def primeAt44 : Array ℕ := #[0x11d6d6ffe81d,0x11e74040ffff,0x11e743475237,0x11e7fdc2ffcf,0x123ffff7ffff,0x13a20c3af407,0x13a2f91c8807,0x13a2fe3fdfff,0x13a32dfe6fff,0x14082dffffff,0x146bec40fe7f,0x16be7e07d03f,0x16c659fdef7f,0x16c70efe007f,0x16dcf9febf7f,0x17e8ffffd02d,0x17fefefff7ff,0x17ffffffffff,0x19f091cd2fbf,0x1a2dadcb2017,0x1a2ee7fdffff,0x1a37f40ce7ff,0x1b3ac0ffffff,0x1b3b6a5b7521,0x1b45c3db7fff,0x1b45c3f40b7f,0x1d579227c2df,0x1e7b70389a51,0x1ffe70009fff,0x1ffe7a0047ff,0x1fffec0001ff,0x1fffef6f7fff]
def primeAt45 : Array ℕ := #[0x216e74359439,0x2184b811115f,0x21efba76d03f,0x22c472fbb01f,0x23ace907fd03,0x23adadffd03f,0x23ce8081fffd,0x23cfbfffffff,0x2744b87e9cdf,0x2753da1c09ff,0x2cd652b0ff7f,0x2d7ae564a8f3,0x2d7b84c8e07b,0x2d7c48ef7fff,0x2d7cfc0fffff,0x2fbfe81ffd03,0x2fd0f7ffffff,0x2fd1ffffffff,0x345b40bf824f,0x367581ffff7f,0x367581fffffd,0x3c08d8e27fff,0x3cf5f16385ff,0x3cf7eff7ffff,0x3cf7efff7fff,0x3ffde7ffffff,0x3ffdf000609f,0x3ffdf1c042c5,0x3fffd2e00635,0x3fffdfedffff,0x3ffff3ff7fff,0x42dcc5ae991f]
def primeAt46 : Array ℕ := #[0x458ac060007f,0x462fce5706d7,0x475b4e9edebf,0x4ad39620c01d,0x51adad5565c3,0x5b71245ffbff,0x5f9ecf13c5ff,0x5fa0fff7ffff,0x68bb6a47f40f,0x6ce8b51a3cff,0x6cedd03fffff,0x6d7cfff9ffff,0x79ec28e0fff7,0x79efc2fc0005,0x79efffff0c1f,0x79effffffff7,0x8b11cbeec07f,0x8c5fb7ffffff,0x8eb006b068f3,0x8eb22c29b83f,0x8eb6b740ffff,0x91fbfffedc07,0x9d17c8e44037,0xbef6ac83b20b,0xbf41a05b0001,0xbf43fffdffff,0xd9db33922fbf,0xda2303e1ffff,0xda2dbf38007f,0xeabc913b19f1,0xffffdfffffff,0x123eece007fff]
def primeAt47 : Array ℕ := #[0x146be32021827,0x1a2ecd7a92b6f,0x1a37f42f739ff,0x1ac17079ab059,0x1b44607c3fffd,0x1e7a91b005fff,0x231648e0d7fff,0x23ce8081fffdf,0x28d7c6404304d,0x2d7c48effdfff,0x2d8d1aa4bc7ff,0x2fd0dffffffff,0x2fd0f37b7ffff,0x347054106b407,0x368b6b8701fff,0x3ffdfbfffdb7f,0x3fffdefffdfff,0x4756c9729f57f,0x48fdda5d07fff,0x48fdf69741fff,0x4ad39620c01df,0x5995331229c07,0xfff7bffffdfff,0xa018cae21fffff,0xb632cfef7bf7ff,0x79efdfef0c20401,0x16be83fed282f801]
def primeAt (i : ℕ) : ℕ :=
  if i<768 then if i<384 then if i<192 then if i<96 then if i<32 then primeAt0[i%32]?.getD 1 else if i<64 then primeAt1[i%32]?.getD 1 else primeAt2[i%32]?.getD 1 else if i<128 then primeAt3[i%32]?.getD 1 else if i<160 then primeAt4[i%32]?.getD 1 else primeAt5[i%32]?.getD 1 else if i<288 then if i<224 then primeAt6[i%32]?.getD 1 else if i<256 then primeAt7[i%32]?.getD 1 else primeAt8[i%32]?.getD 1 else if i<320 then primeAt9[i%32]?.getD 1 else if i<352 then primeAt10[i%32]?.getD 1 else primeAt11[i%32]?.getD 1 else if i<576 then if i<480 then if i<416 then primeAt12[i%32]?.getD 1 else if i<448 then primeAt13[i%32]?.getD 1 else primeAt14[i%32]?.getD 1 else if i<512 then primeAt15[i%32]?.getD 1 else if i<544 then primeAt16[i%32]?.getD 1 else primeAt17[i%32]?.getD 1 else if i<672 then if i<608 then primeAt18[i%32]?.getD 1 else if i<640 then primeAt19[i%32]?.getD 1 else primeAt20[i%32]?.getD 1 else if i<704 then primeAt21[i%32]?.getD 1 else if i<736 then primeAt22[i%32]?.getD 1 else primeAt23[i%32]?.getD 1 else if i<1152 then if i<960 then if i<864 then if i<800 then primeAt24[i%32]?.getD 1 else if i<832 then primeAt25[i%32]?.getD 1 else primeAt26[i%32]?.getD 1 else if i<896 then primeAt27[i%32]?.getD 1 else if i<928 then primeAt28[i%32]?.getD 1 else primeAt29[i%32]?.getD 1 else if i<1056 then if i<992 then primeAt30[i%32]?.getD 1 else if i<1024 then primeAt31[i%32]?.getD 1 else primeAt32[i%32]?.getD 1 else if i<1088 then primeAt33[i%32]?.getD 1 else if i<1120 then primeAt34[i%32]?.getD 1 else primeAt35[i%32]?.getD 1 else if i<1344 then if i<1248 then if i<1184 then primeAt36[i%32]?.getD 1 else if i<1216 then primeAt37[i%32]?.getD 1 else primeAt38[i%32]?.getD 1 else if i<1280 then primeAt39[i%32]?.getD 1 else if i<1312 then primeAt40[i%32]?.getD 1 else primeAt41[i%32]?.getD 1 else if i<1440 then if i<1376 then primeAt42[i%32]?.getD 1 else if i<1408 then primeAt43[i%32]?.getD 1 else primeAt44[i%32]?.getD 1 else if i<1472 then primeAt45[i%32]?.getD 1 else if i<1504 then primeAt46[i%32]?.getD 1 else primeAt47[i%32]?.getD 1
def rowAt0 : Array RawRow := #[⟨1122,0,3,0x800c01001,0x901001c03005,0xab6ac71002⟩,⟨0xbf4,1,1,0x600a01001802,0xf01c0300580a,0x70c070180501003⟩,⟨0x1ffe,2,1,0xb00a01001802,0x1502804808810,0⟩,⟨0x3ffc,2,1,0xb01401001802,0x340640b81602a05009010,0⟩,⟨0x1ffe,2,1,0xc01601402003,0x1502804808810,0⟩,⟨0x3cf6,2,1,0xc01401802003,0x1902e0580a812,0⟩,⟨0x1ffe,2,1,0xc01602802003,0x1602a05009010,0x19a651935cd725c4df02c0a02408⟩,⟨0xbf5e,7,0,0xa80c01602802003,0x2103c0740c817,0⟩,⟨0x6d7e,7,1,0x1001802802003,0x2303c0740c817,0⟩,⟨0x2fd2814,7,0,0xa81001802802003,0x7f0fc1f23e07a8ee1d43a0738e61c43786e0d21862f4538a611c2343d0780e2194318620be1682704d0980fc1f03d0720d81a82103c0740c817,0⟩,⟨0x5fa0,7,1,0x1401802802003,0x1e03a0680c817,0x378d9360d70f43c0ec2a0a4160541403c0e0340c⟩,⟨0x23cfa,11,1,0xf01401802802003,0x3606a09412023,0⟩,⟨0x1fffe,11,1,0xd01701802802003,0x3004a09011820,0⟩,⟨0x1fffe,11,1,0x1a01802802003,0x3004a09011820,0⟩,⟨0x5fa1e,11,1,0xf01a01802802003,0x7c0f41c83806e0d81a83004a09011820,0x4410⟩,⟨0x3fffde,15,0,0xe41b83606a0800f00c,0x8d0ce1943184e,0⟩,⟨0x6b04bf6d6,15,0,0xf81c83706c0d41001e,0x644ac54728045e8b9159e73986a4ae13f2263a0738c91862cc5388e0ce1943184e,0x4c12⟩,⟨0x3cf7eff7fffe,17,0,0x22f2b84fc470650c60e41b81e,0xb3d56a6accc927145febb8,0⟩,⟨0x3ffff3ff7ffe,17,0,0x45c5709f88e0ca0e41b81e,0x5b89ab331febb8,0⟩,⟨0x23cfa,11,1,0xe81702802802003,0x3606a09412023,0⟩,⟨0x23cfa,11,1,0xf01d02802802003,0x3606a09412023,0⟩,⟨0x1fffe,11,1,0xe81a02e02802003,0x3004a09011820,0xa0270681906017⟩,⟨0x3ffde,22,1,0x1001d02e02802003,0x3d0780e41b035,0⟩,⟨0x17df380a,22,0,0x1182003a05c02003,0x2ec5c4ae13826e4d88991121a3f07a8ee1d0398670c31782cc550a611c1e0318620be1382684c07e0f41c835,0⟩,⟨0x5fa1e,22,0,0x1281d03405c05003,0x3f0720dc1b035,0⟩,⟨0x79ede,22,0,0x1282003a05c05003,0x3f0720dc1b035,0x982509023088210801f0701b⟩,⟨0x11e7d6,26,0,0xdc1b0350400740b803,0x650c61882704c,0⟩,⟨0x11626edfe,26,0,0xfc1b83606a0800e803,0x5069d921a2f45c7d0f69e73986e4d49762b84e0899111ea3b8740c91862f0598a714c238338650c61382684c,0x781d⟩,⟨0x247ff927ffe,28,0,0x226444648a70c613410003,0x4fb9e1106033c8,0⟩,⟨0x3fffdfedfffe,28,0,0x22f45c6a4888f51922cc3284d,0x5bab0b39220bda,0⟩,⟨0x1ffefc,26,0,0xe41b8350400740b80a,0x670c61882704c,0⟩,⟨0x11e7d7e,26,0,0xfc1c83706a0800e80a,0x1862cc470670c61382684c,0⟩]
def rowAt1 : Array RawRow := #[⟨0x1ffefc,26,0,0xe41b03504a0800e817,0x650c61882704c,0⟩,⟨0x23cfab8608,26,0,0xe41b83606a0800e817,0x1ffbfd7f8f69e93b875ce51bc3726bad3d94ae65c2b5969ab151ca0d17a2e45a79ce61a92b844c888e819230c598a711c1e0338650c61882704c,0⟩,⟨0x11e7d6,26,0,0x1c83706c0800e817,0x650c61882704c,0⟩,⟨0x1e7b7bf7e,26,0,0xfc1c83606a0941001d,0x562a3d4428346c8bd171e73986d8d495c226444740c316629c470650c61382684c,0⟩,⟨0x1e0109c0000,26,0,0xfc1c83706c0d41001d,0x2784e49b1356664c298124241457865091ffbfd7eef69dc3ae6f0dc9aeb29562a3941a2f3ce730d495c2263a0648b314e23833865,0⟩,⟨0xffffde,26,0,0x1f83906e0d81001d,0x16629c338650c61382684c,0⟩,⟨0x79ede,22,0,0x1802503a05c05003,0x3f0720dc1b035,0⟩,⟨0x68bb703fe,22,0,0x1202003a05c05004,0xd3da733a65cca18e2d65a6b0558ab0552a15422834ba95917a2e45a8610ba073ce730d79a934263cb115c2824b8899111f83a8740e31862fc598a711c1e03a8650c61882704d0980fc1b035,0⟩,⟨0x1fffe,11,1,0x1d03402802003,0x3004a09011820,0⟩,⟨0x2317e,11,1,0xf01d03402802003,0x3506009412023,0x3a0e4380c02f0b82d0b02b⟩,⟨0x5ffb6,42,1,0xf01d03402802003,0x4607a0e41c036,0⟩,⟨0x7fffe,42,1,0xd40f01d03402802003,0x9812c2384607a0e41c036,0⟩,⟨0x79ede,42,1,0x1801e03a02802003,0x4b08e0f41c836,0⟩,⟨0x247fffe,42,1,0xd41801e03a02802003,0x7a0ee1da3a8740e71cc37c680cd186304590a915029c530a013c2744d894120238458831001fc3986e0d01943185f0b61382604b08e0f41c836,0⟩,⟨0x6448de02,42,0,0x1181e03a06802003,0x41e839039f93e87ccf69cd3725d8ae94c26e49c8890d1f83d4770e719c30c550a61321c03185f0b013826046,0⟩,⟨0x4589bbde,42,0,0x1281e03a06805003,0x39a6ecdc9b635e5d8ae94c28249c888f91ea3b8750e719230c538a61321c0338650c61602704c08c0e41b836,0x370d8350d0330c831⟩,⟨0x28075ffffe,48,0,0x888e71320dc05003,0x80cef5dc3a768ed1972adc5a6a514722f,0⟩,⟨0x11e7ddc302,48,0,0x2642703604a0780e803,0x74edd94ba885068d9179f4,0⟩,⟨0x123f24f6c6,48,0,0x49c888e714e18c12803,0x750e5972adc5a6a5117a2e,0⟩,⟨0x2317fb79e6,48,0,0x770c91862640f00a,0x3796eeb794622f,0⟩,⟨0x11e7d7fffe,48,0,0x738a61321381b80a,0x375670a3945a2f,0⟩,⟨0x221cf54f05e,48,0,0x3d4738a70c61301281a,0x4a994502dd82b3,0⟩,⟨0x8f3ebfff7fe,48,0,0x15d2223e41b81e,0x3b85a6a3917a0e,0⟩,⟨0x2317fffe,42,0,0xd41281e03a06805003,0x3525d8ae94c28249c899111f23d4770ea1d039c618a6132238380630b013826046,0⟩,⟨0x1ffe7fe,42,0,0x1802503c07405003,0xc314c18c2704c,0⟩,⟨0xbf43cde,42,0,0x1201e03a06805004,0x14124e4447e0ea1ce38c618bf1321d4380630b013826046,0⟩,⟨0x2ffe6,11,1,0xc81702803005004,0x3706c0d412823,0⟩,⟨0x3cf7e,11,1,0xf01902803005004,0x3706c0d412823,0⟩,⟨0x2317e,11,1,0xd01902e03005004,0x3506009411820,0x358d52e8b92ccb22b8ad2b0450fc3e⟩,⟨0x5fa1e,61,1,0xd40d01902e03005004,0x3f07c0f01c036,0⟩,⟨0x14876e6,61,1,0x1001902e03005004,0x6a0d21a0334660ca190318628c316a2cc568a915029c4f09d1362684b08f11a224440831041e03986f0ca18c310600b615c2704d07e0f81e036,0x4410c4210440⟩,⟨0x7ffffffe,63,0,0x1bc2703f06c0800c804,0x2183985f8ae12e,0⟩]
def rowAt2 : Array RawRow := #[⟨0x68bb703e,63,0,0x3784d06c0800c804,0x1cc31e5f8ae12e,0⟩,⟨0x79efdffe,63,0,0x5388207c0800c804,0x2113985f8ae13f,0⟩,⟨0x7ffffffe,63,0,0x29c3c0630c00f810004,0x22e456730ae13f,0⟩,⟨0x17df380bfe,63,0,0x30c598a711a22026804,0x3d04968bcc7939,0⟩,⟨0x7fffe,61,1,0xd41001902e03005004,0x4d07e0f81e036,0x771b4511404c1244811c46⟩,⟨0xffffc,69,1,0xd41001902e03005004,0x620c016c2b84e,0⟩,⟨0xbf41fe,69,0,0xf01a82003203005004,0x8e11a2083184e,0⟩,⟨0x36be7e,69,1,0xfc1a82003203005004,0x11020c398630c016c2b84e,0⟩,⟨0x3d4431c,69,1,0x1341a82003203005004,0x2124007c0f41d037c6a8d41a4340668ca18a30c598ad1522a04d89611e2384688911020c398630c016c2b84e,0x12c4a⟩,⟨0x2317fffe,73,0,0xc61802683504003005004,0x3526a0c798a2e0588ae113,0⟩,⟨0x6947fbffe,73,0,0x166238468730c61340c804,0x25d45e8b8c797e,0⟩,⟨0x23fffaa,69,1,0xf81a82003205c05004,0x1d037c6a8d41a4340668ca190318618b51662b4548a81362684b08f11c224440830f01cc378630c41802d84e,0x4f1384d⟩,⟨0x1fffeff6,76,0,0x1101e03183e06a08005004,0x1622b84fc9c913,0⟩,⟨0x216e7439fef6,76,0,0x1662383c0630c00f805004,0x2d0d96b2b632bf574ae5576ae55aa8f4d69650c9c938a70cdb9772de5448d90b12a2242c81d005febda69cc8960ab04ba8bd1722b35e6a8b113f,0⟩,⟨0xffff7fffe,76,0,0x1a42cc3c0630b60f81a804,0x69cc89582a24ba8bd1722b3524fc898f8,0⟩,⟨0x3cf7eff7e,69,0,0xf81e03504006405004,0x582ac55122f456844f39d03986bcd51a93065f8b115c27e44c7c0e81a42cc47082,0⟩,⟨0xffffde,69,1,0xfc1f03504006405004,0xb315a2a45409b12c23c4708911020c3986f0c61802d84e,82⟩,⟨0x6d10a6f7e,81,1,0x9c0fc1f03504006405004,0xd7daf35267ecd59732c648c898ab0f614c21832fe5fabc5762e458eb0960aba562a955029c5209c93224c47c8bd15a28434849069fd3a8730d79aa326634c197e2f259cb115c2944fc9892b,0x1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053⟩,⟨0x2d8cb3fbde,82,0,0x2561381f03504006405004,0x401766eb9b6363,0⟩,⟨0x2d8cb3fbde,82,0,0x5741381f03504006405004,0x401766eb9b6363,0⟩,⟨0x85b9d0e7fbc,82,0,0x60c1381f03504006405004,0xaa552aa4546a794b696522a1734a6149d90b1de34c468890b20fc017c4ecdd736c,0⟩,⟨0x367566c53ee,82,0,0x3226108bce603f06a06405004,0x4c29051ddd736c,0⟩,⟨0x42dce873fc,82,0,0xac49584e07c06405004,0x42c849005d9b6c,0⟩,⟨0x6ceb03fffe,82,0,0x22f4564c42703f06a0800c804,0x469884fbdd7363,0⟩,⟨0x17fff3fffe,82,1,0x22f35e4fc2703f06a0800c804,0x3ba75ce75c9363,0⟩,⟨0x2fffe7fffe,82,1,0x32245e6bc2703f06a0800c804,0x3e4774eb9ceb63,0⟩,⟨0xa2bed9260e,82,0,0x35245e6bc9f84e06a0800c804,0x4778d2f8dd7363,0⟩,⟨0xa2bed9260e,82,0,0x3526448bcd784e06a0800c804,0x4778d2f8dd7363,0⟩,⟨0x6ceb03fffe,82,0,0xcb95d04e07c0800c804,0x46988d07dd9b63,0⟩,⟨0x367566c53ee,82,0,0x6448bd0d1cc09c0d40c804,0x4c28ef1d634bae,0⟩,⟨0x7ffbdffffe,82,0,0x5628bd1593109c0fc0c804,0x4778d310a123ef,0⟩,⟨0x36bcbc5c5e,82,1,0x5628bcd793f09c0fc0c804,0x42b848eedceb92,0⟩]
def rowAt3 : Array RawRow := #[⟨0x5f7ff40fffe,82,0,0x6a4ac5179af27e1380c804,0x5158ef1a6123e3,0⟩,⟨0x5f7ff40fffe,82,0,0x5c88bcc184e07e0f81a804,0x54698520a34c42,0⟩,⟨0x1e83c8b70b0,82,0,0x54a8bcd793f09c0fc1a804,0x4c29051a6213ae,0⟩,⟨0xbef9d83fffe,82,0,0x45e8acea1832b80fc1a804,0x546985209d739c,0⟩,⟨0x1fffec0001fe,82,0,0x5388bcae04e07e0f81a819,0x58998520a23442,0⟩,⟨0x4588e6007e,82,1,0x5828bcae04e07e0f81a819,0x8850d615c297c8ecdd739d,0⟩,⟨0x5fa0fff7fffe,82,0,0x6a4b051795c09c0f81a819,0x59f985119f1bb3,0⟩,⟨0xbfffe7fffe,82,1,0xb051595c09c0fc1a819,0x90d20a3dc658b310a1ac297c8f59d739d,0⟩,⟨0xbf3bd61f7fe,82,0,0x5828bd159d42fc0fc1a820,0x54a985209d739c,0⟩,⟨0x17fff3fffe,82,1,0x45e8ace617e2c41381f835,0x3d6788eb9ceb69,0⟩,⟨0xbfffe7fffe,82,1,0x5828bd159cc2fc1381f835,0x90d20a32c598850ae14be47aceb9ceb69,0⟩,⟨0x1a2ee7fdfffe,82,0,0xac517a2b3a85f8b103f,0x56da2b20a1239c,0⟩,⟨0xc896b95be,69,1,0x1341f03504006405004,0xe79ceb9270ae05be3746d8da5b3b636bed799fb2e658c9191315614bf97eaf15c8b1d60ab154aa814e2904e49ad2623e45e8ad1420d3fa730d79aa32663cc69832fc5e4b39622b85289f931,0x761d4741cc721c4701bc6e⟩,⟨0x42dce873fc,109,0,0x5f8a504d07c0d405004,0x441859005ec3ae,0⟩,⟨0xa0191cfb701e,109,0,0x834d795c09a0d40c804,0x5c8b756d6da5b0b2f63ebc577a8d48a61477883089ec3ae,0⟩,⟨0x367566c53ee,109,0,0x5208bd159af09a0d40c804,0x4c28ef105ec3ae,0⟩,⟨0x443b7a17ffe,109,1,0x6bcbf15c09a0f81a804,0xa3b46e8850fa0b3aa614b394b13e20c29,0⟩,⟨0x5f7fd03fffe,109,0,0x45e834e61af2fc1341a804,0x4c2883089ec3ae,0⟩,⟨0x1ffee40085ffe,109,0,0xc892622f3981341a80a,0x5e3bb36ead0cc2,0⟩,⟨0x1403239ee73c,109,0,0x8bce619331e5f81f00a,0x57eae359aaed09,0⟩,⟨0x1ffee40085ffe,109,0,0x19124c35e1341a820,0x5baa9530a20bae,0⟩,⟨0x10b73a1c86101fe,109,0,0xd799331e5f81f020,0x5f9be563638c1f,0⟩,⟨0x2ffff8,69,1,0xd81a82003205c06004,0xf0194318620c016c2b84e,0xab2a8a92a0a72709a2649825c962549424c921e878⟩,⟨0xd60b5ce,119,1,0x9c0d81a82003205c06004,0x2c057cae1532a452ca514425c4b093116226448849001ee3d0740ca190314618b315a2a04f08f11c23444883,121⟩,⟨0x7ffbbdc211e,120,0,0x570970e818623444817,0x557a412f1179e7,0⟩,⟨0x7ffbc000,119,1,0xca1381a82003205c06004,0x4267c4ed1d43986e0cf199326638c517e,0x9123c8e2348c22c8a2248821c86208812007f1f87d1f07b⟩,⟨0x16dcfd244,122,1,0xca1381a82003205c06004,0x54aa6d3fa644988f517a2d,0⟩,⟨0x1e7b0c1fe,122,0,0x3b41381a82003205c06004,0x2b14fe9b117a2d,0⟩,⟨0x3cf7ffffe,122,0,0x3a81941a82003205c06004,0x2d25629fd17a2d,0⟩,⟨0xd176d48fffe,122,0,0x3261942702003205c06004,0xad9546a4d48a8950a88d0b9a92f64ec9a9152023bc718d316e1ec3c7f4fe5ca3786e2d8da7b40646b493fa2f,0⟩,⟨0x1b5e6505e,122,1,0x3981942703503205c06004,0x580ab94da7f4c893117a2d,0⟩,⟨0x1e7b0c1ffe,122,0,0x3b47302703503205c06004,0x75cdc591ad24fe9b117a2d,0⟩]
def rowAt4 : Array RawRow := #[⟨0x79ec307ffe,122,0,0x3a87303283503205c06004,0x4778b71021ec3c7f4fe5d739c6f0dc5a03235a49fd17a2d,0⟩,⟨0x68b8246cada,122,1,0x2fc1942703504005c06004,0x153aa6d4aa93522a3544a8750a9fd37a614be97528a3b47289508a0d416824fe9fb3e6774ed9d737a67cca99330a5ecb396529e404748e11be34c5087b0c216c297f2f91eabc375ce75cdb93,0x8521083⟩,⟨0x138fb52747a3e,130,0,0x4c287ae74bf06509c0800b804,0x5dfba974ab9d51,0⟩,⟨0xffffdffffffe,130,0,0xf55d717e0ca13810004,0x5d4ba571ad8573,0⟩,⟨0x8c5fb7fffffe,130,1,0x234bf975c5f832820,0x5ccb5564ac257c,0⟩,⟨0x79efffffc,122,0,0x4267303284e06a06406004,0x340646aed3fa2f,0⟩,⟨0x8c5fb7ffe,122,0,0x6783284e06a08006004,0x371646ac53fa2f,0⟩,⟨0x3cf7ffffe,122,1,0x6e03284e06a08006004,0x610ba958aae5369fd3222f,0⟩,⟨0x79efffffc,122,0,0x768dc04e06a08006004,0x3235629fd3622f,0⟩,⟨0xffff7ffffe,122,0,0x750dc06506a08006004,0x97b0f61e4247f4eb9ce3786e2c8d58a7f,0⟩,⟨0xbfffe7fffe,122,1,0x730dc06509c0d406004,0x94f29a4cc958d319e1ec3c8610b615429821011fd3e47aef0dd739d726de1b8b4c66ac8d842ea55ca6d3fa64,0⟩,⟨0xffff7ffffe,122,0,0x31c194270350400640b804,0x49d9351de34c668b7102123ae728de1b1b4f680ac517a2d,0⟩,⟨0xbf3c05efc,122,0,0x6643284e06a0800b804,0x37869eac517a2d,0⟩,⟨0x8c5fb7ffe,122,0,0x7c4e606509c0d40c80c,0x371680c8d3fa2f,0⟩,⟨0x1b5e6505efe,122,1,0x6283284e06a0800c817,0x275cd49852e259cb296326a4ac7b8e91c237c5b8810c215c2a8530920d3e4776eb9ceb9b728e35bc36369ed019ab085e2b2958aa54c88f517a2d,144⟩,⟨0x1ffffffffffffffe,143,0,0x2383405628bcc504e,0x5fbbf177eb6d68,0⟩,⟨0x500c65711e,122,0,0x84cc506509c0d410019,0x3ae71ade1b1b40,0⟩,⟨0xf3dffffe,119,0,0xca16c1a82003205c06004,0x22f45a79ce61b83526a0c517e2e0570898e816629c4708d,0⟩,⟨0x8c5fb6,119,1,0x1941a82003205c06004,0x9d11e23846889,0⟩,⟨0x3fffdfe,119,0,0x1801b03504005c06004,0xe816623846888,0⟩,⟨0xbf41ffe,119,0,0x1943003504005c06004,0x27244c740b314e23846888,0⟩,⟨0x123f7ffe,119,0,0xc416c1b03504006406004,0x2e0570971131d02cc4708d,0⟩,⟨0x16be83fe,119,0,0xf016c1b03504006406004,0x17e2e057097113,0⟩,⟨0x6947ce,119,1,0x1881b03504006406004,0x9a11e23846889,0⟩,⟨0x8f3ffe,119,1,0x1e01b03504006406004,0x9e11e23846889,0⟩,⟨0x1fffef6,119,1,0x1943103504006406004,0x194314598ad15029c4e89a11e23846889,155⟩,⟨0xbeff9d83fe,154,0,0x2cc5388e11a22431004,0x3fd7f8f696b22f,0⟩,⟨0x5fffce7e,119,1,0x1e03283504006406004,0x808f39da3b2758ea9d33a4744e61cb38a708df1a9350668cc99331c628bf17a2f25d0b81672cc594af95c2a6528a212f24c45889912212418800e81943145a8b315a2a05389d11e23846889,0x298a5290a3288a12809f2789d⟩,⟨0x5f7cfb0be,156,0,0x5f8830e81661e006004,0x33d646ac13fa2f,0⟩,⟨0x5f7cfb0be,156,0,0x79cbf1061661e006004,0x33d646ac13fa2f,0⟩,⟨0x6ceb03fffe,156,0,0x6a44788d0f01940c804,0x45b6f0d39a02b0,0⟩,⟨0x2d7d07fd02,156,0,0x5c0830e81661e00c804,0x3da69ccf55822f,0⟩]
def rowAt5 : Array RawRow := #[⟨0x6ceb03fffe,156,0,0x79cb81061661e00c804,0x41e7b4d399eab0,0⟩,⟨0x1fffef7ffe,156,0,0x5f8b812f1662383c004,0x3da784d395822f,0⟩,⟨0x17df3ec2ffe,156,0,0x6a4bf10016629c3c004,0x4237b4ec5a72b0,0⟩,⟨0x17df3ec2ffe,156,0,0x72cbf11316629c3c004,0x3da69cd355822f,0⟩,⟨0x6947c8e7fe,156,0,0xc51651662383c019,0x4547faf69c6a2f,0⟩,⟨0x28d8213fffffe,156,0,0xb815c1d02b453878,0x5c8b8b59e0c22f,0⟩,⟨0x3fffdfe,119,0,0x1883003606a08006004,0xe816623846888,0⟩,⟨0x16be83fe,119,0,0x1e03003606a08006004,0x1702b84b8898b3,0⟩,⟨0xb6e7efe,119,0,0x1942b8350400640b804,0x1131d02cc5388e,0⟩,⟨0xb6e7efe,119,0,0x1882b83606a0800c804,0x12e2263a05988e,0⟩,⟨0x5f7cfb0be,119,0,0x1e02b83606a0800c804,0x654bfd58ab055e8bd0c1cc2fc570ad92e,0⟩,⟨0x7fffe,61,1,0xd41801902e03005004,0x4d07e0f81e036,0⟩,⟨0xbf43c,61,0,0x1181a03205c06004,0x4e09a1181f83e,0⟩,⟨0x3fffdfe,61,0,0xd41181a03205c06004,0xe819c30c5509911c2343c0700c61882c04e09a1181f83e,0x2c4af⟩,⟨0x3ffff3ff7ffe,174,0,0x11c18c2303f07c08c0c804,0x16e6dc5b6b6b6d2d8dafb5b6a6d2da4b2f64ec6588af55aeb2d5aaad51ea053aa2f3de79ce59c531a5448f9051de2c4558a9119febc1766e55bfb225349e52ea4445e8b915a273c6734bf13f,176⟩,⟨0x1ffffffffffffffe,175,0,0xb1156a72c8245e4fc47019,0x5fabef7ceeb5d1,0⟩,⟨0x79efdffe,174,0,0x11c1c03184d07c08c0c804,0x2273c663cbf13f,0⟩,⟨0x79efdfe,61,0,0x1802303205c06004,0x202338618aa11a1e03186209c1341f83e,0⟩,⟨0x3fffde,61,0,0xd41802303205c06004,0x8d0f018c3104e,0x2dcb62d4b4⟩,⟨0x1e7b0c1ffe,179,0,0xc60d41802303205c06004,0x1f6bd3782eb9c6b7f6fcde9b8b646aacf191b185a4a693fa794ca9752222f45c8b513a1f3f279cf19d83706a4d418a2fc5c0899011d03385508e,0⟩,⟨0x3688c0f86,179,0,0xc41381a83004606406004,0x5aca693fa794ca91117a2743e7e4f39e33526a0c517e2e044c808e819c30c5508e,0⟩,⟨0x1fffeff6,179,0,0x11a18c1a8300460640b804,0x17e226404670aa,0⟩,⟨0x123f7ffe,179,0,0x11a1882703506008c0c804,0x113202338618aa,184⟩,⟨0x6d114b683f076,183,0,0x30c5508d0c40d418019,0xbed7d6fa5f0bd97aef2de0bbd772eb5c4b375aaacd549a730a5fc9892f099fe3ae6fcd919e3185ac8bd0f9f9,0⟩,⟨0x17e87e,61,0,0x1281a03205c0600a,0xce194318620b01382684607e0f81b836,0⟩,⟨0x7ffbc,61,0,0xd41281a03205c0600a,0x4607e0f81b836,0xd2344d0338cd330ca324c7300bf2f8bd2f0bb⟩,⟨0x3cf7fe,186,0,0x1181f83706a0640600a,0x670c61602704d,0⟩,⟨0x1ffefc,186,0,0x1181f03706a0640b80a,0x670c61882c04e,0⟩,⟨0x3fffde,186,0,0xfc1f03706a0680c80a,0x700ce18c2704d,0⟩,⟨0x23cfab8608,186,0,0x1181f83e06e0d40c80a,0x2044017faf39dc3b375ce55c437c6f2d1197322544a3917a2e456838f39cd35e6a8d49832fc5749f9131f03a0690c9186264470670c61602704d,0⟩,⟨0x17e87e,186,0,0xdc1b0350340640b80c,0x670ca18c3104e,0⟩,⟨0xffff7fffe,186,0,0x1181b83606a0640b80c,0x1cab88704de1b8b70692d11a03235c2b596928e4fe8bd1722d41c79ce69b83526a0bf1702ba44c740c918629c4c88e11a1e0338650c61882c04e,0x318c5310c3308c1⟩]
def rowAt6 : Array RawRow := #[⟨0xa018cae23dfe,192,0,0x22f226264338650c61880c80c,0xbad74ae85cfb9b6eebed7bac956aacd299f73ea6a4bf97b26a4545e8b71561ebfc,0⟩,⟨0x8c5fb7fffffe,192,0,0x45c44c4c8670ca1880c80c,0x5d0b9b6febed7bac95667dcd497f2f64d48a8bd16e1ebfc,0⟩,⟨0x2fd0f37b7fffe,192,0,0x3785ac8bd071a82fc19c31835,0x5ceab530a60bae,0⟩,⟨0x462fdbfff7ffe,192,0,0x6f0b591720e3505f833835,0x5edb9d6fe613ae,0⟩,⟨0x462fce5706d6,192,0,0x41c79cbf17014e1e031837,0x5a0ab524e28bb8,0⟩,⟨0x2fd0f37b7fffe,192,0,0x22f45c838bf1701d029c3c037,0x5e9bc9786dfbb8,0⟩,⟨0x51af87f50,186,0,0xfc1b83606a0680c80c,0x680c8d8a2b3564a393fa5e45e8b9079e73cc724d49a82fc5c0939131d0324618a711c234380670ca18c2704d,200⟩,⟨0x13a2f6d30760,199,0,0x3525c0618a70ce1340d019,0x575a493da2f441,0⟩,⟨0x3cf7fe,186,0,0x1181f83606a0940c80c,0x650c61602704d,0⟩,⟨0x1fffef7ffe,186,0,0x1181f83706c0d40c80c,0x1fd3ce770eb9d6b95710e09be3786e2d25a2340646a393fa2f45c838f39e639a6a4d417e2e0574898e819230c5389911c234338650c61602704d,203⟩,⟨0x1ffef7ffffffe,202,0,0xde1b891313219c1f819,0x583a053ee4145e,0⟩,⟨0x247ddc06,186,0,0xf81b83606a0680c817,0x1a92fc4fc939131d0324618a711c1e0380670ca18c3104e,0⟩,⟨0x1ffefc,186,0,0x1181f03606a0940c817,0x650c61882c04e,0⟩,⟨0x23cfab8608,186,0,0x1181f03706c0d40c817,0x1febfc79cee1d9bae72ae21c1378688d01912e15aca3917a2e45a8ad071e739a6e0d497e2ba4fc898e819230c5389911c1e0338650c61882c04e,207⟩,⟨0x48fdf69741ffe,206,0,0x3fc75cc89179cd19230c1b019,0x5eebaf75ac3d80,0⟩,⟨0x3fffde,186,0,0xfc1f03606a0940d019,0x700ca18c2704d,0⟩,⟨0x5fa1ffe,186,0,0xfc1f03706c0d40d019,0x2263a0648a711c1c033865,0⟩,⟨0xffffde,186,0,0x1181f83e06c0d412819,0x14e264470650c61602704d,0x350d3⟩,⟨0x146bec40fe,210,0,0xca1602704d07c0d412819,0x3b9766eb9be37868ad019832251e8bd159b63525f89f913,0⟩,⟨0x110ec009e4302,210,0,0x14e2383184d08c0f812819,0xbad71ee15c0b7f6eadcdb7b636a2c5d5aa7545e72c558a911a20c1782d02e01bfd79eecdcab7c68a8bd1722b,0⟩,⟨0x79efffffc,61,0,0x1802503205c0600a,0xdc1b235868ad11a1340674c8d913185c2b5d6b2d2544a3d472894fe8bd1722b43e798ef9bb3706d8d79aa35060cbf1732e04fc808f81a4324618a711a1e0338650c61882704d07e0f81b836,0⟩,⟨0x4cf900e7e,61,0,0xd41802503205c0600a,0xcc197323644c6170ad75acb495128f51ca253fa2f45c8b515a1f3ce798ef9bb3706d8d79aa3526a0c197e2e65c09f9132023e0740d219230c5388e11a1e0338650c61882704d07e0f81b836,0⟩,⟨0x2317e,11,1,0x1a03203005004,0x3506009411820,0⟩,⟨0x2ffe6,11,1,0xe81902e05005004,0x3706c0d412823,0⟩,⟨0x6947ffe,11,1,0xf01d03205005004,0x4c09792e25846c8d11922a44c8911120c3f07c0f71e83c0768ea1d039c6f8d51a8348680cd1862d0590ad1522a05389e13a26c4b08e112220418800f61cc328630c016c2c84e09811c1b035,0x374dc36cda⟩,⟨0xb5f123fe,217,0,0x39c4f03503a0640a004,0x22f3de7b0bf158,0⟩,⟨0x17e8ffffc,217,0,0x44c7389e03a0640a004,0x4be959179ef3d86a4bf158,0⟩,⟨0x1b4504b7e,217,0,0x7e0e713c0d40c814,0x2b54be8bd0397e,0⟩,⟨0x17e8ffdfe,217,0,0x898b415a0d80f01d,0x28345e708d4953,0⟩,⟨0x2317e,11,1,0x1d03406405004,0x3506009411820,0⟩,⟨0x5fa0,7,0,0xa81401802802003,0x1e03a0680c817,0x5c1665954a5250541103384e0⟩,⟨0x7fffe,223,0,0x5c0a81401802802003,0x9a0fc1f03d0720d81a821,0⟩]
def rowAt7 : Array RawRow := #[⟨0x7fffe,223,0,0x780a81401802802003,0x3e07a0e41b035,0x40901400ff3f8fd3d8f43cce438ce2⟩,⟨0x3fffde,225,0,0x7c0d40f01502802802003,0x710c617c2c84e,0⟩,⟨0x8c5fb6,225,0,0x6c0d40f01502803002003,0x11c234388650c617c2c84e,0⟩,⟨0x17fefe,225,0,0x7c0d81a81e02a05002003,0x650c617c2c84e,0xf23c4f03bcee3b4ec3ace7398e5⟩,⟨0x1fffef6,228,0,0x6307c0d81a81e02a05002003,0xe71b82d047071,0⟩,⟨0x17feffe,228,0,0x6509c0f81a81e02a05002003,0xc316829c47071,0⟩,⟨0x1ffe7fe,228,0,0x650c60f81a81e02a05002003,0xdc16829c47071,0xea3a4e8⟩,⟨0x91f927e,231,0,0x710ca18c1f03503c05002003,0x13f2264347a8e7,0⟩,⟨0xbf47fffe7e,231,0,0xa70e218c1f03503c05002003,0x12924b4889031ea3c4738d91822fc5c8ad14e1fc15828fedee3c877aed1d738e70ccd998b22636c65823005cab2d5aa945009d52fa5d4b28bd1722b3e67bcdc9a93405a8a613f2264347a8e7,0⟩,⟨0x28d78a914a,231,0,0xb40e21943183e06a07802003,0x7f6ef5d73866f0d999b322636c1176ae5596ad14a2804ea97517a2e4567ccdc9a93405a8a613f2264347a8e7,0⟩,⟨0x1fffef6,228,0,0x5909c0f81b03503c05402003,0xe71b830c47071,0⟩,⟨0xd9dbfffe,228,0,0x630b20f81b03503c05402003,0x4c497517a2e4568890c1f33ce704dc9a92985249f92e25444c868f51d039c6e08e,0⟩,⟨0x479d03f7e,228,0,0x650b21381f03503c05402003,0x644c1576ae5572a5d4b2945009d53122f456888fa1f33ce704d494c2924fc9511321a3d4740e71b830c5388e,0⟩,⟨0x1ffe7fe,228,0,0xbe1381f03606a0780a814,0xdc1862d047071,0⟩,⟨0x3fffdfe,228,0,0xc617c1f03606a0780a814,0xe81ce3705a08e,0⟩,⟨0x5ffbffe,228,0,0xca17c2703e06a0780a814,0x2263a0738dc1862d05388e,0⟩,⟨0x6cedf7e,228,0,0xbe1642703e06c0d40f015,0x12a22639c6e0c3,0⟩,⟨0x1fffef6,228,0,0x1942f85907c0d40f015,0xe71b829c47071,0⟩,⟨0x17fefe,225,0,0xf81b01e02a05002003,0x650c617c2c84e,0⟩,⟨0xbf47fe,225,0,0x7c0e41a81e02a05005004,0x8e0e218c2c84e,245⟩,⟨0x1a2ee7fdfffe,244,0,0x710c61641f03906a07805004,0x1652c8d8eb1960abfd7eaf35d2aed5cab554aa3d46a594aa8fd079f738a6fccc9853065248d90b1e62243f8690b2074017f6eb9bbb6165cc89822c15009a92ea2f45c8acd79aa3525889f913,0⟩,⟨0x8c5fb6,225,0,0x720d81a81e02a05006004,0x8e11a1c432859,0xfc3e8f93e0f7⟩,⟨0xf3dfffe,246,0,0xe21941c83503c05006004,0x11322039c5a0a7,0⟩,⟨0x3fffdede,246,0,0x11c1c43283903c05006004,0x3ca6a0c51702203a0738b4,0⟩,⟨0x5ffbffe,246,0,0x11c2343283903c0540a004,0xe81ce3705a0a7,0⟩,⟨0x7ffffffe,246,0,0x11a1c43283906a0780a004,0x1ef35244c738b4,251⟩,⟨0x458ac060007fe,250,0,0x168234388650720d40f004,0x2f45e7bcd78aeeddbbb1756e9dd2b9772ae4dc1b676c2d65a7b3b646c1579aed5cea352a9f137e6accc9851e61fbfb7f0eb9bc361608ad14022f,0⟩,⟨0xd176e05fffe,246,0,0x11c2342c83906c0780a804,0x2b8563aa7542a5d45a6d48289cf89e93a2704cc95d2a23cc768e51ba24c3485cff5fc3ec7d4d85abb2f634c3982a2f43079ca492e2543a0738dc,0⟩,⟨0x3cf7fe,225,0,0xe41b01e02a05006004,0x710ca18c2c84e,0⟩,⟨0x8c5fb6,225,0,0xf81c83603c0540a004,0x710ca18c2c84e,0⟩,⟨0xbf47fe,225,0,0xf81e83503c0540a00a,0x8e0e218c2c84e,0⟩,⟨0x146bc0243e,225,0,0xf41b03503c0540a00c,0xeb9d63ab734e41c7b876f0dc5b7b62694cc998b2361cc15823005f8b8d5cab5568ab54027f4c497d17a2e41079cf29de3526a0b813625444c880e81ce370618b414e238468710ca18c2c84e,0⟩]
def rowAt8 : Array RawRow := #[⟨0x19f1402221e,225,0,0xf81e83606a0780a814,0x274ce89852e6574ac9291ba3644987f0d9fdbec7b8f35d739a71ce1db1332644c3982b005c6ae55aa804c497d2ca2f456778d493f26c4a8898e7,0⟩,⟨0x8c5fb6,225,0,0x1f03d06c0780a814,0x710ca18c2c84e,0⟩,⟨0x3676ffe,223,0,0x680b81501802802003,0x1f23d46e0c311a1e0388700c61882f84e,0⟩,⟨0x5fa1e,223,0,0xd01501802802003,0x7c0f41c83606a0c010820,0⟩,⟨0x79ede,223,0,0x740b81502802802003,0x3f07a0e41b035,0x14851d46515425053f4ed3a4e1374c12f4b92d4290941d06⟩,⟨0xffffc,261,0,0x6a0740b81502802802003,0x620be1642704c,0⟩,⟨0x2d7c48e,261,0,0x7e0d40e81502802802003,0xf91ea3b8750e81b830c5a0a611c1c43185f0b21382684c,264⟩,⟨0x462fdce7e,263,0,0x1681c43185f09a1301a80a,0x608b4d5a2844d48bd171af3524dc89911,0⟩,⟨0xffffc,261,0,0xfc0e81502802802003,0x5f0b21382684c,0⟩,⟨0xffffc,261,0,0x6c0d40e81702a05002003,0x620be1642704c,0x12c4ad2a4a52849d264952448d224851f4791d4711b46919461174450d4310b⟩,⟨0x8c5fb6,266,0,0x4e06c0d40e81702a05002003,0xa611c1c432863,0⟩,⟨0x17feffe,266,0,0x980d81a81702a05002003,0xb414e23838865,0⟩,⟨0x1fffef6,266,0,0x4e0980d81a81702a05002003,0x1b830c5a0a711c1c432863,0x11043d0e⟩,⟨0x17e840b6,269,0,0x710ca1382603502e05002003,0x16a226444868f5,0⟩,⟨0x7c3f77db7e,269,0,0xc30e21942603502e05002003,0x23f47a8f11b235c648b915a26c4082b052033dc7b6eb9d2b866f0d8198b1b632c1176adc5a6b2d5aaa94ea97d17a2d3de6a4d01902d444c8890d,0⟩,⟨0x2ffdfdffe,269,0,0xb40e21942704c06a05c02003,0x5daad154a974ea8bd169f4,0⟩,⟨0x247ff926,266,0,0x6209c0d81a81d02a05002003,0x352680bb16a2b05249712a2264347e0f51dc3a06e0c316829c5308e0f01c432863,0x1164551444d12⟩,⟨0xd9dbfffe,273,0,0x12a1682383c0650c607402003,0x25d4ac8bd171b9,0⟩,⟨0xbf47fffe,273,0,0x1f83a06e0780ca18c0a003,0x22f45c81cf39b9,0⟩,⟨0x475b5bffa07c,273,0,0xf51d03703c0650c60740a004,0x2e1dbfb7b6cad35a3b41672cd590b0b606b9d60abd56aac547a8b4da9ad139c738a70cac877075ffbdc7b2de1a72b556097d2ea5645e8b8f79e7,0⟩,⟨0x473e3f4dc42,273,0,0x1dc3a06e0780ca18c0a004,0xa633fe71ce29c33125a4ac88ef71ecb7869cb796eab5560a312fa5d45e8b8f79ed,0⟩,⟨0x216ddf7a86,273,0,0x21a2d0470780ca18c0e815,0x3fd6f0ad117a2e,0⟩,⟨0x8c5fb6,266,0,0xc40d81a81d02a05002003,0xa611c1e038865,0⟩,⟨0x1ffefdfffe,266,0,0x6209c1301b03502a05002003,0xfb1f53dc7b2eb9d539a70cdf5b43666aed39a1b3265ec65873055c6b716b2d3572ad55a2b0552a5d4b2954ea9892fa2f444860fa1ef3ce704d494925c4a88991121a3d4740dc1862d047078,0⟩,⟨0x5ffbffe,266,0,0xc41301b03502a05002003,0x226444868f51d03705a0a711c1e038865,0⟩,⟨0x67c386636,266,0,0x5909c0d81a81d02e05402003,0xd0d97b2d636c3982b04602bb56f2dd596afd5ca9752ca3145a834ea9892ea5645e8b916a2243081cfa1ed3ce704dc9a93405d8b514925c4a88990d1f83d4770e81b830c538a611c1c432863,0⟩,⟨0x5ffbffefde,266,0,0x5909c1301b03502e05402003,0x11a6344608bb15a2043e86f0ba0940d80cff5f63ea75cea9d2b9a70cda1b0357686cbd87305602b7169ab9552a5d4b2754c48bd16a224307d0f39c13525249712a226444868f51d03706188e,0⟩,⟨0x1fffef6,266,0,0xb21301b03502e05402003,0xdc14e23838865,0⟩,⟨0x17df3ec2e,266,0,0x620b21381b03503a05402003,0x14ba9652aa3145a834ea9892ea5645e8b91121840e7d0f69e73826e4d49a02ec5a8a492e25444c868fc1ea3b8740dc18629c5308e0f01c432863,0⟩,⟨0x8c5fb6,266,0,0xc41641b03503a05402003,0xa611c1e038865,0⟩,⟨0x22c4d966c,266,0,0xc41642603606a05402003,0x5acb4d65ab9560aa54b2954ea98917a2243079ce09a93405a8a492e25444c8890d1ea3a06e0a711c1e038865,288⟩,⟨0x1fffef6f7ffe,287,0,0xb4d179e738229c31059,0x559a7d2fe2ebfc,0⟩]
def rowAt9 : Array RawRow := #[⟨0xbff7a0026,266,0,0xbe1381b03503a05c0a814,0x6f0cc998b0e60ac1171ab956aad141a624be8bd1722d3ce6a4c815826e4a8898e81b830c5a0a711c1c432863,0⟩,⟨0x7ffbc000,266,0,0xbe1382603606a05c0a814,0x3ce6a4c813725444c888e81b830c5a08e,0⟩,⟨0x17feffe,266,0,0x17c2603606a05c0a814,0xb414e23838865,0⟩,⟨0x2fd1e757b6,266,0,0xc417c2703606a0740a814,0x212bff7faff1f63dc7b2eb9d339a6f0cc998b0e60ac1171ad6572ad55a2834c497d17a2e3ce6a4ac13725444c740dc1862d05388e0f01c432863,0⟩,⟨0xbf47fe,266,0,0x1882f83606a0740a814,0xa711c1e038865,0⟩,⟨0x17e8ffdfe,266,0,0x1882f84c06c0d40a814,0x2624be8bcf39a926e4a8899111d03705a0a711c1e038865,0⟩,⟨0xbff7a0026,266,0,0xbe1642703606a0740b815,0x6f0c3982b04602ae541a6245e8b9169e73524dc951131d0370618a711c1c432863,0⟩,⟨0x1fffef6,266,0,0x17c2c83606a0740b815,0xdc14e23838865,0⟩,⟨0x5ffbffe,266,0,0x17c2c84c06c0d40b815,0x226444740dc14e23838865,0⟩,⟨0x17fef4004,266,0,0xc417c2c84e06c0d40e815,0x506989179e73524dc951131d03706188e,0⟩,⟨0x17feffe,266,0,0x1882f85906c0d40e815,0xa711c1e038865,0⟩,⟨0x1fffeff6,266,0,0x1882f8590980d81a815,0x13725444c888dc,0⟩,⟨0x1ffefc,261,0,0xd80e81702a05002003,0xe2194318620be1642704c,0⟩,⟨0x28d78c46,261,0,0x7e0d81a81d02a05002003,0x352680bb16a2b05249b92e25444c868fc1ea3b8740dc16829c5308e0e21942f859,0⟩,⟨0x11626ede,261,0,0xfc1b01d02a05002003,0x2d4560a493725c4a88890d1f83d4770dc1862d0538a60e21943185f0b21382684c,0⟩,⟨0x3fffdede,261,0,0x720d40e81702a05005004,0x35e6a4c81622b0524a092a2264447e0ea1d0370618b411c1e0388630c41642704c,0x4d9354d1334c931⟩,⟨0x8c5fede78,304,0,0x1111d030c5a07807205405004,0x6c2d398d2d3568ac1179e7,0⟩,⟨0x48ffd697040,304,0,0x1af2223a0618b40f00e40a804,0xa6b45270ccc9411e5b0b4e634b4d5a2b0,0⟩,⟨0x2ffdfdffe,304,0,0x2263f0388630c41641c80a,0x2d64d48bd17207,0⟩,⟨0x1ffef800304,304,0,0x3523f0388630c41641c80a,0x9992fe46c347f8f45822d64d48bd17207,0⟩,⟨0x5ffbffefde,304,0,0x2c44a8740c31681e026039,0x305582ad1179e7,0⟩,⟨0x5af891dfffffe,304,0,0x35e44c7e0710c61882c839,0xbe17bef55bfb776bac8d61ab55669cd0d9f73ea664bf868ff1e8b045ac8bd17207,0⟩,⟨0x17fefe,261,0,0xe40e81702a05005004,0x630c41642704c,0⟩,⟨0x1e7a84851e,261,0,0x7e0e41a81d02a05005004,0xfc9ee3d87a8f45d739a6f2d859933165ecb99431a60ac1171ac1572ad55a29850a9a93125f4ba95917a2e40e7bcf39af35263cb1158292504951131f83a8740dc1862d0470710c61642704d,313⟩,⟨0x48fd85c107e,312,0,0x81cd79130e21641f839,0x4fb9992be41434,0⟩,⟨0x17fefe,261,0,0xfc1c81d02a05005004,0x630b21382684c,0⟩,⟨0xb635b9c,261,0,0xe41b01d02e0540a004,0x14925c4a8888fc1b830c5a0a70f01c4328630c41642704c,0x13e4f53c⟩,⟨0x1e7b7bf7e,315,0,0x222370618a70f00e40a004,0x2b556097d179ef,0⟩,⟨0x14039cf6046,315,0,0xf0194318590720740a804,0x4cc8f30ee1a42083affdea3786c2d398d2b04ba95917a2e,0⟩,⟨0x17df3ec2ffe,315,0,0x1b82d05387809c1301c804,0x4cc8f31a5b0b4e,0⟩,⟨0x17df380a,261,0,0xfc1c83603a0540a004,0x1582924b8951111f8370618b414e1c4328630b21382684c,320⟩,⟨0x5f7ff40fffe,319,0,0x1681c42703f0720d80e804,0x538a6940277ccc95f20a3cc728d310a1741d7eefa9b0b57,0⟩]
def rowAt10 : Array RawRow := #[⟨0x7ffbc000,261,0,0xf41a81d02e0540a00a,0x3ce778d79a9320560a093625444c888ea1d0370618b411c1e0388630c41642704c,0⟩,⟨0x6ceddfffe,261,0,0xfc1e83503a0540a00a,0x19933165cca18f305608b8d69acf572ad55a2855089a93125f45e8b8f39de35e6a4ac14126c4a8899111d43a06e0c3168238388630b21382684c,0x51143⟩,⟨0x2d8d6aa88c,322,0,0x22f26c3a0618710b20fc0e80a,0x408800fddea379,0⟩,⟨0x462ff6f3cde,322,0,0x30445e4d8740c30b20fc0e80a,0x90920a26420811001fbbd4,0⟩,⟨0x17fefe,261,0,0x1f83d03a0540a00a,0x630b21382684c,0⟩,⟨0x17fef4004,261,0,0xf41b03503a05c0a814,0x56aad141a624be8bd169e73bc6a4c815826c4a8898e81b82d05388e0f01c432862,0⟩,⟨0x3676eff6,261,0,0x1e83603a05c0a814,0x1902b04d8951111b830c5a0a70f01c4328630c41642704c,0⟩,⟨0x2ffdfdffe,261,0,0x1f83d06c0740a814,0x5c6b4d5aab450697d17a2e3bc5609b12a222370618b414e1c4328630b21382684c,0⟩,⟨0x79ede,223,0,0xe81502802802003,0x3d0720d81a821,0⟩,⟨0x247fe,223,0,0xe81a02a02802003,0x3606a0c010820,0x16458d5a56553549515394d5314b⟩,⟨0xffffc,330,0,0x1001d02a02802003,0x5f09c1301e839,0⟩,⟨0x247fffe,330,0,0xd41001d02a02802003,0xee1d43a0730dc1862f0598a611c1c43185f09c1301e839,0⟩,⟨0xffffc,330,0,0x1081d03402802003,0xbe1682c04e0981181e839,0⟩,⟨0xd9dbfffe,330,0,0xd41081d03402802003,0x9792ea5649e8bd1721942083d07207406804fa1ed3ce778e69b935e6a4cf9762e2588ae94126e4d8939132224347e0f91ea3b8750e81cc30c5e8a6132238380630be1682c04e0981181e839,0x5414f⟩,⟨0x1a2ee7fdfffe,334,0,0x45e840f396209c1301c81a,0x56999928960ab3,0⟩,⟨0x17febdfffffe,334,0,0x45e83cf39620b413826039,0x50e9992c1f0ac1,0⟩,⟨0xf87ea66,330,0,0x1802103a02802003,0x2c45049b936222438869011f83e47a8ee1d4398618bd14c18c2f85a09c1301e839,0⟩,⟨0x6d147edfe,330,0,0xd41802103a02802003,0xd95ab33b672ce1973285bcb7560abf52ea594628b50a9dd3aa5d4ac8bd1722042081d009f43da79cdc9af35267cbb1622824dc8990e21a4047e0f91ea3b8750e81862f45308e0c617c2d04e,0⟩,⟨0x68bb703e,330,0,0xd81a82003a05402003,0x1039f43da79cef1cc3826e4d49a02ec5c4b515c2924e09b93625c4a88991121a3f07a8ee1d03986e0c31782cc538a611c1c4328630be1382603d,0x15855d5655554⟩,⟨0x9d1293b55b6,339,0,0x2b84444706509c05402003,0xa9f52291d0a9af336544a093f25a34c5687d019feb786d0bb56e2d352e9d517a22,0⟩,⟨0x22c4d966c,339,0,0x3984444706509c05402003,0x2d352e9d517a22,0⟩,⟨0xdaf6dfdb6,339,0,0x25430c598a70980d402003,0x305592aa53aa2f,0⟩,⟨0x22c4d966de,339,0,0x2264446e0b314e13802003,0x7b4f216e2d3592a5d3aa2f,0⟩,⟨0x479d03d03fe,339,0,0x7d0899111b82cc53804,0x4fb9c92d6503da,0⟩,⟨0x7ffffffe,330,0,0x1b02003a05402003,0x11722243081d019f43da778e61c1372680bb1712d4570a493826e4d89712a2224347e0f51dc3986e0c31782cc538a60e21943185f09c1301e839,0⟩,⟨0x123ff68dc,330,0,0xd81a82103a06802003,0xa3145a834ee9d52f25d4ac8bd1721842083d072074027d0f69e73bc734dc9a933e5d8b895d26e4d897127226444868fc1ea3b8740e61862f4538a6132238380650c617c2d05809c1302303d,0x589615815f5795d5715b⟩,⟨0x345db81ffc,346,0,0x45e8b8888bd11c0d80d004,0x3fd7d4d5d69ab3,0⟩,⟨0x462fd2d704,346,0,0x45e83c888bd11c18c1b004,0x42e7fafa9abad3,0⟩,⟨0x68bb703ffe,346,0,0x8b90791117a2381b004,0x42e7fafa9abad3,0⟩,⟨0x17e87ffbfde,346,0,0x45e79c938c317a19426004,0x4c776ae59bc2a9,0⟩,⟨0x5fa1ffffffffe,346,0,0x8bd0c11117a2383181a,0x5f1ab4ff569ab3,0⟩,⟨0x5fa1ffffffffe,346,0,0x1172182222f44701a,0x5f1b7eff569ab3,0⟩]
def rowAt11 : Array RawRow := #[⟨0x34a12a2136,346,0,0x4705f0b00d81081d,0x428843031feb59,0⟩,⟨0x17e87fffbfffde,346,0,0x10c20f2222f447063,0x5f1bb5569fead3,0⟩,⟨0x7fffe7fe,330,0,0x1b02103a06802003,0x10c21041e83903a034027d0f69de39a6e4cf9762e25749b93625c49c8890d1f83d4770e61862f4538a61321c0328630be1682c04e0981181e839,0⟩,⟨0xdaf496,330,0,0x1b03004207402003,0x14e298328630be1682704c,0⟩,⟨0xbf47e,223,0,0xc81502803005004,0x4e07c0d81a821,0⟩,⟨0x16dc0b2c0,223,0,0xd01902a03005004,0xa893fa6a4c49792ea2f45c8ad0fa1943083d071e73be734e49af3546a4d418a3065f8b81622ba5249f92e25449c899011f03a06e0d218629c4c88e11a1c4380650c61602704607c0d81a830,0x16f5b96d5b16b5a9695a167⟩,⟨0x1a2edc0ffe,358,0,0x22f3525f8938dc0c60d806004,0x3b572cdc5abb23,0⟩,⟨0x1a2edc0ffe,358,0,0x45c6a4bf1271b80d806004,0x3b572cdc5abb23,0⟩,⟨0x367566c53ee,358,0,0x3503705384e06a0680c804,0x4c28ef1a5d72b3,0⟩,⟨0x1fffeff7ffe,358,0,0x35049c898dc0c60d80c804,0x98f2323bc728ab12e173ea,0⟩,⟨0x2d7d07fd02,358,0,0x3525c0938dc0c60d80c804,0x3ea76ae59c1357,0⟩,⟨0x8eb3bbe81f6,358,0,0x27f45e6a4bf1271b818c1b004,0x55aaa74da995189cd31e464728970f2173fa7d4ed5cb357,0⟩,⟨0x11d6777d03e,358,0,0x4fe8b8d497e24e3701b004,0x8e50f2173fa7d4ed5cb357,0⟩,⟨0x2fd0fff7fbc,358,0,0x3526a0bf12a24e29c27004,0x4e698f1a5dab96,0⟩,⟨0x8f6d05805de,358,0,0x628bf0dc14e1381a81a,0x54c984eb9c6ab3,0⟩,⟨0xffffc,223,0,0xe81902a05005004,0x5909c1301b035,0⟩,⟨0xbf5e,7,0,0x1601802c02003,0x2203c0740c817,0⟩,⟨0x3676e,7,0,0x1602003002003,0x720d41902203c0740c817,0⟩,⟨0x5fa0,7,0,0x1602803002003,0x1e03a0680c817,0x649916418f639785d574⟩,⟨0x3cf7e,371,0,0xb81602803002003,0x3d0720d419022,0⟩,⟨0xd9dbe,371,0,0xf01602803002003,0xb21381f03d0720d419022,374⟩,⟨0x48fc93f6,373,0,0x1101e02803002003,0x1ef3ca6a0cc18a2e05308810d1ea39c600b81682844688a,375⟩,⟨0x22c56f6dffe,374,0,0x738b811a05002003,0x4e094703dfb38f,0⟩,⟨0x3cf7e,371,0,0xd01702c03002003,0x3d0720d419030,0x18d6318b6258861d86615845e979⟩,⟨0xd9dbfffe,376,0,0xd01702c03002003,0x12ea514868bd1722b41e838fa1e63be734e49b9350660c798a3125c0ae93f26e49c868f61ea30c4c88d0fa1e0380630c417c2c04e09a1181f83e,0⟩,⟨0x1665469bc,376,0,0xd40d01702c03002003,0xa654ba9652a9fd3aa5e4ba94521a2f45c8b515a0f41c7d0f39e63be734e49b93526a0cc18f314624b815d27e4dc9391321a3d87a8e81862644708d0fa1e0380630c417c2c04e09a1181f83e,0x183609816017f5f97d5f17b⟩,⟨0x7ffbdffffe,378,0,0x9b88e07e0f80d016,0x46a7fafb9d32b3,0⟩,⟨0x1ffefdfffe,378,0,0x4dc470630c40f80d016,0x3ee74cd696b2b3,0⟩,⟨0x1a50ffffffe,378,0,0x45e4dc470630c40f80d016,0x9e32fe3fbfd7f8fb9d335a,0⟩,⟨0xfff7effff6,378,0,0x8b89b88e0c40f80d016,0x47f7faff1f73a6,0⟩,⟨0x1fffef7ffe,378,0,0x45e8b89f88e0c417c0d016,0x3fc7dcc896b2b3,0⟩,⟨0x1ffef800304,378,0,0x8ac9b88e0c61880d016,0x9e53c65fbfd7f8fb9d335a,0⟩]
def rowAt12 : Array RawRow := #[⟨0xd287ffffff6,378,0,0x8bd0793f11c17c1f816,0x4f29b5209febee,0⟩,⟨0x1fffef7ffe,378,0,0x45e83c9f88e0c61882f816,0x3fc7dcd69912d6,0⟩,⟨0xfff7effff6,378,0,0x8b90793f11c1882f816,0x3fd7f8fb9912d6,0⟩,⟨0x79efdfe,376,0,0x1801702c03002003,0x13721c434808f61ea30c4687d0f018c3105f09c1341f83e,0⟩,⟨0x123f6c49e,376,0,0x1901a02e03002003,0x13fa754ba90d17a2e45683d071f43cc77ce69c93726a0cc18f3145c0b215d27e4dc9390d1ea30c5c89911a1e0380630c417c2c04e09a1181f83e,0⟩,⟨0xbf43a05c,376,0,0xe41a81a02e05806004,0x4ba8bd1722d41e79ce49a9350628b81272263d8740c311c2343e8780e018c3104e,0⟩,⟨0xbf43cde,376,0,0x1c81a02e05806004,0x13f24e3d86189911a1f43c0700c61882c04e09a1181f83e,0⟩,⟨0xf3dfffe,376,0,0x1c83203405c06004,0x16424e2e446870,0⟩,⟨0x3cf7eff7e,376,0,0x1e83503405c0b00c,0x184ad65a4acd5927f4bc8bd1722d45683d071e73cc77cef1cd3926a4d41702ba4fc9b1272263a06189911c2343c0700c61882c04e09a1181f83e,394⟩,⟨0x1a50ffffffe,393,0,0x8bcb813611c1c01f816,0x4aa905045febee,0⟩,⟨0xf3dfffe,376,0,0x3d03405c0b00c,0x15d27e4d8938c31322343c0700c61882c04e09a1181f83e,0⟩,⟨0xffffde,376,0,0x3d06005c0b00c,0x8d0f018c3104e,0⟩,⟨0x6ceddfe,376,0,0x3d0640680b80c,0x24e30c5c89911a1e0380630c416027046,0⟩,⟨0x247fe,371,0,0x1a02c03002003,0x350640c011020,0⟩,⟨0x475b5bfe,371,0,0xe81702c05002003,0xf69e73bc6e4d499031e624bb1712c85609b936226444868fc1ec3d4770e81cc30c5c8b414c2383e8780c61882f85909c1342603f07a0e41a832,0⟩,⟨0x79ede,371,0,0x1d03405802003,0x8c0f41c8350640c011020,0⟩,⟨0x17e87e,371,0,0x1a03205806004,0xc61602704607c0d419030,0⟩,⟨0xffffde,371,0,0x1d0320580a004,0x1722e05a08e0fa18c2c84e0980d419022,0⟩,⟨0x11e6e,7,0,0x1201802c05003,0x2803c0740c817,0⟩,⟨0x1fffe,7,0,0x1202003005003,0x2a03c0740c817,0x6659765995⟩,⟨0x1403239e,404,0,0xf0190240400600a,0x2fc5c0a413f2264407f0f81d039c6f0d218e30c5388e11a1943184e0820f81b035,0⟩,⟨0x1ffe7fe,404,0,0x1501e0320400600a,0x1bc348618a711c2343286309c0f81b035,0⟩,⟨0x462fdce7e,404,0,0xe81902e0480800a,0xca1812e05acb4d5128d50aa1141a3b45e8b916a093d879ce71b83686ccd91af352644c197e2ee578a414728244c889021f03a8740de1a431c618a711c1e0328630c41382684c0820fc1b035,408⟩,⟨0x48fdda5d06,407,0,0x5784706509c1040e819,0x3ff7faec9bc340,0⟩,⟨0x1ffefc,404,0,0x1501d03205c0800a,0xca18c3104e09a1301f836,0⟩,⟨0x5fa0,7,0,0x1402403005003,0x1e03a0680c817,0x709c16f19b⟩,⟨0x3ffde,410,0,0xb81402403005003,0x3e0720d81a82a,0x1bb6e1b76d9b46cdb26c1af6b9ad6b1ab699a5691a3685a067d9e6759c⟩,⟨0xfff7e,411,0,0xd40b81402403005003,0x5909c1342083f,0⟩,⟨0x8c5fede78,411,0,0xd41501702803005003,0xdc5b8366694cb991b19602bbd74ae85aeb59692b5568a854ba9652a9fd2fa4a4868bd1722d4107f8fa9f43ce798ee9b935e6a4d41902e044c7c8f51d030c5a08e11a1e0318620b21382683f,0⟩,⟨0xfff7e,411,0,0xf81a81702804805003,0x5909c1342083f,0⟩,⟨0x6d170f6de,411,0,0xf81a82a02e05005003,0x197322632c0577ae95acad55a2a152ea594aa5f4b292917a2e45a8acff1f43ce774dc9af3546a4c813f2263e47a8e81862d0470780c61882c84e,0⟩,⟨0xffffc,411,0,0x1f02a02e05005003,0x620b21382683f,0⟩]
def rowAt13 : Array RawRow := #[⟨0xbf47fe,411,0,0xd81a81702804806003,0x14e238468780ca18c3105909c1342083f,418⟩,⟨0xffff500016,417,0,0xca18c2c84d0820d406003,0x97b27a4b4929172263045f8ad13a2444187b0f203bfa798eb9bc371646bb53fa2f45c6e4d49a82e0520898f5,0⟩,⟨0xfff7e,411,0,0x1b01702804806003,0x5909c1342083f,0⟩,⟨0x1e7bfffc,411,0,0xd81a82a02e05006003,0x3205c0898f51d02d04708d,0⟩,⟨0x3581580c,411,0,0x1b02a02e05006003,0x1b9350640b80f51862d05388d0f0194318620b21382683f,0⟩,⟨0x11e670c5fe,411,0,0xf81b03502e05009003,0xeb9c737d6f0d9991319602bb5702d656aad14ba9652aa353825f4b290d1da2f45c8b5159f43ce6e4da1b33646a4c817729051c9f9131ea3a0638c316829c470780ca18c3105909c1342083f,0x6a9a96a1a7⟩,⟨0x5b1c431d100,422,0,0x22f352520618b40ca0fc1f003,0x49690515a273cc,0⟩,⟨0x5b1c431d100,422,0,0x37845e6a4a40c31680fc1f003,0x49690515a273cc,0⟩,⟨0x3fffdfedfffe,422,0,0x4566a4a40c31681941f803,0x5b9b3320a273cc,0⟩,⟨0x8c5fa5e7a946,422,0,0x6cc8bcd49481861941f83e,0x5beaab4964144e,0⟩,⟨0xfff7e,411,0,0x1f03602e05009003,0x5909c1342083f,0⟩,⟨0x79efdffe,411,0,0x1f03605405c0a003,0x1f43ba6e4c813f1ea30c5a0a70f0194318620b21382683f,0⟩,⟨0x3cf7fe,411,0,0xe41a8170280480600a,0xf018c3105909c1342083f,0⟩,⟨0xf3dfffe,411,0,0xe41a82a02e0500600a,0x1131d02d04708d,0⟩,⟨0xbf47fe,411,0,0x1c82a02e0500600a,0x11a1e0318620b21382683f,0⟩,⟨0xbf47fffe,411,0,0xf81c83502e0500900a,0x4b28ed17a2e45a8acf39b43666c8d79aa352640bb94828e4fc898e818e30c5a08e0f018c3105909c1342083f,433⟩,⟨0x123ff7ffffe,432,0,0x3524fc2c84e0820fc1c80a,0x49292320a21434,0⟩,⟨0xfff7e,411,0,0x1f03902e0500900a,0x5909c1342083f,0⟩,⟨0xffffde,411,0,0x1f03905405c0a00a,0x1681e0318620b21382683f,0⟩,⟨0x110def10c0,411,0,0xe41b03502e0500900c,0xeb9d6b9071ede1b8b70694c8d80ae65c0b59692b5568a353fa704be8ed1aa2f45c8b5041e73cc6d0d99b23526a0c81772e0520a39131d031c618b414e238468780ca18c3105909c1342083f,437⟩,⟨0x91ffad2e080,436,0,0x2d64be8bcf397029030c32839,0x53b9ab332273dc,0⟩,⟨0x1ffefc,411,0,0x1c83602e0500900c,0xca18c3105909c1342083f,0⟩,⟨0x17e840b6,411,0,0x1c83605405c0a00c,0x2e02d05388d0f019431059,0⟩,⟨0xffff7fffe,411,0,0xf81c83606a05c0a012,0x1c7378644c05732e05acad55a28d4e097d2ca3b45e8b916a2b3ce6d0d99b2352640bb94828e4fc898e818e30c5a0a711c1e0328630c416427041,0x6e9b9⟩,⟨0x4e8830ebd01e,440,0,0x22f3524fc638c30f00e41b014,0x5beb796e2d9590b0d602b155fa774ce90ce39992da55bf2,0⟩,⟨0x462fd73a03c,440,0,0x2e045e2382c84e07c0e41b017,0x516a013321a3fd,0⟩,⟨0x11e6ffe,411,0,0x1f03906c05c0a012,0x1862d0538780ca18c3105909c1342083f,0⟩,⟨0xbf41ffe,410,0,0x1a02403005003,0x2904fc9c127226438808f91ea3a0638c31782cc5389911c234380650c6160270460820f81c83606a0c015020,0x701bf6f9bd⟩,⟨0x1abfed1bfe,444,0,0x2383284e07c0e410012,0x37851a8bd159cc,0⟩,⟨0x23cdffdfe,444,0,0x4fc638c314e0e41a820,0x2b145e730da15c,0⟩,⟨0x1a37e68d8b6,444,0,0x44c638c314e0f81c820,0x99907d7022f456730da1a9,0⟩,⟨0x23cdffdfe,444,0,0x44c638b30c60f81c836,0x22f45c8acda1a9,0⟩]
def rowAt14 : Array RawRow := #[⟨0x85b7c26,410,0,0x1d03404805003,0x1272223e47a8ee1d431c618a61321c03185809c13023041,0⟩,⟨0x7fffe,410,0,0x190280480600a,0x4107c0d81a82a,0⟩,⟨0xbf5e,2,0,0xf01602802003,0x4e0800f01a03205c0a010,0⟩,⟨0x16d2,1,1,0x700c01402003,0x120220400700b,0x2abaaaa9719c5⟩,⟨0x3cde,452,1,0x700c01402003,0x1b03205c0a813,0⟩,⟨0x5b4a,452,1,0xb00e01402003,0x3e0780e01b03205c0a813,0x2a8a829fa7a9da3e8ea360881dfb731cb721c7⟩,⟨0x14082,454,1,0xb00e01402003,0x2905009812824,0⟩,⟨0x5ffbffe,454,0,0xa80b00e01402003,0x949182264347e8f51e23bc740e61b836c6b8d61a630c5e8b714a238408720e21b4330640c617c2d05409e138248430800f41d83906a0b014021,0x729c9⟩,⟨0x47c0a283e,456,0,0x740c30da10c14015,0x3054908bcf392a,0⟩,⟨0xb5ac5fffe,456,0,0x6d8c311c1b421815,0x350682921179cf,0⟩,⟨0x11f0fe,454,1,0xb80b00e01402003,0x338660c818c310610be1782e85c0b61582a8540a61482884f09c1342504909010c2003f07a0f01d83a0720dc1a8340660bc1602905009812824,0⟩,⟨0x643ac2,454,1,0xf00b00e01402003,0x26c4a8941262484708c10c214418810fc1f03c8760e81c83706d0d81ac350660c818c3085f0ba1702d8550a814c2905109e1382504909011c2184007a0ec1d03906a0d01982f0580a414026,0x7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7759d5751d3749d1741cf739cd⟩,⟨0x91f927e,460,0,0x1d01e01601402003,0x10d1ea39c6d0d3,0⟩,⟨0xa28b23d02,460,0,0x4083a03c01402003,0x696cd9862e55289d534a674b69251a22f4007fcf99ea356674a612921a3d4738da,0⟩,⟨0x3676ffe,460,0,0x2384082903c01c02003,0x1071ea3a0738d6,0⟩,⟨0x91f927e,460,0,0x18c2d84905007803803,0x1181fa3d4738db,0⟩,⟨0xfff38004,460,0,0x3303505207803803,0x4708bd151f33c86a4a611822641c7a8e7,0⟩,⟨0x91f927e,460,0,0x238270430760cc0f003,0x13d1ea3a0738c3,0⟩,⟨0x48fc93f6,460,0,0x250430760d40f003,0x1a929844c7a8e7,0⟩,⟨0x7ffffffe,460,0,0x9c0e41a82f03c02c02804,0x1b035244c738c3,0⟩,⟨0x23e1cfe,460,1,0x3184005007802804,0xef1ce36c540a5,0⟩,⟨0x2ffff67fc,460,0,0x4d84005007802804,0x578ad91e22f3ae73cca1611de39c6d8a5,0⟩,⟨0xbeffdc2e,460,0,0xe818c1c83503c02c03804,0x4648bd1722a40c7ecd495722639c6b8d6,0⟩,⟨0x3bc8664a,460,0,0x2383684e08e02c03804,0x1571d035c6b0c3,0⟩,⟨0x261b8f80,460,0,0x2383185408e02c03804,0x1842ae3a06b8d6,0⟩,⟨0x2da5dc0,460,1,0x1381d83505807803804,0x1d839c728d6186308540a4,0⟩,⟨0x3ffce0013c,460,0,0x2482703505807803804,0x43a873071fdbc975cdad68a8045e8a9031a922639c6b0c3,0⟩,⟨0x223c650be,460,1,0x2382703b05807803804,0x16cad159ab31632b8558aad49a874fc9cd322634b89612823a45e8790e214418829031f03ce750e91d136a68cce17c2f057c8e1191fe3a0738e5,0⟩,⟨0x5ad63ffe,460,0,0x11c2043183906607803804,0x1e72523a0738d6,0⟩,⟨0xb5ac2529be,460,0,0x2302703b06a07803804,0x8d318a30c4587f0e9fdbb675ce618fad15a0aad4027a4b08e917a2a40c6a4b7113,0⟩,⟨0x261b8f80,460,0,0x3e05406a07803804,0x1a930844c738d6,0⟩,⟨0x1a57ee7e,460,0,0x11c2144084e07207803804,0x1291d039c6b0c3,0⟩]
def rowAt15 : Array RawRow := #[⟨0x221057a,460,1,0x4705407607803804,0xe81ce358540a4,0⟩,⟨0x3fffdede,460,0,0x4908e0a807803804,0x1ba3083a0738d6,0⟩,⟨0x3fffdede,460,0,0x11c204368630b607803804,0x1e02523a0738d6,0⟩,⟨0x3bc8664a,460,0,0x2043684e08e0d403804,0x1a925244c6b0c3,0⟩,⟨0x5ad63ffe,460,0,0x2043185408e0d403804,0x1ba35261094913,0⟩,⟨0x8adedffffe,460,0,0x2e84e0800a00f004,0x8f91a618c0a7cef99ef3a3740d415b24645e76ceb9cf37a608b09081de39c6d8c3,0⟩,⟨0x2d81b70,460,1,0x2703d05007803805,0xf21ce3746d8c3,0⟩,⟨0x2d81b71e,460,0,0x4a04e05007803805,0x1b01fa39c6d8c3,0⟩,⟨0x3676eff6,460,0,0x2383184a07a07805807,0x15726c3a0738d7,0⟩,⟨0x7ffffffe,460,0,0x1d03304e0720d40f007,0x22a35244c738c3,0⟩,⟨0x79bfc31e,460,0,0x3a03d0760d40f007,0x1de3524d8898e7,0⟩,⟨0xf37f8270,460,0,0x470660940e40f007,0x26e45e79c740e7,0⟩,⟨0x1fffef7ffe,460,0,0x238428630be0ec0f007,0x7d0e99b7321616aad3f25845e8b8cd937,0⟩,⟨0x77cceb18,460,0,0x4d8540860d40f00b,0x1a9328610898e7,0⟩,⟨0xa04167fe,460,0,0x4186d0860d40f00b,0x22f352580898e7,0⟩,⟨0x884147e,460,1,0x4706d09c10c0f00b,0x12c23a3a0738c3,0⟩,⟨0xbf5ffffe,460,0,0x270470860d41600b,0x22f3c46a4898c3,0⟩,⟨0x321d61e,460,1,0x9e0f41401e,0xf21ce36c5b09c,0⟩,⟨0x2fd7bfde,460,0,0x6b09c1001401e,0x11f1ce36c618a5,0⟩,⟨0x17eac0f16,460,0,0x4e0921201401e,0x22f39e39c6d8c3,0⟩,⟨0x47fff6ff8,460,1,0x4086d09c10c1a81e,0x668c5d8b3085ecb61642b8524a45432804e89912422f3e47acea1d336e6a4d29932864b0949131e639c658c3,0⟩,⟨0x5faffde,460,0,0x408790a81381a81e,0x11422639c618a3,0⟩,⟨0x7ffffffe,460,0,0x4706a0a81382181e,0x1e73083a0738c3,0⟩,⟨0x7fffe7fe,460,0,0x470810c61842181e,0x1e725243c740e7,0⟩,⟨0xd9dbefdfe,460,0,0x5f0a213c2701e,0x28245e4dc738c3,0⟩,⟨0x4420a17ffe,460,0,0x470810f21502701e,0x84eff551a2f3ce610949141d039c618a3,0⟩,⟨0x1e6f0114,454,0,0xf81700e01402003,0x690ca98f310610bf97b2ea5c4b69682c2568aa15129a4dc9b13323045c8990d2143d4740e61ac34c618ae14a244470780da1a4320630c417c2a05009e138268490861001f83d0720d41602b,0x2068160480e02806007fdfe7f5fc⟩,⟨0xa041fffc,507,0,0x2444704e09a10c02803,0x22f42a800fa1b0,0⟩,⟨0x38dd493616,507,0,0xca89111c13826803,0x3fd716a5d179f4,0⟩,⟨0x28106e6fe,507,0,0x1860fc1c83505601c02804,0x27147e8bd15206,0⟩,⟨0x3cdffffffe,507,0,0x3a02803f07201c02804,0x826e7db9b615dcbad6d2c545e86d031e7,0⟩,⟨0x5f7fee1740e,507,0,0x1d018c3105007201c02804,0x2a2d39a4f47a89cfa9c53666b4d199932e62cc397f2ea4e48e9071e63143a87104e04bfc73edcdb0b215dcbad6d2d658a97517a2e436818f71e7,0⟩]
def rowAt16 : Array RawRow := #[⟨0x7ffbdffffe,507,0,0x5d46183f0720d402804,0x47985f04dd73a1,0⟩,⟨0x13b1312ffe,507,0,0x44c6b04e07e0e415805,0x2ee47e8bcd81a9,0⟩,⟨0x13b1312ffe,507,0,0x898d609a0e415805,0x2ee5be8fd179a9,0⟩,⟨0x2d6b1fdffe,507,0,0x44c6b0910c61881c805,0x4137f8f19772d6,0⟩,⟨0x502096870c8,507,0,0x10a1d00b00b807,0x5278fb0e9179e7,0⟩,⟨0x3ffde7fffe,507,0,0x9b9130c818c2682b,0x3a647e8bd171a9,0⟩,⟨0x682266c,454,0,0x1301601402003,0x25244c869031ea3bc740e61b6360698c316e25c470810e41b4330630be150270490880f41d83906a0b416028,0⟩,⟨0x2fd7e,454,1,0xe01701601402003,0x720d41a03305c0b014828,0xa328aa2688a1e6b99e66996448de368d6238761c82a09⟩,⟨0xfff7e,520,1,0xe01701601402003,0xbe1742d8550a41382684907e0f41e03b,0⟩,⟨0x51db84,520,1,0xd40e01701601402003,0x12824c4908e10e218418821021f83e0780ee1c83706b0d4198318620be1742d8550a41382684907e0f41e03b,0x86e1a8661885e168561484e0f83a0d8320b⟩,⟨0x7ffffffe,522,0,0xb6138268490760d40e003,0x2213e86b8d116c,0⟩,⟨0x3412c4e,522,1,0x18c268490760d40e003,0xf51b22c45589b,0⟩,⟨0x2fffe722,522,1,0x2383184d0920ec0e003,0x1ca3886e4d718c31661cbe15f2aa5188e1051ea3a06c8b1,0⟩,⟨0x115b966de,522,0,0x2383e07709c13424803,0x4fa8bcfa1e72de3d4740c3,0⟩,⟨0x2ffe73f7c,522,1,0x18c1f83d0760d40e005,0xbe57c2f45e0b6d6aad457caf55d2aa54ea9140a784e69bd2d2534a48c51822f45c8b10f21642482cf71e93d0778ee1d338e70cd49a432e64cc618b2f85b4a314026c4ac9111c2263a46c8c4,0x21284610⟩,⟨0x146c99fc9e,527,1,0x8c5179de22618c1f83b,0x3bc73ae25a9b52,0⟩,⟨0x1b3b6a5b7520,527,0,0x8bcbe14022618c1f83d,0x55a9f7209b1333,0⟩,⟨0x3ffff3ff7ffe,527,0,0x11717c28044c1f83d,0x5989f7209b1333,0⟩,⟨0x1fffeff6,522,0,0x1b82703f0760d40e005,0x1402263a4620c3,0⟩,⟨0x1fffeff6,522,0,0xc617c2d84d0760d40e005,0x14026e44c748c4,0⟩,⟨0x59accfc0,522,0,0x2383704e07e0ec0e005,0x1e93ce718d80e8,0⟩,⟨0x7ffffffe,522,0,0x4706e09a0ec0e005,0x2043d279ce30e8,0⟩,⟨0x85a18d6,522,0,0x2383e04e07e0f40e005,0x1361d23a0620c3,0⟩,⟨0x1de446b4,522,0,0x1f03b84e07e0f41a805,0x16f2da4d8898c3,0⟩,⟨0x7ffffffe,522,0,0x2504707709c0fc1d805,0x1e73605bc740c3,0⟩,⟨0x1de446b4,522,0,0x2484707709c0fc1e805,0x16f2da4d8740c3,0⟩,⟨0x3676eff6,522,0,0x4908e0ee1341e805,0x1a42de5b49b0e8,0⟩,⟨0xa041fffc,520,0,0x1701701601402003,0x90d1d23945e8b910a003f07dcfb1f43dc784ef1c03726c4d81a433a658c79712da58cac93726c4b49492821a4107a8eb1cc34c618b7160260408780e4198318620be1382684908a0fc1e83b,0⟩,⟨0x7ffbc000,520,0,0xd41701701601402003,0x885001f83ee7d8fa1ee3ce784ef1c03726c4d81a9348674cb18f2e25b4b195926e4d89692925044c869041ea3ac740e61a630c5b8b0130238408780e4198318620be1382684908a0fc1e83b,0x2228862087e1e⟩,⟨0x220faab83e,541,0,0x79c618b716005c02003,0x3f574ad813aa2f,0⟩,⟨0xbf5ffffe,541,0,0x1ea2c03183502e02c02804,0x25d4728bd1722d,0⟩,⟨0xbf5fffffe,541,0,0x564698c30c40d405804,0x3976a2b5930a2f,0⟩]
def rowAt17 : Array RawRow := #[⟨0x17ebfffffc,541,0,0x700ac8c30c40d405804,0x3ca75ce65cbad6,0⟩,⟨0x5b4e2f7ffe,541,0,0x1001a92502c031804,0x4024ba92517a2e,0⟩,⟨0x75ede9e,520,1,0x1401c02e01402003,0x4ec9b9352684c89612524848c8f90d216420828f51e83c8778e91c8384700db1b234c688cd190310618be1762d4588ab1522a04d89a12621c430830f01dc358630c417c2e85b0a414427049,0x2348ce328c6308be2e8b62c8ae2a8a62889e2689624⟩,⟨0x34681cb1fe,547,0,0x36c4d87702e01402003,0x41b832e95b03075eeaf15428a4fa9d5342494788e517a00,0⟩,⟨0xd1a6e5cb0,547,0,0x36c4d07709c01402003,0x708bdd712a852ea293ea754928bd001f4,0⟩,⟨0xa041fffc,547,0,0x7789b0ee05c02803,0x23945e800ca16f,0⟩,⟨0xa041fffc,547,0,0x7789a0ee13802803,0x22f4007d0d816f,0⟩,⟨0x5faf7fbde,547,0,0x6d8c30a40700b803,0x2f54a88bce79ae,0⟩,⟨0x17ebdffffe,547,0,0x620c31501e014003,0x38a52a93518a2f,0⟩,⟨0xa364feda,547,0,0x6d8c41501e027003,0x23145e7d0e7940,0⟩,⟨0xbff9ecffffe,547,0,0xef18830c5a803,0x4968acff918a2f,0⟩,⟨0xd1a072c6,547,0,0x3d44d87705005c02804,0x23c4728bcca16f,0⟩,⟨0x23cedee36,547,0,0x3d44d07709c0a002804,0x2a84fa8bcd816f,0⟩,⟨0x5ffff38ffe,547,0,0x960f51d236c3c004,0x886ebdaa35069cc9d932b04608bcf41cf,0⟩,⟨0xf37bf7fe,547,0,0x790770be1380b805,0x23945e784d816f,0⟩,⟨0x463ff6f1a,547,0,0x3d4618a80ee18814005,0x2d653a9f51796f,0⟩,⟨0xf37bf7fe,547,0,0x6d8d31501dc31817,0x22f45c73ce016f,0⟩,⟨0x6cedffdffe,547,0,0x10d18830c5a828,0x3fe7bc8c517940,0⟩,⟨0x1e6f7b32100,547,0,0x6d8d31501dc3104e,0x97f2f9fe3ca6dad416b27d45e73ce016f,0⟩,⟨0x42d0c69e7e,547,0,0x10d1d236c5a84e,0x75ed4193b264608bcf41cf,0⟩,⟨0xcf9d8018,520,0,0x1481c02e02c02003,0x130a604ba95d21a3a45e8b9109f43c8778dc9b135c674c79712de5389b9362524a08f10d20e3d4730c31021e03b8660c61882f84e09a0fc1e83b,0⟩,⟨0x247fffe,520,0,0x1981c02e02c02003,0xe6186214408780ee1d0330630c417c2704d0940fc1e83b,0⟩,⟨0x1b492f6c,520,0,0xd41981c02e02c02003,0x33663cc01712de4f49b9362524a08990d1ea3a0730c311c214408780ee1d0330630c417c2704d0940fc1e83b,0x90e42906408fe3e8f63c8ee3a8e638⟩,⟨0xbf5ffffe,567,0,0x1d01dc3a04e07e02c02003,0x24345e7ecfa1e7,0⟩,⟨0x5f7ff40ffe,567,0,0x2de3a03a04e07e02c02003,0x8b515a2143381af81efbcb78ef15ccb806dad454f29752c9d530a4345e7ecfa1e7,0⟩,⟨0xf37bf7fe,567,0,0x3a03b87409a02c02003,0x2754c28bcfd9e7,0⟩,⟨0xda425bd7dc,567,0,0x5bc7407409a02c02003,0x92d21e2d456883035f03df7b0f2de3bc5732e01b6b5156ea794b2754c28bcfd9e7,0⟩,⟨0x8ec8703e,567,0,0x1860ec1a83303805c02003,0x22f45a8a5109ae,0⟩,⟨0x123ff68dc,567,0,0xc78e80ee1d005803,0x28a4fa985179e7,0⟩,⟨0x79bdfbf7e,567,0,0x5bc618780cc1281a803,0x35c52a9ed3722f,0⟩,⟨0x5f7cfb0be,567,0,0x44c7a8780ee0ec19804,0x620bdd622b05509f51d22f,0⟩,⟨0x5b02693f7e,567,0,0x9b0e80940700b80b,0x7c0f7deeba4732d71adb514dc9852ba2f,0⟩]
def rowAt18 : Array RawRow := #[⟨0x5fafffff6,567,0,0x740850ee1881e80b,0x2d64fa985179e7,0⟩,⟨0xbf59f909fe,567,0,0xcd8e80ee1881e80b,0x3fc7c0e65cbb62,0⟩,⟨0xbf59f909fe,567,0,0x4dc740770c41382500b,0x3fc7c0e99ccb97,0⟩,⟨0x7fffe,520,1,0xe41a81c02e02c02804,0x4d0920fc1e03b,0x26498e629866097e599224791a45⟩,⟨0x2fd7fe,580,1,0xe41a81c02e02c02804,0xf01dc3906b0d4198318620ba16c2904e,0⟩,⟨0xf37bf7e,580,0,0xf01c83503802c02804,0x1632804a4898e91d0310618b711c208408770e41983184e,0⟩,⟨0x8ffff2,580,1,0xfc1c83503802c02804,0xa813e26c470861062043b8720d61a8330630ba16c2904e,0⟩,⟨0x23fffaa,580,1,0x1341c83503802c02804,0x1e63a4740e41b2344678cd196310618ba16e2c4548a813e26c470861062043b8720d61a8330630ba16c2904e,0x25895e569565494e529465092a49⟩,⟨0xf37bf7fe,584,0,0x8e0ee16c2704d07202c02804,0x26145e6c0c796f,0⟩,⟨0x521fdbf3a,584,1,0x11c2043b86309a0e402804,0x19f325640c758bb13624c457dafa5eebc9772df59caf5542a653ea4948a7d4f89bd34a634ba93917a2e44888d0a1f23dc770c796f2d65409d129,0x24f93a4d9324b⟩,⟨0x42d0c4cdb9a,586,0,0x9f50a18f25218c1c805,0x4d699927213c13,0⟩,⟨0x14083737ffc,586,0,0x57a9f51798f2522381c805,0x4cc93909e09bfd,0⟩,⟨0x447addbff8,586,1,0xf718f2522383b839,0x427812ff5ceb91,0⟩,⟨0xd2105b9af6,586,0,0x134a5d2de4e84704d,0x4417fafadb6b6a,0⟩,⟨0x2ffff6fff4,586,1,0xbb93ea2f31e4a447063,0x4277faf95ceb53,0⟩,⟨0x16b52fc0e,584,0,0x1862183b84d0720d405804,0x4fa98522a2f35263cb7913,0⟩,⟨0x34affbfe,584,0,0x1d030c3b85d09a0e405804,0x1bd31e608b7908,0⟩,⟨0xffff7fffe,584,0,0x1862dc2d84d0720d40e004,0x36145e6a4c7913,0⟩,⟨0x11d9139d82,584,0,0x11c2184084e09a0e40e004,0x36148a8bcc7929,0⟩,⟨0x11d9139d82,584,0,0x1021dc2e84e09a0e41a804,0x3ae6dad857baa84fa919179db37a6a4c79822de4a489908,0⟩,⟨0x85a18d3c,584,0,0x1d23a0618810b61341c804,0x22f3d079cc7929,0⟩,⟨0xb604d27e,584,0,0x3a03586309a0e40e00b,0x24745e8b8f391f,0⟩,⟨0x3ffde7fffe,584,0,0x6209f0c61341c835,0x7fceb918a2f45c6a4a0113,0⟩,⟨0xffff7ffffe,584,0,0x6209b0cc1341c835,0x882ff9d737b60eaf118a2f,0⟩,⟨0x85a18d6,580,1,0xec1c83503805c02804,0x9e13a26a4d09912c23e4708990c2103d0748e81c83806c8d119a320620c316a2c4548a81362684908e10c20c3e0780ee1ac318620ba16c2904e,0x25e9765c96e5a⟩,⟨0x1ac5950a,601,1,0x11c1e03183b07207002804,0x18c2f85c8b5950,0⟩,⟨0xbeffdc2e,601,0,0x2262483b8630c40e402804,0x22f45c7b8d496f,0⟩,⟨0x7fffe7fe,601,0,0x2261dc3185d0760e40b804,0x1db37a6a4c116f,0⟩,⟨0x7ffffffe,601,0,0x2261dc3105d09c0ec1c804,0x1db37a6a4c116f,0⟩,⟨0xd9dba07ffde,601,0,0x44c7489b0f00ec1c804,0xab74d695d19a073f27dcf59d9386664c895b1e6294437e6ed9d7ba96c2d3993b2660eaf15823c4748c1179e8,0⟩,⟨0x2fffe726,580,1,0xfc1d83906a07002804,0x3a2728d499c32e64cc618b2f85e4b916f2d657ca81462804e89591c226430748e81b2310588a81242383e077,0⟩,⟨0x2ffff8,580,1,0x2483906a0700b80b,0x1021e03b86a0c61882d84e,0⟩]
def rowAt19 : Array RawRow := #[⟨0x7ffffffe,580,0,0x2483c0720d40e00b,0x22e4227dcf39d03525bc949131d030c470821021dc3184e,0⟩,⟨0x4e9e92f8,580,1,0x2483f0720d40e00b,0x7dcf91e73a874ce91d13946f0db9ac352650c998c316604be96f2d6580af94f296518a293b2744d49a12c2564a48e9131e83cc740d919a32c618b11562a44d89311c20c408770d418c2d84e,0⟩,⟨0x6bfff62,580,1,0x268490720d40e00b,0x12923a44c798e81b2334658b11562a44988e1021dc3505b,0⟩,⟨0x5ffcfffe,580,1,0x2483b0720d40e017,0x82cfe1e73a874ce91d13946f0d4994326648c618b3025f4be16f2d6580af94f2965189d93a26a4d09611c2264307a0e81b2334618b51622ac5489b13424c4908e1061f03c0770c61882d84e,0⟩,⟨0x5ffcf8,520,1,0x1c81c02e02c02804,0x126248430831042043e0780ee1c83586a0cc18c3105d0b61482704d0920fc1e03b,0⟩,⟨0x5fad026,520,0,0x1c82e02e02c02804,0xeb1862dc580981021e0390660c61882704d0921141f83b,0⟩,⟨0x35d2ec6,520,1,0x2c03805c05804,0x7d8f41e63946c8cd19832c640c31842e85a8b115e2a45409f1362684908c1062084087c0f01dc3b06d0d4198318620c216c2a04e09a0fc1e03b,0x26a9a668⟩,⟨0x6b16542a,615,1,0x3183f0760b00e004,0x20b338630be172,0⟩,⟨0xb60495a0de,615,0,0x540780da18c1d81c,0x4a18c6d217c2aa,0⟩,⟨0x79bdfbf7e,615,0,0x3b8660b61502704d,0x2a34fa8bcc216f,0⟩,⟨0x11d912,520,1,0x1a82c03805c05804,0xc61883085b0a81382683f,0xa1a83a0a81a027f9fa7a9e6789de769d6749ce729c6709be6e9b66c⟩,⟨0x3c188e,619,1,0x1a82c03805c05804,0x810ee1d835066,0⟩,⟨0x16d39fe,619,1,0x1381a82c03805c05804,0xcb19030c610ba1622bc5409f11c230418810ee1d835066,0⟩,⟨0x1fffef6,619,0,0xb61381a82c03805c05804,0xc311c2043b866,0⟩,⟨0x3fffdfe,619,0,0x16c1a82c03805c05804,0xe811c2043b866,0⟩,⟨0x7fffe7fe,619,0,0xc616c1a82c03805c05804,0x22d3c46a494113,0⟩,⟨0x1e1e4fc0,619,1,0x18c1a82c03805c05804,0xca19331862cc31852f25c8b796e2d257cab14628a508949282424808e9131e63a0728d9196320610ba1622bc5409f136238460810ee1d835066,0⟩,⟨0xbfffe3e,619,1,0x1502703503805c05804,0x2be52ca31452584a49412123a44c7a0f31d0364658c81862e8588a811c20c40877,0⟩,⟨0x5fad026,619,0,0x1842703503805c05804,0x22643c740c311c2043b866,0⟩,⟨0xb69cfe,619,1,0x2a03503805c05804,0x15027c470810ee1b435066,0⟩,⟨0x7ffffffe,619,0,0x16c2a03503805c05804,0x22d44c894f39e0352610b792925044c7408e1021dc36866,0⟩,⟨0x3c188be,619,0,0x3083503805c05804,0xe811c2043b866,0⟩,⟨0xbf5ffffe,619,0,0x18c3083503805c05804,0x4ba95d17a2e45a79cd492822643c7408e,0⟩,⟨0x5fffce7e,619,1,0x1f83505807005804,0x10920b40a7c8f39e23a6748e89ca3906dcd61a9326630c598630a5e4b916e2be518a292b2524848e9131e63a0728d91963085d0b115023846081,0⟩,⟨0xbf5ffffe,619,0,0xc416c2703505807005804,0x25745e788d4913,0⟩,⟨0x14143666,619,1,0x1882703505807005804,0xc29792e45bcb71602be558a594628a508961292424808e9131e83cc740e51b232c618c21742d4588af15027c4d08e11820c408780ee1d835066,0x27d9f27b⟩,⟨0x17df3ec2ffe,634,0,0x5b8618780ee0d405804,0x4dd9b930a36c1b7c0f7dd73996a2d397bad0560aa13ea61,0⟩,⟨0x2fd67cc3bf7e,634,0,0x5bc6188c0f00d405804,0xb616aed156ea8d4d69351aa293866146d8c2f81efbae732db5a8b4e63eac13d261,0⟩,⟨0xfff7effff6,634,0,0x6189f11c1881601c,0x49b7faff16b22f,0⟩,⟨0x1fffef6,619,0,0x1882d83505807005804,0x8e1021e03b866,0⟩,⟨0x5ffcf8,619,1,0x3103505807005804,0x11c230408780ee1d835066,0⟩,⟨0xb69cfff4,619,1,0x18c3103505807005804,0x95d212414808f11ba3345e8b90ea14416814f91e73c474ce91d1394720db9ac352650c999231862cc31852f25c8b715f28c5149492123a44c798e81ca364658c21742c45409b13423846081,0⟩]
def rowAt20 : Array RawRow := #[⟨0x1fffeff6,619,0,0x1883084e06a07005804,0x11321e3a06188e,0⟩,⟨0x14082dfe,619,0,0x1882d85406a07005804,0x1292263a047081,0⟩,⟨0x8f87fffe,619,1,0x3105406a07005804,0x8dd19a2f44c8950ea144167c8f39e03a6748e89ca36e6b0d49a634a64cc918c316618c29842f25c8b795f28c51494921240474898f31d0364658ba16a2c45409f134238408780ee1b435066,0xa1684⟩,⟨0x1e6f7ffffffe,643,0,0xe816a1982a01c,0x58aadf341bdaa3,0⟩,⟨0x883f220c83e,643,0,0x8bc898a81021e03681c,0x541a7b3eda0a48,0⟩,⟨0x1fffef6,619,0,0x3106106a07005804,0x8e1021e03b866,0⟩,⟨0x5faffde,520,0,0xe41a83303805c05804,0x1282263a047081,0⟩,⟨0x8ec8703e,520,0,0x1c83303805c05804,0x45e8b8fd9b133663cc016f2524a0618851021e03b8740cc18c3104e09a1281f83b,0⟩,⟨0x1ffefc,520,0,0x3403805c05804,0xee1983186209c1341f83b,0⟩,⟨0xf05afcea,520,0,0x1a83403805c05804,0x4c29812ea574aa8e917a2e45a79cd89a931e5bc9f12925044c740c3144238408780ee1983186209c1341f83b,651⟩,⟨0x3fffdfedfffe,650,0,0x6a4b793e18613405804,0x5baa2939e20bd8,0⟩,⟨0x220fb0c,520,0,0x2e05805c05804,0x981021e033062,0⟩,⟨0x16d38,454,1,0x1c01601402003,0x2c0520a012824,0⟩,⟨0x68d36,454,0,0x1f03801402003,0x3d0720d41602b,0⟩,⟨0x33ce248e,454,0,0xd81701601c02003,0xdc9b135a6a4d399d31e620b89612ae4dc9b1292504608990d1ea3a0730d71ac30c5288e1082043c0660c61882f84e09a10c2003f07a0ec1c835,0x29ca6e9aa6698a5e96a5694a4e92a4690⟩,⟨0x25633aeb6,655,0,0x1d030c4083f03601c02003,0x52c9d536a4345e818fd1e7,0⟩,⟨0x1ffefdffe,655,0,0x740d60c40ec0d803,0x2964da8bd109e7,0⟩,⟨0xb5ac5fffe,655,0,0x4a48987809c10c0d803,0x29752a9b5179f4,0⟩,⟨0x29a0af08ab6,655,0,0x6a49487809c10c0d803,0x99b25a2b4277e2ef9c629752a9b5179f4,0⟩,⟨0x43e7ea176,655,0,0x1ea3a06188407e02c03804,0x2614648bd031e7,0⟩,⟨0x4e9d21ffe,655,0,0x674740c307e06c03804,0x2e74da8bd031fa,0⟩,⟨0x5f7ff40ffe,655,0,0x2263d44208109c0fc03804,0x4628850ea02ad1,0⟩,⟨0xcf38c1a529a,655,0,0x44c7a88410213403804,0xa033ee674628830ea02bd8,0⟩,⟨0x2fd7fef7fe,655,0,0x4a4740c31081000b804,0x7e0f9ddbba27408bcf39d7,0⟩,⟨0x5f7ff40ffe,655,0,0x6a4949181081381f804,0x44284eedd1c22f,0⟩,⟨0x3ffde7fffe,655,0,0xd492923021026804,0x4277b0edd1c22f,0⟩,⟨0x3cdffffffe,655,0,0xc79291ea2101a807,0x42780aeb917a2a,0⟩,⟨0x12b19a2ace,655,0,0x3d44087809c10c1a81b,0x3ae718b0d36a2f,0⟩,⟨0x7fffe,454,0,0x1c03602c02003,0x3d0760e41a828,0⟩,⟨0x1a57e,454,1,0x1901601c02804,0x2f0520a013025,0⟩,⟨0x85a3a,454,0,0x1f03201c02804,0x4e09210c1a82b,0⟩,⟨0xd6de0,454,1,0x1c03202c02804,0x5d0b614c2905109c128248450760dc1a83305c0a414025,0x2a7a9aa5a92a3a8aa1⟩]
def rowAt21 : Array RawRow := #[⟨0x280f66fffe,672,0,0x1a82e05006402804,0x814ff5fa3e97bcf01dfbae742e0da8337656c3581af34cc8bcf39cf37e6a4bf1131f43bc758e81b62b04c08e,0⟩,⟨0x123f7ffe,672,0,0x290500700c804,0x14e23c41c778db,0⟩,⟨0xf37bf7e,672,0,0x1a8330500700c804,0x2263bc740db11c2143b874,0⟩,⟨0x10b431a,672,0,0x1381a82503806405805,0x1862dc5608e1021dc39063,0⟩,⟨0xd21056,672,0,0x3703806405805,0xac1021dc39067,0⟩,⟨0x10b431a,672,0,0x2703703806405805,0x1862dc560810ee1c833863,0⟩,⟨0x7ffffffe,672,0,0x4e09211414019,0x45c73cbf1591b630c58063,0⟩,⟨0x16c0f9e,454,0,0x1b03202c03804,0x1ac30c470841021983184e0860ec1a828,0⟩,⟨0xa0416,452,0,0xe00e01402003,0x4f09c134248430841001f83d0720d41601e0380640c017,0⟩,⟨0x1fffe,452,0,0x1100e01802003,0x3103c0700c817,0⟩,⟨0x14082,452,0,0x1200e01802803,0x2a03c0700c817,0⟩,⟨0x1ffe,1,1,0x800e01802003,0x2a050098120200380680b,0⟩,⟨0x1776,1,2,0x900e01802003,0x130240400700b,0⟩]
def rowAt (i : ℕ) : RawRow :=
  if i<352 then if i<160 then if i<64 then if i<32 then rowAt0[i%32]?.getD default else rowAt1[i%32]?.getD default else if i<96 then rowAt2[i%32]?.getD default else if i<128 then rowAt3[i%32]?.getD default else rowAt4[i%32]?.getD default else if i<256 then if i<192 then rowAt5[i%32]?.getD default else if i<224 then rowAt6[i%32]?.getD default else rowAt7[i%32]?.getD default else if i<288 then rowAt8[i%32]?.getD default else if i<320 then rowAt9[i%32]?.getD default else rowAt10[i%32]?.getD default else if i<512 then if i<416 then if i<384 then rowAt11[i%32]?.getD default else rowAt12[i%32]?.getD default else if i<448 then rowAt13[i%32]?.getD default else if i<480 then rowAt14[i%32]?.getD default else rowAt15[i%32]?.getD default else if i<608 then if i<544 then rowAt16[i%32]?.getD default else if i<576 then rowAt17[i%32]?.getD default else rowAt18[i%32]?.getD default else if i<640 then rowAt19[i%32]?.getD default else if i<672 then rowAt20[i%32]?.getD default else rowAt21[i%32]?.getD default
def book : Book := ⟨685,192,11,10,primeAt,rowAt⟩
theorem root_node : book.state 0 = ⟨[47,61,73,191],[1,1,1],277383617559,39,192⟩ := by apply same_sound; decide +kernel
end OMA.FortySevenOnes

/- Compact hints for the terminal arithmetic catalogues. -/
namespace OMA.FortySevenOnesHints
open FortySevenCompact ElevenCensusReplay
def primeAt0 : Array ℕ := #[1123,1531,1951,0x8cb,0x8f9,0xb6f,0xbf5,0xd2b,0x11e7,0x16d3,0x1777,0x17e9,0x17ff,0x1a51,0x1fff,0x232f,0x2333,0x23e3,0x247f,0x2fd1,0x34af,0x359b,0x3cdf,0x3cf7,0x3ffd,0x47c3,0x5b4b,0x5fa1,0x5ffb,0x685d,0x6943,0x6947]
def primeAt1 : Array ℕ := #[0x6983,0x6d7f,0x79ff,0x8f3f,0xb69f,0xbf5f,0xd2bf,0x1195f,0x11e6f,0x11f0b,0x14083,0x16d39,0x17e87,0x17eff,0x1a50f,0x1a57f,0x1e0c5,0x1ffff,0x2317f,0x23cfb,0x23dcb,0x247ff,0x2da7b,0x2fd7f,0x2ffe7,0x3676f,0x3cf7f,0x3ffdf,0x456f7,0x479bf,0x5ad63,0x5fa1f]
def primeAt2 : Array ℕ := #[0x5ffb7,0x68d37,0x78161,0x79edf,0x7ffbd,0x7ffff,0x85a3b,0x8f72b,0x8f857,0x8f873,0x9d3d3,0xb6e7f,0xbf43d,0xbf47f,0xbff5f,0xbffff,0xd9dbf,0xdaf9f,0xfff7f,0xffffd,0x10b475,0x118bf7,0x11d913,0x11e7d7,0x11ee53,0x11f0ff,0x13a7a7,0x14082d,0x146c99,0x17e87f,0x17feff,0x1a420b]
def primeAt3 : Array ℕ := #[0x1a51ff,0x1a57ef,0x1b5fbf,0x1e6f7f,0x1ffefd,0x23af2b,0x23e1f3,0x23e2f7,0x2744dd,0x2db939,0x2fd7ff,0x2ffff9,0x34affb,0x36be7b,0x36be7f,0x3c188f,0x3cf7ff,0x3fffdf,0x47b8bf,0x47c3e7,0x4e9e93,0x51b267,0x51db85,0x5b4e3f,0x5fa1e7,0x5ffcf9,0x5fffed,0x643ac3,0x6947cf,0x6b1671,0x78313f,0x884143]
def primeAt4 : Array ℕ := #[0x88415f,0x8adedf,0x8b1377,0x8c5fb7,0x8f3fff,0x8f72bf,0x9d17f1,0x9d3d27,0xa03d9b,0xa36085,0xb69c5f,0xb69cff,0xbf41ff,0xbf47ff,0xbff9ed,0xc87587,0xd21057,0xd2877f,0xd62cef,0xda2747,0xdaf497,0xffffdf,0x10b431b,0x110ee2f,0x11e6fff,0x11e770b,0x11e7d7f,0x11ee2fb,0x11f0ff9,0x1403239,0x14083ff,0x16b58ff]
def primeAt5 : Array ℕ := #[0x16c0f9f,0x16d39ff,0x17ebdff,0x17fefff,0x1a39df7,0x1a51fff,0x1ffe7ff,0x1fffef7,0x220fb0d,0x221057b,0x22c4ddf,0x23b1f83,0x23e1cff,0x247ffff,0x2806471,0x28075ff,0x280f66f,0x2d7c48f,0x2d81b71,0x2da5dc1,0x2db9ff3,0x2fd0dff,0x3412c4f,0x34a3e49,0x34affbf,0x3582d73,0x3676fff,0x368a3f7,0x3c188bf,0x3cf5245,0x3cf6f7f,0x3fffdff]
def primeAt6 : Array ℕ := #[0x443b8bf,0x479ca47,0x47c3e7f,0x47c3fff,0x4e9e9bf,0x51b267f,0x5fa1fff,0x5fad027,0x5faffdf,0x5ffbfff,0x5ffce7f,0x5ffff39,0x682266d,0x68bb703,0x6ceddff,0x6cedf7f,0x6d7cf5f,0x6d7fcff,0x78313ff,0x79efdff,0x85a18d7,0x884147f,0x8f37dff,0x8f3a07f,0x8f717ff,0x8f873fb,0x91f927f,0x986eab9,0x9d3d3ff,0xa36084f,0xb607cf7,0xb635b9d]
def primeAt7 : Array ℕ := #[0xbf41fff,0xbf43cdf,0xbfff9c9,0xbfffe3f,0xcf38923,0xd1773ff,0xd21057f,0xd60b5cf,0xdaf6d6d,0xdaffedb,0xef2235b,0xf062ff3,0xf37bf7f,0xf3dffff,0x1107e45f,0x11e7f70b,0x11eebfe7,0x11f0f9ff,0x123f7fff,0x13a79913,0x13a7a4bf,0x13a7a681,0x1403239f,0x14082dff,0x16be83ff,0x16d39fef,0x17df380b,0x17e840b7,0x17ff3e7f,0x17fffb3f,0x18ed46ab,0x190d896f]
def primeAt8 : Array ℕ := #[0x190e4a7b,0x1a57ee7f,0x1ac5950b,0x1b5f1b4d,0x1de446b5,0x1e0c437f,0x1e6f0115,0x1fffeff7,0x216e7439,0x22b72dff,0x2317ffff,0x231ffb9b,0x23cdffdf,0x23cfbfff,0x247ddc07,0x247ff927,0x274615cf,0x28107fdf,0x28d78c47,0x28d8213f,0x2da73fbf,0x2fd07fff,0x2fd7bfdf,0x2fffe727,0x2ffff9ff,0x33ce248f,0x34affbff,0x34afffff,0x3581580d,0x3676eff7,0x3bc89a9b,0x3be67b87]
def primeAt9 : Array ℕ := #[0x3cf60901,0x3fffdedf,0x42d0c69f,0x42d0c6ff,0x4420a3ff,0x4587d447,0x463ff2d3,0x475b5bff,0x48fc93f7,0x48fff6df,0x4e8bf87f,0x4e9d21ff,0x4e9e6d43,0x5020ffff,0x5ad63fff,0x5af891df,0x5fa1e6f7,0x5fa1ffff,0x5ffcddff,0x5ffcffff,0x5fffce7f,0x643625bf,0x68bb703f,0x695cb4ff,0x6b16542b,0x6d1181f1,0x6d249b7f,0x6d7b6fff,0x7790d28f,0x77cceb19,0x781069ff,0x79bfc31f]
def primeAt10 : Array ℕ := #[0x79efdfff,0x7ffbc001,0x7fffe7ff,0x7fffffff,0x85a18d3d,0x85a18d7f,0x883f22ff,0x88837b1f,0x8adeffdf,0x8c7b9bff,0x8ec8703f,0x8f3fe3a5,0x91fb4b7f,0x9d17f1ff,0x9d3d3113,0xa04167ff,0xa041fffd,0xa3607713,0xa364f3e7,0xa364fedb,0xb5f123ff,0xb604d27f,0xb69cfff5,0xbeffdc2f,0xbf47ffff,0xbf59c501,0xbf5fffff,0xbff7a003,0xbff9edff,0xbfff9cff,0xd1a072c7,0xd2873139]
def primeAt11 : Array ℕ := #[0xd2bbffff,0xd2bf5fff,0xd9dbffff,0xda2747ff,0xdaffeda7,0xef2235bf,0xef99ee1f,0xf022b6bb,0xf023638f,0xf0623bff,0xf37bf7ff,0xf37f8271,0xf3dfffff,0xfff38005,0x10b431bff,0x10b6f0b11,0x10b6f61e7,0x115b966df,0x11626ef7f,0x11e7d7fff,0x11e7dfff7,0x11f0fe813,0x123f6c49f,0x123ff68dd,0x123ffdb7f,0x13b17c4a9,0x14082dfff,0x1665469bd,0x16b52fc0f,0x16be2183f,0x16c092b41,0x16dcfd245]
def primeAt12 : Array ℕ := #[0x17df3ec2f,0x17e8340bd,0x17e8740b9,0x17e87ffff,0x17e8ffdff,0x17e8ffffd,0x17eb37a77,0x17ff39fbf,0x17ff3fffb,0x17fffb3ff,0x19f0e1723,0x1a135d17f,0x1a2ee7fdf,0x1a57dff7f,0x1a57effff,0x1b452b27f,0x1b5e6505f,0x1ddd77d9f,0x1e0c477df,0x1e6ffc31f,0x1e7b0c1ff,0x1e7b7bf7f,0x1ffefdfff,0x22c4d966d,0x22c4ddef7,0x23cdffdff,0x247ecc007,0x25633aeb7,0x274647daf,0x274649b87,0x28074b77f,0x28106e6ff]
def primeAt13 : Array ℕ := #[0x2fcfc227f,0x2fd7e7549,0x2ffdfdfff,0x2ffdfff7f,0x2ffe73f7d,0x2ffff67fd,0x2ffff9ffb,0x3469a5cb1,0x34a1b680f,0x358b2a157,0x358b3bbff,0x3be67b87f,0x3c188efff,0x3cf7eff7f,0x3cf7fffff,0x42d0c69ff,0x42dbe11ff,0x463ff6f1b,0x47c3e7fbf,0x4e8c8f0ed,0x4e9d21fff,0x500c65711,0x5020b3ff7,0x51af87f51,0x5b024ad07,0x5b73fe5df,0x5f7cfb0bf,0x5fa5029ff,0x5faf7fbdf,0x5fafffff7,0x5ffce7fff,0x5fffedffb]
def primeAt14 : Array ℕ := #[0x5fffedfff,0x5ffff38ff,0x68bb703ff,0x6943ec433,0x695c65027,0x6cedd03ff,0x6ceddffff,0x6d10a6f7f,0x6d7b6ffff,0x6d7cfff9f,0x6d7fcfeff,0x71ba4ba2b,0x7772bca2f,0x7790cc95f,0x79bdfbf7f,0x79ec25117,0x79efffffd,0x8b1376f7f,0x8c5fb7fff,0x8c5fede79,0x8ec897fff,0x91f739617,0xa018d401f,0xa364cfe4f,0xb5ac5ffff,0xb632fecc1,0xb634e77ff,0xb69cf9fff,0xb6e7fffff,0xbf43ffdff,0xbf59f909f,0xbf5f60501]
def primeAt15 : Array ℕ := #[0xbf5ffffff,0xbff9e800b,0xbfffe7fbf,0xbffffffff,0xc896b955b,0xd1a6e5cb1,0xd1c1469ff,0xd28158033,0xd285087ff,0xd2bf9354b,0xd9dbefdff,0xda48d7501,0xffff7ffff,0x116239801f,0x11d6777d03,0x11d90e07df,0x11d9139d83,0x11e65a11e5,0x11e6edc321,0x11e7d7ffff,0x11ee2708db,0x11f0f9ffff,0x11f0ff9cef,0x123f24f6c7,0x138fe6762b,0x13a323ed7f,0x13a32dfe7f,0x1403a5977f,0x14083fef7f,0x145869bc23,0x146ac664b1,0x146be1fd47]
def primeAt16 : Array ℕ := #[0x146bec40ff,0x146c99fc9f,0x16b580a539,0x16c6b55447,0x16dcf9ffcf,0x16dcffffe7,0x17df380bff,0x17e83e7a27,0x17e83fdfff,0x17e840b7ff,0x17e8ffffdf,0x17eb409fff,0x17ebdfffff,0x17ebffffdf,0x17ebfffffd,0x17feb4009f,0x17febdffff,0x17ff39fffb,0x17fff3ffff,0x1a2edc0fff,0x1a420b735f,0x1a50db4077,0x1a50f26e3b,0x1a577fffdf,0x1b45b80b7f,0x1e7a84851f,0x1e7b0c1fff,0x1e7bffffdf,0x1ffefdffff,0x1fffef7fff,0x2168635fff,0x216ddf7a87]
def primeAt17 : Array ℕ := #[0x216df09fff,0x216e7c739f,0x2317fb79e7,0x231ff9697f,0x231ffb9bff,0x23cfab8609,0x23cfbfffff,0x25633aeb7f,0x2752d762ef,0x28075fffff,0x28106e6fff,0x28d6e618ff,0x28e63e9cef,0x2d6a5f81df,0x2d6a60ffff,0x2d6b1fdfff,0x2d7c48ffff,0x2d7d07fd03,0x2d8cb3fbdf,0x2d8d6aa88d,0x2db6de59ff,0x2fd068179f,0x2fd0dfffff,0x2fd7fef7ff,0x2ffd7fffff,0x2fffe7ffff,0x2ffff67dff,0x2ffff6fff5,0x2ffff9ffbf,0x2fffffff9f,0x31e2d16e8b,0x345db81ffd]
def primeAt18 : Array ℕ := #[0x3468090a57,0x348416e6ff,0x34a12a2137,0x34ad598807,0x34afffffff,0x368b6b8701,0x36bcbc5c5f,0x3bd2623e07,0x3c18a5a7ff,0x3cdfffffff,0x3cf51290d7,0x3cf7ffffff,0x3ffde0007f,0x3ffde7ffff,0x3ffde80041,0x42d0c69e7f,0x42dce873fd,0x4588e6007f,0x462c95c17f,0x462fd2d705,0x479beff7ff,0x479d1e8b09,0x479db117ff,0x479f52921d,0x479ff1d27f,0x48fdda5d07,0x48fdf2505f,0x48ffffff6d,0x4e8cb7f9cf,0x500c65711f,0x51af188dff,0x51af87f51f]
def primeAt19 : Array ℕ := #[0x5b02693f7f,0x5b4e3fffff,0x5b4e7cffff,0x5f7ff40fff,0x5fa102dfff,0x5fa1e7ffff,0x5fad027fff,0x5ff8fa203f,0x5ffbffefdf,0x5ffff38fff,0x644b5caaff,0x68bb703fff,0x68e2e47477,0x695fc9aa7f,0x6ceb03ffff,0x6cedd03fff,0x6cedffdfff,0x79ea28f11f,0x7ffbdfffff,0x85b7c27fff,0x85b9f1ce7f,0x8c5fe5adff,0x8f37dfffff,0x8f3b5041ff,0x8f3fed70df,0x9d3d3113ff,0xa018cae23d,0xa041b9bfff,0xb5f10bf03f,0xb69cf9ffef,0xb6e7cfe7ff,0xbeff9d83ff]
def primeAt20 : Array ℕ := #[0xbf47fffe7f,0xbf5fa81407,0xbff1c84241,0xbfffe71fdf,0xbfffe7ffff,0xbfffffffff,0xcf38922ff7,0xd286cc848f,0xdaf2daa21f,0xdaf9ffffff,0xef22132c7f,0xf3dfffffff,0xfff7d00101,0xfff7effff7,0xffff500017,0xffff7fffff,0x1161f511fff,0x11d90e07dff,0x11e6f30c81f,0x11ee2fbffff,0x123ff7fffff,0x12bb0a480ef,0x13a79b50fff,0x1403195c47f,0x146be30f007,0x17dee1740ff,0x17df3ec2fff,0x17dffb85d03,0x17e83fdffff,0x17e840b7fff,0x17e87ffbfdf,0x17ebf403459]
def primeAt21 : Array ℕ := #[0x17ff3700185,0x1a3407cbc7f,0x1a50fffffff,0x1ac0a9ca21f,0x1b39e72938f,0x1b5e6505eff,0x1fffeff7fff,0x221cf54f05f,0x2317eb9d01f,0x23b22740fff,0x261af30e7ff,0x2745fc1ffff,0x28e63e9ceff,0x2fbfe74860f,0x2fbff9d83ff,0x2fcf6169007,0x2fd068179ff,0x2ffe7a002bf,0x2fffffff9ff,0x34ad598801f,0x3689d1b7fff,0x3cdefdfbf7f,0x42dbbe7b21f,0x462fd6f3d41,0x462ff6f3cdf,0x479d03d03ff,0x48fd85c107f,0x48ffd697041,0x4e8be472201,0x5b1c431d101,0x5f7d03fffff,0x5f7fd03ffff]
def primeAt22 : Array ℕ := #[0x5f7fee1740f,0x5f7ff40ffff,0x5fa0d02f7ff,0x5ffcf4005fb,0x68b8246cadb,0x69436cbbd01,0x69447fc1aef,0x79bdfbff7ff,0x7fffe7fffff,0x85b9d0e7fbd,0xb5f41ff7fff,0xb6e7cffe75f,0xbf3c05efffd,0xbf41a05e7ff,0xbf5fffffe7f,0xbff9e800aff,0xbfff9ffffbf,0xd176d48ffff,0xf3d860fffdf,0x118bf7ffffff,0x11d5b90dbf03,0x11e73ec317df,0x123ffff7ffff,0x16c659fdef7f,0x17e87ffbfde7,0x17fefefff7ff,0x17ff3d0017ef,0x17ffffffffff,0x1a2eda623fff,0x1e7b70389a51,0x1fffec0001ff,0x1fffef6f7fff]
def primeAt23 : Array ℕ := #[0x216e7439fef7,0x247ddc07ffff,0x2d7cfc0fffff,0x2fbfe81ffd03,0x2ffff9ffffbf,0x345db81ffdff,0x3cf7efff7fff,0x3fffdfedffff,0x3ffff3ff7fff,0x4e8830ebd01f,0x515f6c9307df,0x5fa0fff7ffff,0x85b993de8407,0x8b11cbeec07f,0x8c5fb7ffffff,0x91fbfffedc07,0x91ffffbffff7,0xbf47ffffffff,0xd1c5b75cf91f,0xf3df85d307ff,0xffffdfffffff,0x118bf395c1b5f,0x17dffb85dffff,0x2316d3f6417ff,0x2fd1fffffffff,0x34a1f62197fff,0x3ffdfbfffdb7f,0x3fffdefffdfff,0x48fdda5d07fff,0x5af891dffffff,0x5fa1effff7fff,0x7ffbcffffffdf]
def primeAt24 : Array ℕ := #[0xbf47fffe8167f,0xfff7bffffdfff]
def primeAt (i : ℕ) : ℕ :=
  if i<384 then if i<192 then if i<96 then if i<32 then primeAt0[i%32]?.getD 0 else if i<64 then primeAt1[i%32]?.getD 0 else primeAt2[i%32]?.getD 0 else if i<128 then primeAt3[i%32]?.getD 0 else if i<160 then primeAt4[i%32]?.getD 0 else primeAt5[i%32]?.getD 0 else if i<288 then if i<224 then primeAt6[i%32]?.getD 0 else if i<256 then primeAt7[i%32]?.getD 0 else primeAt8[i%32]?.getD 0 else if i<320 then primeAt9[i%32]?.getD 0 else if i<352 then primeAt10[i%32]?.getD 0 else primeAt11[i%32]?.getD 0 else if i<576 then if i<480 then if i<416 then primeAt12[i%32]?.getD 0 else if i<448 then primeAt13[i%32]?.getD 0 else primeAt14[i%32]?.getD 0 else if i<512 then primeAt15[i%32]?.getD 0 else if i<544 then primeAt16[i%32]?.getD 0 else primeAt17[i%32]?.getD 0 else if i<672 then if i<608 then primeAt18[i%32]?.getD 0 else if i<640 then primeAt19[i%32]?.getD 0 else primeAt20[i%32]?.getD 0 else if i<736 then if i<704 then primeAt21[i%32]?.getD 0 else primeAt22[i%32]?.getD 0 else if i<768 then primeAt23[i%32]?.getD 0 else primeAt24[i%32]?.getD 0
def entryAt0 : Array ℕ := #[0,336,404,1296,280,456,380,672,600,376,768,1972,1297,528,352,1160,852,1056,972,0x14450c,0x5414c,948,1552,1452,0x9cc,368,1676,0x878,1628,492,0xd4340,428]
def entryAt1 : Array ℕ := #[452,1872,1388,564,0x721c4,0x46110,1724,804,568,1868,240,0xa9c,520,0xa829c,808,1068,0x5f150,1380,604,1964,0xbbc,0x721ac,0xae2a0,668,0x56150,696,900,236,256,0x64150,332,1528]
def entryAt2 : Array ℕ := #[764,100,0xa40,1820,1720,1620,260,0x1303c,200,1376,992,432,0x16b56c,512,0x13c4e118,0x65178,1824,60,580,848,344,216,1680,0x6517c,0x11642c,0x65160,504,0xa54,1324,872,1740,1544]
def entryAt3 : Array ℕ := #[0x14450d,828,832,0xd0328,1540,836,0x4c1003c,1344,488,769,0x721b4,748,1553,1548,0x5e150,0xb34,0x948,0x721c0,0x98c,1792,740,1144,1892,0x6bd6d511,0x870,272,1624,0x196511,0x8e210,0x2b8a829c,2000,1860]
def entryAt4 : Array ℕ := #[484,0xba4,0x944,1844,0x824,700,1112,0x11844104,1488,400,532,0xed2a1,0x721b0,0x8f8,0x1c86d1ac,0x6d1ac,1772,1504,0xa8258,820,1052,92,0x938,152,0xb64,1008,0x2ecae2a0,0x721945f151,0x340cc,308,0x50118,0x89c]
def entryAt5 : Array ℕ := #[0x950,144,0x57150,508,1372,560,912,0xc9300,0x1d4721b0,1300,1784,0x8f0,0x9f8,0x6c1ac,1512,0x1725ac,0x83c,0x7b1e8,680,1704,0xa7258,496,640,0x1905c,0x1585414c,0x978,0x3a0d8,0x54144,0x3c0ec,0xa7c,0x18d611,0x92c]
def entryAt6 : Array ℕ := #[0x1ed7ac,1632,0x880,0x2f1bbd,0x2f1bbc,0x1c85f151,0x1c85613c4e119,204,0xf32a1,1692,0x10f3cc,0x2739be6493d,1832,0x5114342d,0x48118,0x360d0,0xd02c,652,0x1c864151,1648,1192,1212,1564,0x7e1e8,0xa6c,0x6ed81511,0x150511,0xf83b4,0x56d56511,457,0x751c8,0x1ec751c8]
def entryAt7 : Array ℕ := #[0x1e161d,2012,0x1cf72c,436,1513,0x17a5e0,0x15a52c,0x990,0x1975ac,0x9a8,0x970,884,1096,1028,1116,0x117355,1044,0x97258,636,0x5a150,1508,1756,856,1032,0x330c3300,0xc3300,0x17a56d,692,1592,0x85204,0xa1280,0xa0258]
def entryAt8 : Array ℕ := #[0xa8259,916,172,0x330c8,0xee384,0x56151,632,0x46111,0x1c846111,1184,324,0x8c8,0x850,728,1580,0x1845f8,1529,1476,1588,0x18d610,381,0x8d0,1864,1088,0xbf2ecae2a1,0xd8328bf2ecae2a1,0xbf2ec,796,0x350d0329,896,0xbd8,0x72194]
def entryAt9 : Array ℕ := #[0xbec,0x210721c465179,0x266938,0x4d118,0xbc0,0x181511,624,0x8d210,0x1444890f3cd,0x234721c5,1976,0x84c,0x93c,0x8cc,0x2127b4,0x1ed78c,0x14450d1642d,0x1585114342d,2032,1224,0x7215848119,0x721584d119,0x12046110,0x898,0x258950,0x24088,12,44,0x2205c130440f0340c02d,0x721a064151,0x988,0x54148]
def entryAt10 : Array ℕ := #[0x64151,292,0x149511,176,0x1be5ad,1852,0x65d5855d,0x15855c,1152,0x1ab511,0x17b511,0x16b511,0xfa3e0,1000,0xfb3b4,924,544,0x66d5a511,0x17656d56511,0x7b1e8751c8,984,0x8e0,0x2709924e8e2077c5,0x719be5f5,1796,0x93a429061e81dcf72d,1960,0xd5324,0xc9314,0x1c76f8,1773,0x5ad6356c]
def entryAt11 : Array ℕ := #[0x6f9975ad,0x1cf6f4,0x1fd73d,853,0xda354,0x6a15f56d,0x15f56c,0x15b510,1821,0x1c7694,0x1c16fc,0x511434ed,0x2b8a8259,0x33ca825d,0x881ec,0x851ec,0x8c1ec,0x5b150,372,1024,0x144421,0xb24,1348,0xb42cc,0x1c6561,0x284a0258,0xae29c,0x9d258,0x2a0a7209,0xa7280,0xc029c,516]
def entryAt12 : Array ℕ := #[0x65170,0x835d96dd,0x1b064,0x4e118,0x22c878,1076,0xd7351,0x2f8ba9,0xbe2edba9,0xba9,0x2edba9,0x82c,0x21d82c,0x290a3c,0x65150,1997,0x879,0x14c4e1183e0f1,0x9dd,0x9dc,0x968,1776,0xb22a0,0x14446111,0x144505,0x611444c9,0x7199b5a1,1440,849,0x1975f0,0x930,0x71996511]
def entryAt13 : Array ℕ := #[0x1de74c,0x70d96611,0x1845f9,0x196611,0x2ddae9,0x69196511,0x6594450d,0x42ce6360ca2fd,0xca2fc,1681,0xb69,0x2047b4,0x810,0x295a0e73919,0x223751,656,0x196618,0x65985511,0x2f3b81,0xa20,0x97c,0xbcaf1bbc,0xbf2ecae2a0,0x2a7939,0x42cd02fd,0x10b340ca2fd,0x1945f150,0x4f118,920,0xa7290,0xb84,0x350d0328]
def entryAt14 : Array ℕ := #[2016,1828,876,0x17c4e119,0x721c45613c4e119,0x13c4e119,0x1585113c4e119,0x46110340cd,0xe0378,0x3c0e4,228,0x804,0xa324e931,0xbd0,0x21d7b4,0x841e4,0xac2ac879,0x21e86c,0xf3350,0xd4300,0x54134,0x15053134,0xd1338,824,0x1af6056d511,0x2e0b52a0,0x8d228851f4,0x51116385,952,0x22885210,0xac8,0xac4]
def entryAt15 : Array ℕ := #[0xb3acbac5,0x934,0xa94,0x2a5a40,0xbd4,0x86c,1652,0x18c600,0xa424e7b5,0x24e7b5,0x1ee7b4,2004,0x286a14,0xb9c,0x25d948,0x974,0xb28,0x8fc,0x1ed721,0x8f5ed735,0x1cd720,1932,0x116420,0x42d09420,0x4450e42c,0x2277f1,0x89d,0x972277f1,0x6654450d,0x1996114450d,0x5cd4450d,0xbf2d9]
def entryAt16 : Array ℕ := #[0x15846111,0x1404d118,0x7217856119,0x11845110,620,0xa568e899,0x825d3659,0x5611845111,0x5811845111,0x11845111,0x5614c46111,0x5814c46111,1004,0x1c871119,0x72119,0x330c824081,136,0x180501303d,0x1d064,0x1d070,112,0xc02c,0xf0340c02c,0x2509022084170501303d,0x1d05c1303d,0x170501303d,0x6c1303d,0x3d0e8360c828074170501303e,0x94240882105c1303d,0x1d05c1404c1003d,0x5c1303d,0x1b0501303d]
def entryAt17 : Array ℕ := #[0x68190,0x55150,0x224721a064151,0x3b4c92a1,0x3cced324b12a1,0xf33b4,0x22464151,0x9622c89151,0x28ca225c962308a224851c86f1b06416c5414a,0x78151,348,328,0x19062150,0x5b148,0x224721ac64181,0x881d4721bc6c19054149,0x4911c,284,0x47118340c9,0x11c460e0340c9,0x46108370c9,0x1183f0c9,0x4b12847118420fc320c1,0x320c0,0xad0,0x8e2,0x2448e2,0x860,0x2286d5,0x13b4bc,0x5e5785854d5112a489,0x51122469]
def entryAt18 : Array ℕ := #[0x5854450d,1200,0x194511404be,0x19c5b1615112f4b1,0x511404be,0xc4300b0,0x300b0,677,0x839be5ae,0x17d5ac,0x785cf61d,0x1e15ad,0x108325,0x3b4bd2a1,1516,1345,0x197541,0x1ab65c,0x8f1f8,0xaac,0xb20,0xb3c,0x1cf709bb6b1a26056756d44482,0x64d81511,0x6057d5ad6756d44481,0x6b5815f56b5a95b511,0x157511,0x157510,0x188511,0x147510,0x1d573d7b512,0x1ce511]
def entryAt19 : Array ℕ := #[588,0x9d268,0xed324,0x511223e1,0x1444f5153e1,956,0x15851143489,0x3b4c9301,0x3b4c82a1,0x5614450d,0x5615752d4450e,0x15852d4450d,0x511434e4,0x51d4450c,0x10640cf23b4cb30d,0x10640cfd3c8ed30d,780,0x144431,0x30c881ed,0x230881ec,0x5ad443b5,0x1e156d56512,0xc01c9,0x9d23c881ec751c9,0x1a0511,0x68197561,0x15e5755852d47511434d5274911c40d,0x1444890c3b5,0x1975614651143356,0x52d4446cf63b5,0x65d7f53d4b511,0x16b5695852d4450d423b5]
def entryAt20 : Array ℕ := #[0x5614450d273b5,0x6056f5614450d27491,0x52d4450d4246cf63b5,0x8be1e7b1c66e59b5fd5a5614f52d4450f,0x127490,0x5314b511233f9,0xfe355,0x51944420fe355,0x719b065d4b5112348a,0x14651122355,0x16b52d443b5,0xa55,0x785c661d,0x27a9c24e81de1719875f7,0x719875f5,0x2959f9,0x2959f8,0x27898c,0x9ba499163e8e22b879e4705,0x1e4770,1936,0x21e7dc,0x280879cf72e,0x224879,0xa7280879cf72e,0x8e21e701,0x2aaa021e73e,0x24e90a4187a0773d,0x791dc704,0x1dc704,0x2788e21e791,0x8e1]
def entryAt21 : Array ℕ := #[1836,0x854,788,0x3eced301,0xd2300,0x3b4c9315,0xfb3d8ed2e5,0x3f8fb3b4c9301,0xc9301,0xfb301,0x14c510fe3ed,0x146511223ecd5326,0x48cfb325,1132,0x490fe301,0x46cfb3d8ed2e5,0x3ecd5325,789,840,0xb92a0,0xa8245,0x14450d3349d083b5,0x839c76f9,0x984,0xa9e927c1,1984,1985,0xad8,0x2b6aba97991,0xaba97991,0x5e96b56c,0x5e5725ad6356c]
def entryAt22 : Array ℕ := #[0x1795c96b56c,0x17f56944489,0x1a25e95b511,0x65d6256d44489,1204,0x63d44421,0x65d6b511,0x1e173da261d7a56d444b6,0x831e173dc55895b5114348b,0x17d5e96b56d444b5,0x6896256d56511,0x6897a56d444b5,0x5ad44421,0x11e420,0x99e0c7ade1716,0x14d52d4450d3b440f43b4bb2ba,0x1023ecbb2b9,1453,0x8760e6f9975ae,0x1e177d975ad,0x9c4,0x271940,0xa10,0xa6e799a9,0x8b8,0x894,1944,0x964,0x25c964,0x14448d,0x5111544a,0x51944355]
def entryAt23 : Array ℕ := #[0x14651117355,0x875,0x1545112e49117429,0x51123369,0x5754448d17405,0x14448c,0xfe3b4,0xed374,0x12345c,0x16b511173b6,0x54d4a511384d11c4650c3b5,0x5110c3b5,0x14445d0c3b5,0xed3b0,0xda355,0x14a510fe3b5,980,0x117454,0x83546512,0x1635614450d,0x5e163511,0x1a865d5b511,0x163511,0x1585454450d,0x7b5e156d4450a,0x65d5b511,1736,0x2738e2,0x108414,0x87c,1684,0x87dc7695]
def entryAt24 : Array ℕ := #[0x273701,0x21f71d,0x8fa1f809f6791d86fd,0x809f6791d86fd,0x1ed781,732,0x165510,0x3b4ae2a1,0x8c220,0x97230,0xd0301,0x30ca81ed,0x2a097259,0xcf30097259,0x318c32a0a225c96231,0x14450d274911f341,0xed390ae2a1,0xcf2a097259,0x340a8259,0xed3accf32cc630ca8259,0x25c96230,0x340b92a1,0x110428c02b9,0x2588c220,0xc025d,0xa827c,0xed3a8ae2a1,0x30cc02b896221,0xc0259,476,0xcf300,0x30cae2a096221]
def entryAt25 : Array ℕ := #[0x30cc01ed,0x3d4c02b9,0x300ae259,0x33cc0259,0x1043b4c02b9,0x16857150,0x1b464151,0x1745414c,0x1745a150,364,0x1d8741b0671905d151,0x1905d150,0x48917335,0x51117421,0x5113648917401,0x2a78c1,0x2af9cd,0x2969cc,0x2959cc,0xaf2bbabea2a5a95a2e7c9cd,0x273929,0x10c420,1180,0x52144489,1072,0x122478,0x5114349d,0x51143421,0x2037b5d96dd,1757,0x12548918418e3359,0xe3358]
def entryAt26 : Array ℕ := #[0x6295b511,0x6297b56d444f9,0x1444f8,0x2a08ed,0x15b511,0x8ede17657b56d444fb,0x17b56d444f9,0x1b2511,720,0xcc318,716,0xc62d0,0xc62cc,0xa1c,0x158511434bd,0x511434bc,0x51122409,0xb0aa7a09,0xa08,0x2a7a09,1741,0x1cc6cd,0x21e6cd,0x3c8f0330c3308c02d1,0xc02d0,0x7857a56d,1780,0x8ec,0x1bd698,1688,776,0xc22b4]
def entryAt27 : Array ℕ := #[0xd32a0a71fd,0xa3258,0x324c029ca0259,0x3e0a829c96202,0x901f0,0x96200,0x310c029c,0xa829ca1281,0x2a0a727c,0x85208,0xc0284a0259,0x9f200,0x300a1281,0x324a829ca0259,0x358c4300a7259,0x324c029d,0xdc36cbb2b8a7259,0xc9300a7281,0x430ff36cae29c9f25a,0x9f258,0x2a0a7258,0x1022a0a7284a025a,0xae2b0a3258,0xa829d,0x300a7259,0xd02a0a7259,644,0xc3308c02d0a728085205,0x88208,0xdb324ae29d,0xa728d,0x340b328d]
def entryAt28 : Array ℕ := #[0x26c72171,0x25872171,0x28c72171,833,0x59944430eb33e,809,0x14437d,0x430eb33d,0x48917329,0xfc3d0e8380d832099,0x2b0a8,108,0xc82e0741905d,0xb82b0741905d,0x1d05c,180,0x711584e119,0x721584e119,0x116420ee385,0x825ae669,0x511414590d385,0x10d420,0x14442d,0x5110b3b9,0xd7350,0x144504,0xd4265,612,0x2a9879,0x219820,0x820,0x2bcae295a05]
def entryAt29 : Array ℕ := #[0x29582d,0xaa695879,0x295879,0x841c5,0x841c4,0xd4259,0x93e466b9,0x96239,0x96238,0x300721c5,0x258721c5,0x238721c5,0x5614c,0xaf8,0x122474,1140,0xd72b8a8259,0x2b8a8258,0x350b02b896152,0x2588e151,0x96151,0x8e151,2044,1996,0x72151,0x23872151,0xa927588a1e7ce,0x9ce4f879,1992,0x8e1c453138460f2,0x7114c4e1183e0f2,0x118440f8360cc320a5]
def entryAt30 : Array ℕ := #[164,0x2949e195,0xa527896195,0xa4677969,0x24888dd6751,0xa4e909dc,0x9564e879,0x1d6750,0x2bca829d,0x2bca829c,0x1183c0ec330c9,0x460f83c0ec330c9,0x118440d8330ca,0x461103e0d8330c9,0xc02d8921c9,0x248721c5,0x1a446111,0x17e56558511434a1,0x144460ec3a0d9,0xee33c,0xee33cb6259,0x71d44506,0x22987a17711,1808,0xee389,0x144484ee389,0x21d65d,0x51141351,0xbe8,0x2a39cd,0x1ae65c,0x197610]
def entryAt31 : Array ℕ := #[0x8a5eb7a1,0x1c46b997611,0x7b5ae65d,0x1975f1,1520,0x6b997611,0x1ae611,1600,0x615444fd,0x68559511,0x3b0c82f07d,0xe8360c82f07d,124,0x19846111,0x6919846111,0x7219846111,0x29fa70,0x2e9ba2e6a7e,0xb1ac1aea9fa71,0x2e8b65,0x96c,0x900,0x2c9a9d,1912,1884,1804,0x1af610,0x21c611,0x28c931de6be,0x76daf611,0xbc2ecb62c8ae2ac96255,596]
def entryAt32 : Array ℕ := #[0xae2ac,0x1d371996511,0x1c665984511,0x65984511,0x26690c,0x90c,0x779d35f9,0x1ef779d35fa,0x196610,0x21e659,0x87996612,0x825c665958512,0x17e511,0xaeab59f6647fa,0x19f661965e56458d444f1,0x6a55c511,0x6917e511,1625,0x68d96511,0x2398de358c621841f97b5e979d,0x211635,1589,0x25879151,0x79151,337,0x1715614450d2242ce62fe,0x42ce62fd,0x17c56144461103a0d9,0x5f144461103a0d9,0x56144461103a0d9,0x144461103a0d9,0x5e15851118441003a0d9]
def entryAt33 : Array ℕ := #[0x51118441003a0d9,0x93e0b74d,0x2b7a7a6d9960a693,0xae4,0x9d2739a62186a047b5,0x2769d2739a62186a047b5,0x2739a61a811,0x2739a61a812,0x21a810,0x71da365d4450e,0x1c768d97649715814450e,0x29ca6c,0x511434dc,0x17e565444a1,0x2588e17d,0x2908e17d,0x360ca2fca417e,0x2909617d,0xbf9,0x196565444a1,0x68d966354450d,0x1856057e5c544489,0x63585511,0x1a4615815f944489,0x19656558511434a1,0x565444c1,0x1a3565444c1,0x144489,0xa8290,0x510d0302,0x87a1d65d,0x9ca6887a1d811a965e]
def entryAt34 : Array ℕ := #[0x1a965c,0x108341,0x21e858,0xb80,0x97d,0x874,0x875d265d,0x19762c,0xb5ed6b52c2abaa99b2,0xaa6719a5,1865,0x288749,932,0x2f9bcaf1bbd,0xc06f1bbe,0x65d59511434c1,0x51143489,0x16356155511434f113441,0x1a365d59511434c1,0x6157751143441,1216,0x130488,0xb02afa41,0x565444a1083f1,0x1083f0,0x360ce328bf2ecae2a1,0xbf2ecae2a2,0x338bf2ecae2a1,0x2a08e211,0x2ecb22b8ab2a08e211,0xc02ecb22b8ab290831c85f15a,0x8e1c85f159]
def entryAt35 : Array ℕ := #[0x238831c85f159,0x10b340c02fd,0x1715112242cd02fe,0x340ca2fc,0xd02fc,0x20c721945f151,0x17c5313846111,0x5f14c5113846111,0x1584f119,0xe9398c72ed,0xd031c,0xe6360ca2ed,0xca31c,0x42ce62ed,0xb50,0xd8350ca29ca4211,0x29c96211,0xd8338ca300a7291,0x360ce328be2a0a7291,0xca300a72908e211,0x328be2a0a72908e211,0xbdc,0xd8350ca2a0a7291,0x420d4341,0x18551141488d4343,0xd4341,0x488d4341,0x29ca68,0xdb350bb2b8a829d,0xdb360d4328bb2b8a829d,0xa72907217d,0x2908e2107217d]
def entryAt36 : Array ℕ := #[0x2387217d,0xa7290962387217d,0x29ca42107217d,0x7217d,0x8e2107217d,0x7217c,0x328c02f8a72908e1c87117c4e11b,0x1c45f1584e119,0x7117c561444e119,0x5f1444e119,0x1c87117c4e119,0x721c45f1444e119,0x7117c4e119,0x1585313c4e119,0x721585313c4e119,0x5613c4e119,0x3b0e8360cc32075,0x350cc,0x20b7b4,1657,0x5c16e511263cd,0xf3380,0x4a126420f3381,888,0x565444c1083cd,0x1443cd,0x126420f3381,0x51114379,0xf33c4,0x5614c4e118440f1,0x14c4e118440f1,0x1605614c4e118440f1]
def entryAt37 : Array ℕ := #[0x5814c4e118440f1,0x23774d,0x300bfefcbd9,0xc02ffbf0,0x2ffbf0,0x10e3ccd42a1,0x420f3351,0xf3351,0xaf6b8a65,0xa6690a38,0xa9e989ce60979,0x980,0x1e4721c4,0x939de74d,0x1d7758,1760,0x24e745,0x93a4c76d,0x9825e96e1c801,0x2907b5,0x871,0xa428f7b5,0x26096e1c801,0x800,0x721c465179,0x71178,0xa9e60939,0x1c85e15853119,0x721c45e15846115,0x721c45614c4d119,0x721c45e15853119,0x7213446115]
def entryAt38 : Array ℕ := #[0x7217846115,0x7214c4d119,0x1c87113446115,0x17846115,0x1c85e16053119,0x721c45e16046115,0x721c45814c4d119,0x721c45e16053119,0x84179,0x25884179,0x961e5,0x841e5,377,0xd4211,0x9b258841e5,0x9b1e5,0x26c84179,0x5113a3cd,0x1083cc,0x511435093a43d,0x10f420,0x21e870,0x21e6bd,0x300b6258871c9,0xb6258871c9,0x871c8,0x6b94450e,0x5a54450d,0x6b9585394450d,0x302bf5,0x2fdbc1,0x2f0bb9]
def entryAt39 : Array ℕ := #[0x3ccd4301,0x53134,0x21c54135,0x54135,0x1c36ec,0x344ce301,0xf93b8d1339,0x2949ec,0xa50,0x872096ed,0x1d06ec,0x825d16ed,0x21c825,1896,1856,1298,0x6d181511,0x1bb6e981511,0x1bb6d981511,0x1d06bd6d512,0x825ed6ed81512,0x16d510,0x144458e12a2,0xb52a0,673,0xf33a0e1364ce2e8b52a08f2348a216,0x300ba2d48f2348a215,0xc12e8a82608f2348a215,0x8f2348a214,0x2e8b52a08d228851f5,0x228851f4,0x511223cd]
def entryAt40 : Array ℕ := #[0x8d22885210,0x85210,0xb2ec3a41,0xb2c,0x2c3a41,0x298979,0x2c4ac4,0x2dcb3ab3ac5,0x2dbb3ac4ac5,0x2ceac5,0xb72ceb2eb3ac5,0x2b2ac4,0xb8aceac5,0x2e5b8aceac5,0x2d0ac9,0xa98,0x2a5a30,0x2d2b02a5a42,0x2d2a95,0x2d2b3ab1a95,0x1ed745,0xa428c9924c7b5,0xa96648d9,0x2efb35,0x2efb4d,0x2efb49,0xb1c,0x2d2b15,0xb4c,0x2d2b41,0xb7ed2b15,0xb14]
def entryAt41 : Array ℕ := #[0x2d2b35,0x2e4afd,0x26f991,0x26f990,0x6d9af69c,0x21c74db669d,0x791e2775d36d9af67595645,0x67595644,0x2067e9e474db6675,0x1ed74db66bda7655,0x7b5e4789d36d99d645,0x19d644,0x1af674,0x74daf655,0xb54,1752,0x195608,0x182600,0x191608,0x6559163182600,0x1c86d9af6096d511,0x7b5d3721b66bd896096d512,0x51122459,0x511224590f3cd,0x137488,0x511374890f3cd,0x122458,0x9a2608d228851f4731c8711bd,0xb44,0x945,0x939,0x26f7b5]
def entryAt42 : Array ℕ := #[0xa41,0xb9edfa42,0xa18,0xb30,0x28aa18,0xa2a86a15,0xa2a86a14,0xbb0,0x9cd,0x273949,0xa868aa1a5d949,0x28aa1a859ce5d949,0x94a,0x27394a,0x290949,0xa4273949,0x286974,0x273974,0x2e3b09,0xb08,0x28aa1a859fe739be6495e4f91d,0x95e4f91c,0x26493c,0xbaee1b29,0xb60,0x252849ee7b5,0xa4286a16739ae6495e4f8ea137b5e472a,0x1ed735,0x8f5ed721,0x24f91e3a84e057eded791,0x2528cdee721,0x2909ce6493ded796]
def entryAt43 : Array ℕ := #[0x95e4f8ea137b5e4729,0xab6909ce6493e2d7b6,0x8d8,0x25293e478fa3a84dfb7b9ed791,0x2739924f7b5,0x273949ee7b5,0x350a8279,0xe6350a8279,0x29da26809be5a87a096ba,0x1585494450d0b421,0x4590b420,0x1815614450d0b421,0x158511434590b421,0x5614450d4142d09421,0x158511435051642d09421,0x10b424,0x6b98d51143422,0x14450d16421,0x398e1350,0xe1350c02bd,0x42d093dcf3398d4301,0x4891642d09398e1351,0x5614450d1642d,0xe6344,0xf3384,0x4890b3ece6345,0x9e234721c5,0x2989e2608d228851ec731c8711bd,0x731c8711bc,0x8d228851e8731c8711bc6c19461151,0x228851cc721c46f1b061151,0x65184]
def entryAt44 : Array ℕ := #[388,0x8d1c865151,0x234721c465151,0x8d1c871151,0x8d1c8711b865151,0x939d6513,0x1444dc,0xd4344,0x46114,0x12046114,0x11845100,0x5914c521404c1183c0ec390cd,0x14c521404c118400f03b0e4350cd,0x138460ed,0x16056138460ed,0x10b399,0x14450d224450e42d,0x122438,1080,0xaa0,0x94c,0x25c8a9,0x8a8,0x779965d54450e,0x1444c8,1220,0x65974511,1188,0x1b1511,0x1845cd4450d,0x300bf2d8,0x1645614046111]
def entryAt45 : Array ℕ := #[0x5614446111,0x591585114046111,0x1845914046111,0x5d1645614046111,0x1c8561404d119,0x721a85e15850119,0x6a158511404d119,0x1c848119,0x1c85e15850119,0x48119,0x218721584811a,0x561444d119,0x1c86a174561404d119,0x1584d119,0x721a8561404d119,0x174561404d119,0x4d119,0x5614448119,0x1c85614448119,0x1a8611404d119,0x561404d11844105,0x5e1585011844105,0x5612046111,765,0xb82deaed,0x24e87a0974d,0x21065161,0x254934,0xa3656899,0x295a428e899,0x295a3656899,0xbf2a1]
def entryAt46 : Array ℕ := #[0xbf2a0,0x234841c865161,0x94234841c865161,0x8d1c865161,0x7211845111,0x14c46111,0x94234831605611845112,0x1605614c46111,0x94234831c85611845112,0x26c94234831c85811845112,0x14450d2b421,0x440f0,0x8720c53144461103c0e8360cb,0x51118441003c0e8360c9,0x53118440f0330c9,0x46110400f0330c9,0x501184410c3c0e8390d8330c9,0x1184410c400f03a0e4360d4330c9,0x1c851119,0x7218c56119,0x46104,0x721c458119,0x1c856119,0x51119,0x1c87118c56119,0x1c858119,0x16056119,0x7216056119,0x721c456119,0x1c863119,0x1c87116056119,0x360d0330c8]
def entryAt47 : Array ℕ := #[0x360c8,0x14c511404e1304610c3c0ec3a0e4360cc3209022082,0x360cc3209022081,0x9022080,0x3ccce301,0xce300,0x126488f3329,0x144499223cd,0x3a0d8330c824089,0x410cc32091,0x3b0e8380d8330c826090220801a0601303e,96,0x74180501303d,0x9022060150501303d,0x1d0601303d,0x230801c064,0x20064,0x1c064,0xcc320b4230741c065,0xcc3208c1d065,0x320b4230741c065,116,0xcc320b42908c1c065,0x23064,0x8c1c064,0xc82f0b42307c1c065,0x8c1f064,0x7c1c064,0x8c220801e04c0f0380d025,0x601504c0f03409021,0x1804c1203d,0x4c0f01d]
def entryAt48 : Array ℕ := #[0x9020,0x9c250902205c1504c0f0340a02408006,0x5c1604c0f0340a02405009,0x130400f034090180501003009,0x1303c0d0240801803005,0x130440f0340b0240601403009,0x1403008,16]
def entryAt (i : ℕ) : ℕ :=
  if i<768 then if i<384 then if i<192 then if i<96 then if i<32 then entryAt0[i%32]?.getD 0 else if i<64 then entryAt1[i%32]?.getD 0 else entryAt2[i%32]?.getD 0 else if i<128 then entryAt3[i%32]?.getD 0 else if i<160 then entryAt4[i%32]?.getD 0 else entryAt5[i%32]?.getD 0 else if i<288 then if i<224 then entryAt6[i%32]?.getD 0 else if i<256 then entryAt7[i%32]?.getD 0 else entryAt8[i%32]?.getD 0 else if i<320 then entryAt9[i%32]?.getD 0 else if i<352 then entryAt10[i%32]?.getD 0 else entryAt11[i%32]?.getD 0 else if i<576 then if i<480 then if i<416 then entryAt12[i%32]?.getD 0 else if i<448 then entryAt13[i%32]?.getD 0 else entryAt14[i%32]?.getD 0 else if i<512 then entryAt15[i%32]?.getD 0 else if i<544 then entryAt16[i%32]?.getD 0 else entryAt17[i%32]?.getD 0 else if i<672 then if i<608 then entryAt18[i%32]?.getD 0 else if i<640 then entryAt19[i%32]?.getD 0 else entryAt20[i%32]?.getD 0 else if i<704 then entryAt21[i%32]?.getD 0 else if i<736 then entryAt22[i%32]?.getD 0 else entryAt23[i%32]?.getD 0 else if i<1152 then if i<960 then if i<864 then if i<800 then entryAt24[i%32]?.getD 0 else if i<832 then entryAt25[i%32]?.getD 0 else entryAt26[i%32]?.getD 0 else if i<896 then entryAt27[i%32]?.getD 0 else if i<928 then entryAt28[i%32]?.getD 0 else entryAt29[i%32]?.getD 0 else if i<1056 then if i<992 then entryAt30[i%32]?.getD 0 else if i<1024 then entryAt31[i%32]?.getD 0 else entryAt32[i%32]?.getD 0 else if i<1088 then entryAt33[i%32]?.getD 0 else if i<1120 then entryAt34[i%32]?.getD 0 else entryAt35[i%32]?.getD 0 else if i<1344 then if i<1248 then if i<1184 then entryAt36[i%32]?.getD 0 else if i<1216 then entryAt37[i%32]?.getD 0 else entryAt38[i%32]?.getD 0 else if i<1280 then entryAt39[i%32]?.getD 0 else if i<1312 then entryAt40[i%32]?.getD 0 else entryAt41[i%32]?.getD 0 else if i<1440 then if i<1376 then entryAt42[i%32]?.getD 0 else if i<1408 then entryAt43[i%32]?.getD 0 else entryAt44[i%32]?.getD 0 else if i<1504 then if i<1472 then entryAt45[i%32]?.getD 0 else entryAt46[i%32]?.getD 0 else if i<1536 then entryAt47[i%32]?.getD 0 else entryAt48[i%32]?.getD 0
def usedBlock0 : Array ℕ := #[0x840400f1c0289005ac044a,0x800496000a0020c3812380,0x94400811b540ea18086102c1,0x91444231040e4a0124182238,0x438400081e1082298036062,0x51190e406a3c1043f1239100,0x414400b122244209364410c0,0x994d068885a308080022065b,0x1a11491da064409000049d40,0x500a300a303449a820048000,0xd5c2083423051a1f05024151,0x9c0b33889061010808ed4034,0x801f01900394830b411c0100,0x2610720c2049c29020903063,0x2b0de453b11c0ec20044840,0x6d79205118126ac08c2109a,0x2b4084400881d4441c513814,0xc3210b4818889a110407450,0x404140ac021148480100000,0x2041c0615821810248b5b665,0x2a042100340800400a43db53,0x3a84e0001e01801c8822020,0x200804208000031022804400,0x908704a800040ca40aa520d0,0x625840804200a2960a427003,0x1010013a019052608c903a26,0x28d100268d180402080c0b00,0x21321d40000108052e48012c,0xaa01010220301b9c24846c0,0x48c02040020b223002040804,0x22040400231940001801088,0x384a55135400880223488421]
def usedBlock1 : Array ℕ := #[0x4440c184a870c58804120010,0x218994016c08080240207103,0x48005a33681e1228011e4016,0x10102103003920002081481,0x8001a40083303000a4894702,0x640824225210c25910214729,0x8040181a81c402000b263012,0x451620409008c52204a28814,0x88112d1490982000006a8010,0x108c82858025219944488c2,0xaef0002242ce2a0694555770,0x3904446120b09800108746a2,0x60043a0000b0225b0a79600,0x422a0926c70220c10d4a20a0,0x2214510104100700028408b8,0x5880068e20020020a2783144,0x86023c40080400194402404,0x4080b0122e98a140058004b2,0x81198827113200872047d,0x1284044b82084c13f28640b9,0x4402090d8004021293142c24,0x1b10189c1dec022101210881,0x21060c2188b91728a3124a48,0x42031085850a07289901490,0x111c20482001100611b10c44,0x4104585c0086534a18058b20,0x22f0940036236c100800a3,0x8020001401ac25080880406,0xc480dca00450c9470252100,0x91e81095da043e6426200606,0x4a54993101c488ac060073b0,0x307e06800a2009428034c233]
def usedBlock2 : Array ℕ := #[0x80ce2a074140c13b23c3d2af,0x220468df082b0040409c00,0xa65081aa21006892443d023c,0x840120d5606a0441bc802614,0x70624408c1d153d25cca912,0x244210212780204430b12022,0xc8001801ecb28d203d98c140,0x402401840420686a09789188,0x7141102846a059353076083d,0xa3bd700440a130020a306dc,0x8057b1458cda520362001342,0x45a91212c84a212e99cbc2cd,0xc4b141341490041a2600488d,0xbf489234c305d90d1008eb92,0x8498217087a824d3f488bc0e,0x248a2a8a083e26544268d9a2,0x4402809120a5484c85ba8da0,0xd8911846df4c74402d8085,0x3d8f34c50a230055992c8141,0x7dc1067cea4075c968c36700,0xfa6141960c1535725081a0c,0xa0323533e0a22006411b05bc,0xb02035d89318d08412208b02,0xddf3446a86244a5a08087304,0x247ce0953994296486442405,0xb84b45e2b0b497c07b36011,0xa308142024824b28cb8a1000,0xd428a1ebd91af1a9efa5124,0x2976276ea0f004540dfe05a,0x80908c938305b01127ca3048,0x6b042e413432fad68c3dc5dc,0x24b601cd534f04201312cbb]
def usedBlock3 : Array ℕ := #[0x7414931a06af364684082d79,0x1b0ceaa2ca12566a0a2df4cc,0x8fbd030c1c586946f76c108f,0x78512aeb28e45cafc45342c4,0xc0e30fae901a61228832a29b,0x1a106069906c533826c90388,0x7050c318d76dbdf1a94a81e1,0x2859e841a6a2c80b0dc12883,0xa436c75d2606f48159c50022,0xb3306111a100d096b83ae40e,0xa19a63704e7bd0ac07d38d2,0xc26909000c0a380150d13031,0x440c8e62204cc9040545426b,0x69880c0b56a386296a9435d0,0x40121a7bd44846e0b892835a,0xd20de2af91070161099c2d06,0x8ea34046b650c081c3c4ece1,0x27098ddac3e1e56533bc6605,0x75a017624a4d17817c08b885,0x2a40b0952ac98290902cd404,0xa013d353d032a3e8be0e86c0,0x738acda65d12a40296d078b4,0x42a78ab453066dbda7877822,0xf9d00ea68100028a4614a481,0x43c800e1008245062a01e460,0x1896900b051480f3016a01b2,0xec383c2064140d8034001238,0x52f7da04f6e0c89f4bb85060,0x88a5ef608ea1ba344b66e4c,0x8aee99ec30d7a4438665a9f9,0x88a0de14a0cc0e43fc0da5af,0xe3ece2c520773d1ca390f037]
def usedBlock4 : Array ℕ := #[0x72c1003f0d52ceb4e073c8a8,0x2cae1cad889a18e262c74b58,0x221e0bc2cc4657a7a205d08,0x2d7228bb89d4b68fe6e0380f,0x2704432394b0cc626d3c832a,0x6a9939a370e37d8735d016bd,0xd2050899eabd0a22c0686340,0xc25c0d2672377102a1b26b16,0x28b86448111a4f3d5582a24a,0x60c0003f482210e56fdbfd05,0x5382f86b01184a300138143b,0x905756e492aa3315484d091,0xcd0050c2e104998a61a2398b,0xe0ce4049f9bfe96c4c860119,0xc0dc3d9550c384d32da98084,0xa106bc809300040ddc0210fd,0x56202b1867cc4c09d368e93e,0x5d0f7bfac459048e050910d3,0x8fc89111e0222506002118f,0x7416a01b451b0124d4c9ae22,0x3e225324e8c7148ac2e9684,0xb400833f481d028494661680,0xa4145816ab9a011dd890e602,0x36b1869c403e00b0c7b68742,0x1524894b2e9185e18c2ba04a,0x56dd1009f23042ba3e2bafb9,0x7b4441694d88273e92205a6e,0x40c4fc7095e1a341786e8b2c,0x69aa5b6ca90282104ac73d43,0x1f2a710e2e53a820abd1b0,0xcaf3a8a70e568dd65d180986,0x5e4c175be650175ae9094778]
def usedBlock5 : Array ℕ := #[0x30ce28c5697291bc8820f922,0x8eaffda4b158a2173643c38e,0xa3710c4c62264c40033303f,0x3c3a86db626d158808c24646,0x15c5d74a5ca398062cbd5d88,0x26ce99b2fdf96349c1ab2a02,0x88fb663bc8a2ee9c4f1e675c,0xa8ca85711a1e363389201d9f,0xb35de0fdc5a282b92209a044,0xc090608f201480040ee240b8,0x5400cc4b19305fccb8a9b185,0x9122ac2201049280f9a4a858,0x22ed7139758e07100655b2c4,0x844a1621c1d02121bd0a7378,0x4706381810a8e47981058268,0xdef1b3e15b28183322fce083,0x8c82bda40b01241ed4e73bb3,0xc51028154edb240cc9386e58,0x6c85132da086e615d8528999,0x1527a8affedd841970c9067d,0x8a5c95bb7d104a2d4ca039d3,0x10129194b3348023ca6014c4,0x482ffb9a66c2ba210d5de34d,0x3060df19cbd8ecdab6444f7]
def usedBlock (i : ℕ) : ℕ :=
  if i<96 then if i<32 then usedBlock0[i%32]?.getD 0 else if i<64 then usedBlock1[i%32]?.getD 0 else usedBlock2[i%32]?.getD 0 else if i<128 then usedBlock3[i%32]?.getD 0 else if i<160 then usedBlock4[i%32]?.getD 0 else usedBlock5[i%32]?.getD 0
def usedValue (i : ℕ) : ℕ := (usedBlock (i/96) >>> (1*(i%96))) &&& 1
def usedLookup (z : ℕ) : ℕ :=
  let x := (z*1056788857351635175+356119179709531897)%2305843009213693951
  usedValue (x%5887) ^^^ usedValue (5887+(x/5887)%5887) ^^^
    usedValue (11774+(x/34656769)%5887)
def identityBlock0 : Array ℕ := #[0x20400150e2b00075000000a9ca78000000002980062dd12002ea000cac0dec2d59e9116c006c2000644000000969fd3e94fe67453f5cf6a79aa5fb5140017c8b780020ad3c0045b0000017200040800000000fb974b995b500082a7c800000b0c00000000001b07e7a2a0019100078c6b0000000000000046cffbaec608000000012cb09,0x7434eb8100025b00000390eb54bf48bd78009afda0004067121b8e678f000000000000000005aa270000000000044c000001ff000000001e27e10e80000000171400000c272d400481000003b80000016d4002b7bd4001be787000000004c657e000000650000000027007e0001280000112c0010d000000003b579d76c005fd,0x1e480046a09067165854ea400392c2c000d30ed2ac4642fb8fc4e0019c1bf8000001ea1b8000321f8670008ec00000000be800000782001c565e046fa28c21e80060360ad3afa0013c400000d645d9b7d88040356e51dc000000004d96d6000002f98988b00032d001a275561300000000000000000000a763e0002e80097000000000,0x105f7aaf048c6880021a0013e80000018c001912c15e7e24004ec8387e4000003e0000002f5000474003fa0002980026117d3300000000009400000001c06f8af6000003c64c90000000012100014f5e8008e4b29ed00080e0022180000000000111000000000007a43d40069382b5c03b80071354c0000000067ffda3fc49e2b9f800,0x2e46ea0000000076fd5164c002ac56c00000000e46e96af5b8000001cfc59000ddc5d693ffa003001bd00026800000f7c000ad098e98000006c2000002fdacd1b03004513aec800000000001834003a800000094000000000d780000000396800a94001538000003900024f7ec00121537001258000008d0002d380000000111755,0xc23ee0000000f58c4002e900008c00000000fb00038a907b95069dfe320035d785caa0032b0898820d4000000bfa3db4800000b237ca8900000050800000c742ac17fa0d2400000da4000000006f8000000805c60016c80067cde7143b300021590933000000000000016fc9a12c3f142f18636001850000002a60038bcbb62fd3c0072f,0x20a82ee7ce3ba13d01354b00124400000000001db1d800136db600020a528000002a04780059a00000086274000003a40000014b00000000000366ae1000ac400271001addd4000b40000000c40000000000027b1754c00000043d3b800000000ff0003f80000016451e0032e800000000000000017f7a86950017c1cd7b90012936f800,0x802000facf60005cc0057300054f12f3602200084c24d7d9035bb81f40003550000011f4007296d46c80050b00014800000f5e0025aa5f000d2af00009a3fa8000780000000010f000000000dd0c61cb21000c3edc94f48e7ba0005a8ae000bc4b47f9001a700000000000324000001f744a00006e34c00000f2fce400000fbb8cb701ad,0xa438cdc00ae18ea1c006b50000021c7350e1be800276c82000000fc5f60000018b0000000006800061400000001cb00000000000087800b2a16800686c04000004b1000c8ff05bfa14003ea2b700004835bcb0013034880016fd800065fc3f5a79c80000084338000000104006253585afae80090c52e3f000000481497ac000aca60493,0xb612fc0000048c0008a646ca906c000000005d80000055846800000000000c45b69f80000000056f0e6ce8008c131930800ba46747f0000cc22e9b11fd6bf8800612000e6c0004879e17800000000001bd80000152f04800001b2a8f3097d600000307000130003dddb00000000000102e0f0000004e5402c37f8a7b2d8005848f7132ea,0x3000003d00000191800000e4142400000c8acc40000000149400000001fe74b19800000000000000002b38000005f000775c79ba8e600075fbb4000000000000036ba7800262c2e00000139000000000007e2990001ae800fb3319a1d3e7bc0000067a00060f29000001543b700000140000000376000000000007e8003c4b4485000245,0x371ebeaeb1feaa0033fb5e392001f7c9eb9c0000021f000002303718287c95135f00000000000000000000006bc29185cbc23e00170dd8c5018bcfba9a74c5be90000010380066f724000b528072c500001d3001fc00030778c36487000c59b757739b000000000008e423d9e00045abd0002e6d6400045800000002db80000000000064,0x17d97f000e816a054800e20270000000000031f000accbf764800262002ab0000004540045900178745800ab7e4400000001479ec1bf0010cfd2f010015a400000c5e000a90004fa6ee3fd340006f00000078600242800000000005a55e40000000022cb535df62994000000000000019c800f50cf05b36b000000f1ffc0008d04c867,0xedb0db80143c0a0000055f00000304800e4e003a4267a5c0031c8e5ecefb8005aa410000002cc89e002b57b40000009e2c40bb782d3000788003aa80bd90003c77eff877d7430f200127005f0c0000000dcf800147400000000dd00027000000138850db8003363f1746000538000012c2c95f1082c73cae4a340000004bc000de400000,0x18a0956e7001387028770000001bacf000000a780000000086800000002fece4d98c9c0055300000000626000cf0d342fc1d33800471000db80016530ac333ad823c9fc1a0e78fda04c00000928003a2000f29b78a9cc6000000d7c09000000000000010fccac6a00000233000d6cca000000fc6958000000009b400481,0x9c20000017d0000015f800d8a0031bd480018d8e0800e702da2b021000000ab96899e000000005e60014472aac400000480366dc56596c000a48005d70000000000013ed6660163000001746a6d8000298800a921c8000000aa003de3695858e199cad0000770e73bf780000187e158001d6ef60000020f0005226c1ef843ac89934d800,0xd02001138004de48580f4a0000000000056000000026d2837c003b1000000908000012ef61cb8000ea5530e7ac5ed21c508000000001be0019fb6b503001ee400000001084000000000000000047200171489001a9398437b32da400000001ab2d02058e5731257ac540e65ae0cc9dd50754800398233185750000023c8000001d4000fe,0x87800001bd8007fd00021397800dd6003894af000ea2eabd800139c000c60001d0ef000f4e000fb0000015240022f001a77cd2d70000019e0990000021b8003e92a27f800a3817b71e340004ac0059e0000010e8336e891f204390007400054c0007e3889f4556002b155400000000000a28000001c347c001990001a8002fea81,0x12500022a00005e58be167a00301000bd0000000003276c5e24080013e0b6800ed00000000026f1e400000d020021842c001d9c9a800000003ce000001d3e82800000bd342000eb187000000594ca89e7d3f9aba2120007998800030b07dc9a7d627001b0000000000000000004ac0012d800dc24c0756f1000efe03000896194006bc,0x8388c400000805043a88005d476d722940013e215800001d1d5d000001a680000000000000000668000000000018e800701fe47940004b42737d25800a8c003043720000000000000000000000001b52dc8003b2a540013a0000000000000124c006e8ad4b48006a60000000057460c00000000000000006b9924001800007be0000076e,0x910358000000015b00019e000000000016b530800000003fd16c00000000326992e81a3800001d5000218c32000001957d0000000469ae76800749416a81e5136d87c7c00000000003bc0007840001c0008ed25eaa000cafca400000000002f5663001ce00033a0015d8000000000ab7300051600000000cee00000000000002cdbf2,0x26c26000000fb80000c90668e8b2d04b16ec6bfaec15a3760facd7d0017a00000014e0035ae6798800000000e6a00093000a3e000007207b673800000226000000000000018b52500005c00000e0929400000000001fa80fe34002cb259549f9c007fc000fc80004f0000000df137e4629379580008e800000001da8007ae000dec1bfeb,0xda80000000191000712001ff02980000163842000000000002d5000878e2dcbc1fd9eab40901894000109fd9d71d80000015f00025700000392800168530000007d4000b0c5a00000104db1d10002f2000001a49b300075e0011a40c000003734e13fa69c006110000011833d00000000000c24f6baf000e3565853000000000e8a58,0xe8c000000000019ac26000df1b182fd0193c0000023f000002820005f5b240061884e6cbab00041e0017c0440000000000000000000314efe0036a9c524ccc4000a75552eec68000019fd8700000000000000eb436ceb8ac50600185ce13c6cb8007b8000ef8fe59254f2937c80052800000163018a4400259000eb400000ae9d39b49cf,0xf07f8c00457eac00000135001e809e000584ba400000b4717000000ee23280046dc5b24a9f8dcfaa003740002da003ea4a816e002704b125e000388861b15eb3611400088800000000daddd000e320002d2b0000001e47bc00000000077ab6c60007356e23e6380000000005480000000000000c3400000000b307884436c00000016800,0x4896a00029b800d95dc800000d4398c00000476359478007e200000268a05e24a60001d1c50dc427001852c4000b49d740000083839c00692d2deb42fefc000019121dfedc000000002dcee0bc3b1000000006d9000000002bb001ab5d300072600316ac9402fdc000b1000b834c323085cd29e800bfa47d3ed379d9524005c7,0x274e792c000001f81802806f278719897000f6c00000eba1f4000000019951dbf80000000000060a7440046c0008d9c483cf0c002960dc60a000005d90c3b3ba28008640a81e7e60007ec006cf0003dc000cd0000025a800478077f748800000000000222aa11d00000000289800000000005b80be31d3deee84800052977000240004c0,0x2f29c5001414cc7c400006c006a700000000000b02000000007460000e5202ea0000b000000000fea6af0794fdc0001f55bf85e6452000006761000000000002c1c7c00000000000b58e08cef1e718c028e0027fb6afe2000d8000cb80006bab1000003a9785efb722d6a4fd8c9f507fb65860015c800c5a7fc006776d000262000,0xf4d33000000e90dc26f000ac91a000000000000003e6985c98002d798bbc7b7000f14518002940000000005c0003d37ff68fc2c1000000f1f791128454c6002dc1af001687d67b001f71809f0dcec0034000000000000000bd58d000000cb42fc003c3bba0cb880000000000000032a0022d126fda7dc00000000002610007cc000f8800,0x71dccd5c82f9140011eb39276002eeb8b000001ea0580009d0851ed77091d4f09c00091d90ae4000205b2e6a00113af7000ffcc2508a3d3f12d5043c035e000cbacbec8b5388a1389215f5403d8ff1282f800322e8c0016a3e42914420de4a0000041e00000125eeb0013b00000000077be308800094c005ef816e6e2ccdea660000042b,0x1245cf9eaf1bd295adf302e1bc6cdc11679af88002be44eb5000000d4874ae900053600000173976002ee0004001502e5706c40000036057fea340a1e34c0000000000162feddb40f387a6e000b8d89cff000c26e8014800aea000a606900089c59ecb0005ac0054a4f167ff400888c80c53ad224000279c4c000eea51000b2b5d4834de,0x93a6ff66a87738a90001e17780002e5b56ab66ced0010d000294a3a24108e87aa5314007f73f39475677275ea34063ba0cccfc9e6ba0000012eb5928e2a90e96e000a3071bbbbf8002c704c79e64c0049de3dd6f31c2e8383a9850000001375bbfb4738b52ce1b0002780056801e002b71e66e5935df8f3b4ffecd7800e4c2a74d3fa]
def identityBlock1 : Array ℕ := #[0x8628e133e59fc2003554620011b2b8d311fc85e3b9777611940037c000002f7818983562f385a824000c6654705853fb5568fdf33ad2a70015f950000001e6400746d4c00000000761f050626838800000306977adab0aa40f412e0d9d400051dca631020434c08c5000bf7e019f0000009f7e8ef70d0028dbf4adc0f7000bffd8800000,0x6d8002c1000b44818002bb734005688a9ae07d3327cf0441610e0003ffac3c3b1760ca5b6358c00000000f012c0000c914c3ef61783000000ca000cc6268002d257c00157000cb94940069c00013eeab9834d78c0011c4100005f36200163849800000002417b4625342ea30c4e84142a800187b142c075889137280004540020a473,0x7b200220000000002067be317f36d6a4235f678000005fc87ed3e4d22ce2ef506743d129dfbbe6a1662da800ed360195c86dc4ccc00000abe73866a488ee003f4fd2d62e9c00250b5a65016f963116e85c000000a5e809d471fb1ae0800b574b74d83044e2d8004aa2df746b68009817672425ecd7f0cb7c91001200d622e385a908e1b9,0xfd2519ccfb1b449b800000001a28002e04dd454005a60017e40071a682001ea800400a60bcc4cdef6a61c91c7192640248be84832a0e2da6c0a000000911e9cea7fb0c35e31ebb2dc7870003f3f6ed279108fb4f3be19078e3c0aadb6bab94064816c4d49ffeade1b796002e61b8342386a0898436e2421000b7fa18001522160c1a10f5,0x101d41d14a487c2f6ff37d8d60000000000d631a089fe3342b0c9bb18d4007f728a3759b0864ea0000036c4d824980d654ee400a45cd3370d876000c9e00000411ed602b7383971660d59c4b00000000000a366fc0042c001a7b0f8e365c002261525cba80002c41d1a2af5000b779040079c93ed7e18cdc698e3b5e25800041f53644,0x1eb01c2b800000000000e77583dbe2a5ab6dfe0221ac80024ec4e3bf60800765001f9ae0f2809a002bfc0d001f7da01f1496002c3a8500135800204a1c00169322861e47618004cb45c005cfb7deee3de71c24ada55de3b9cce8002be00097c22b0399631d318004e371f25000883a540013ad5a001e2f31c10abe516d7f3e2fcbdf6c,0x18e4000001ac89736fa08f2ab4e174e3ce45ed180016e002e3000ad800306800b7839145000fc4eb3eb8001d6000df454c51494000004bc001dc7d865a0014c800af000059950000ade6a80000000267f937fc8ce45d3f21c00083bdc3ed0a00033eebbbaf90836000134003994d56bfbf82409fdac2da2e000db0a11a6c6982113a29,0xbf1f581b00158742811c507240049b8980001a28ed6a24e417af3726500045700086a6b0005cf8315d1ce6ac003f5ba75b8e7c51cf6ee00000034c2d758957b4676f1b98c000ef916f910007938100001efb1f7ddbee8f325f40005e00000328815c04924002dc6020020b1907d800033000001b68a785b627ed73a0ffb5800000000,0xb838570b5ba001f95e1cb00118624595612eaa000249b8c02806bcf24bc0104800a5a5ac3b2c6000f4c65000cfe0019e297436000b0000bcba9e707bc0016a4006d2702de800604743e115eb85b1a00132468206f0bfe2dc8d80000059f001d89b3c1da63782c9800000156321e5e4a002464f20012d868940ae5362b006e5a9b0fae127,0x4f3c6a7afdd000d0000072b9857b29800c4cadf22b11d93a0c003b4d0247eb21a4479f20407ec40fb0d9153b00166800646de161cd90079280032984f69400000051001dd9b3c6f0fceac00b36b2e003a9cae08e00000000b5a1b8003303887332ef5ea777e6a08000001c934962c32bff9391940a002a3bfd4a89d4003395d91875c92a,0xb0abebeaf81bd8006bc0012dff24001d5e1c000004657ee0659cf549d36f617c2743f8b89c496b6a6680067dfdb802f0007fd1b1a4a3a7caa25a954fb6955b69b11394f25eeeb3600132156c9831417000d61ca11232a06f544003c4b1e845f220052796f3d65cba4ece4a4521b12980ee0b40f118006079b03200038c098d97da824,0xc13d892fbdf4680020b8000004e93fedb0011a12d2ba01a4002c8002d00021b1d00000016fb97001140d0d15000c5400774440a23959000005740051784d84540352fe0dacc23b956a00000693ea3f733d5d9db44c2fe000f240c97e000000d1c68453078000001a260be160f0000000011e000b0d7f99f3ea0012ac7eeb826275fc6ed7,0x1982ec0033c3d4003118147b06c23b00000008000169a280000059ece8e621d2a32ee27ae19de00065eea00025e000634e3308002ab1cc67e0000007a7d698aefc51ba583204368a871cc002ed000e14000005fc003e9f07456000000100000e4c4e9ba06a234f2810eb54ab0e999280021774a0001b818000a2e06c006dc2953c80ee9f,0xb30004e1000265c0cf192ffbd6b800b4e1213b68bcb171443f5b0008c0006487d881fc6f55257b440065cf349f295b29c0e5feb3ea235ec1853c1e874001a7e68000000ae70e85fed570499fa40037cfeb2d66f8ef00094233a3abbacc219dc15430013ac007a8139b9624583c9c000002b170490e7b8000da003351a14933c93c000,0xea7484000008800752a7922b0bc20d7930cfdaa920000f00006d617ea52e5bdabdee63af57c81c3bcf04fdc80d400131f43af80d117000242000003cb8239554becaf09eb2d48f4001a66b22440180019676b7675b56e31d7204e5fa689000000000000000032b12bcae33d557a06f37ac002f5594000e1fa2001531cd2b500000014c74,0xbfc00002874bf0b929f2ec13bdacb1ca6a5d6b4acbdf79c1404c0a62ce000508000015b2a3c32000576ab78fbc2af40a6aef160002c800a5d51c5ee5776e180060000340003b8d71ef2380053431afb00013dbd6000988f036a347ba96f7f0ebc005f5da8955fa4ff4da813807a30000c64a21d14a00265bbb676002ed497f65e6800000,0x3d200d12f0933ec3800d71510b0292a40f4e0080033e884002d5b1c39e00168c82865581a5be01bbc345416489eb6c91f64c1682e418004bcbcf80800001a40001889c4129db0002ca0000005d385d8c001d01101d4fe19bf1c000003ad8d8003d39843ac71013fc25da27a3a000397506eb8960007a2bb606767dcb0dc4b109ca0d91c3,0xa0a0f82a31911928b079563de000873a5cedf804d86f31205b61980836000f5dbad5c00339573f0e60492dad469ba09dc8027341057bef5eb6a00054fdf4d21b9e02000000002350000033b800001f586d000cb07d441dacbec1a53707bf55579cab7ac98f6434bf9fd8100f227a0012e2862037f6b8000000401c18f5ec3e40c23f1cdc,0x2f1ce0004a6811514b3ea5a3e7dfdca643e60008a800001f87d63df8495f08b8004d6a72990ebc01318f7254d1798974806950710002048bbb751bc2783cea400000653bfb05374a414c8b4159d0b953f7526bfaf0a085b79bdb980039b0007a9ba39488cc979c7d7679cdc005c0a8738445fc9240b8bc7276180003a080840a0009c75b,0x9a4003c805b203538128c7f8547ba5de24d9ae5e589900088378c986ff8c44c39500172baee0d88a8407f723000000c1de308ada982924ef0b140080054ac11371a5dc92560ab5e00000001960001be381be0c6746d188007390c4001e0ab200049ce0e039b038ec77b40005f8000197572a8a9001ddc005febfcbcafe854fd5ee32fc05,0x63894f2317b06d178e0400005012bf1b2af82a42b17000f5e9fb5ef55ce8921fdaef0443dbebc8c11dbba0f560a9a91bd0fa8001a493642ea00004d5001523a680dbe091c125daa2400059efb00009096800b43089ef7f0be13be43cc4160d98001aa7eb7a00000000c47956bbb001228dae4e09d5d4ab366bbe6378f694e1ae8113210,0x2c00cc3e1ddb57a8d5e000d2f41b90978524ac7f327440bfc091c36a1931675ed09bd5c1a86a4592f80df6a9712a482315500004d02d99000f44c40f05d88c214fa91e573c004c3b48c9ff30001f2003a9bfe0c82ed7d433b9f21847800d12221f41767e2f502c002cda7aa7580030a71cf77df7745aaff07e4aa859d31e1c000017eae8,0x1db25c8057962bdbe1dacd60039c4d9182b3bf8ea58717b16fa9ca3351e14226796827866eb00010c0015bf486d40067cdcc5b03d80a0053bc002d547200161ee45e85f40002c1413a40020ea2c3296404877933cc380000079c010a3c2b21293a040000019c97454dc6f8921ab214ff82bfb000294375d459ae88b8e1ca9ab7d4344b,0xd625278c47b5473393959eb9e46a32907972b483c22bd8201009b813619e1053b6f78e3a6b704002008f68008276637a09e2d80000062a1c81c94b5dfe84a0f87d8bad39ddaa9a27d15eca17285c8ae04b8ac338243acc14518726b5626b723070f3a71f9fc8d4f4f0002a9103550001153c3e1aca4d314339e23457e3a7ac96fdaf8301,0xdcb50ebf432faed4ba3a7930f240004a0001cc786274008001bc271000a2c996b400180cd6eba191fe02f00fd1e5aecabf7dd32ea296a4889125b5dad5408a866800ee00026e2d93fe35cb16980df37e3f0931f200122802d460851b16ccb8002a616688417894800760000b309dbfc628ad0562cee1d0e8458a45401c6760f50145d8fc,0xb20cb4180042c80dc888e7aa0a348f000dfa0e07a1280bb43e27054d24d212fb160fedc76bdb2a3a973cd973493a25dff4500077c334e3e9e3d0360008cf2197948c7c1bca2d00091b690000a2012000006b0001be836ae21fbcd4a380000073b0d55eba1b403e000bbe5857095ff72002c5000467527f2c1d001a0553ff20005cc00026,0xd84ea5bc81086a100007b3aacdbdc4000fabb371314fef8098c12d26b325a8d2fa79e1c8002f0fa5ccacc8014f0002a4abdcbf42408000b680576e69998f169de5110512f2d54ebb2d996acfa479c02e450a351904a3db3bed2ab857000f34ad800267620f063239f89b99c0024900199386869627c01b580053587aaedb44ac51c003b9,0xc8a00153f6e876020004e300000a2fac1b7991b7afd77b8001a8f33e9e2493d6517e62d1cea75445439063eec7854d61d525da9c67fb6552ceafad9f9049d65f9134db200007857d27aa12fa160010a7b4497563b038e800b6e304006aa5a3f98d2c94fc7dfd0c39f000d5a0b75699603510cdaefa12e5cbf1dbe06eba8003240cd26a70,0xbda07128e3e421b1e1d244964851eec8d468c2c00340eb7a3b55c7d22be24000a07e92c8005e87f413546d8ade0001378fa0368e18e0906de00000388af959ebe2a2bb82bbd3c7303f2fe556b6b547ca3d5d90013c018100d0e799c1026f0f3d17f131ebb2ea650002099193dc39db077e9a96a00000318b1844e0000bc5ece6ddc002e7,0x2d00022949acc63d01702679ba543858ed11f010180010fca5142a5d05d6ac1511560109e28a70febe00000057508c53ceae8742d353abb9db0ff49b1ac3f66cb48834dad8000005faebbe4587f820423099cc80dec00000501c75078c411c7ac00755aeeec5aa00097a0a58a000f5574c00446af3850001838c60004ad62a44186d9ac8,0x8248651d3ef9dcf5d71434ba6000ce9db10dc910aec0a43c60001bef00c9671cfd5cbd13564ff1b319a088826ccd7c0f3081200036c4e06988cc2c01a55f8559850b0f53e3ae8007926f5248e10004094ea8f0a66a54c155001ba0002c1b5ea56e778ee6dc6e5a80004223fac80225dab7be000f87fd59445b1c857d0beae4036545213a,0x4a4c3fd101c27e69352e479040432900bd9304d4da6558d9452a0010489377cb34007fa00032f6dafc784405b100b8002dc03bc3bcdc5db6405aed053166a3ab39e66b53fcfd696001e29f34e6b2efecd800000154000b2116672df373f7c8f0b26c80000d1ec1e7e00338d1270b244006a73ad92dec16800113e2de5f388332463f7]
def identityBlock2 : Array ℕ := #[0x71bd9ce8c3086d5dfbdbd0916aac6f86067fcf52100c67e00102f09850102c9f9d3b76ed4e09430ed17f74ad0009407580000041ba121700145dc87fc45ca610e027b0ff740046fdc7ca85d767037d24c4234d8a2eca0a666dfe911e5a3dd4736cf7d472e59f7224305a001224570000008c466216a9a3e9520a32d400148f6600187182,0x2e60136fb6a9440021d68d044a06a880002ad70003c0f10161a1d570002f6427b7e1f26f064ce7af15002aaa72eabef7800d8804ad30df200000b51437e4051bc6170013bebb990bb26ec36eaf33183d70ba1001914492e2939b756a0fe9b80c4c4854c1cbdbeadc403241000125d7ba92fcacb7e97026e6660253b3b764bf410000067c,0x8faa300011a3a20c275c25eee192b2fc1e21e6c002d901485647c7dcc65f5361e4e5b9f1c3c9a93c573c9b72c45fe7fc000f20ca9853e91495949901ade1331a600094df3bc6bcf4273f801365001fbc4e945f569298a1bcdf5d22231a94940017bf3f6ba3d4000018e6714002853d96f9c2393522a5ea223cd5c002017b9f8d6a04485b,0x151400239200826703614047cde0f9b65cb4f229122fdab9ea8c620478a3e89b0af27cc400051f260e6668c56c8cce1a599c001b200844000181000f38e174424f5921dc00485ece8d079b66550fae63222be24ad9196fa54e6dd74fff38002c18f9fb5b98f9743dfadb89a725a4addc6ae2e6a7721188009acfd43418d2d1dcdc91ff,0x8e37d5b485c91747011f988dd4c0d605d001da2ce342000000004f33429a0b31048345a557ca0e4b03e3ce8a00d33dc126681bfda45f066587b3fbd9d8300511c8facd6811dc150af61fad957aa8152229853a5c0c6498000004112b1ad10e7c00071d62ecb16161cda1702f9414d52024005de02e97f884281b20011aa5300115464f91,0x4ee40b52573854003886b2001ac04d959e234bb82191c81192a5ade900001284f918b85368f220042b5445d7ff60011254da09828ed2025d0b22bc4bdbadc3ffe00000009ab7bbe2ec321e8800a5890d5c3e6d45c47cda7658e4500022d434eae023f9001f42a204400049c00192e659a4038671d660fef1837f2001980f2001b19933ea,0x39270000007f39b1486de2273b43b9f7b0816dbd7e538a5953ef54006576ce579498007a3e97a500bfb328dec5bea770f5fd463d0a47586ceafd2ae09b8bb6d6db4820000ed2f698463000825cf000a4d8f800561bd5f90b3f54dbd80800646000d79e36bf08e002e890a]
def identityBlock (i : ℕ) : ℕ :=
  if i<32 then identityBlock0[i%32]?.getD 0 else if i<64 then identityBlock1[i%32]?.getD 0 else identityBlock2[i%32]?.getD 0
def identityValue (i : ℕ) : ℕ := (identityBlock (i/96) >>> (11*(i%96))) &&& 2047
def identityLookup (z : ℕ) : ℕ :=
  let x := (z*761675260322820911+962823581402388021)%2305843009213693951
  identityValue (x%2266) ^^^ identityValue (2266+(x/2266)%2266) ^^^
    identityValue (4532+(x/5134756)%2266)
def hint (s : Node) : ℕ × List ℕ :=
  let key := (s.denominator+11400714819323198485*s.first)%2305843009213693951
  if usedLookup key=0 then (0,[]) else
    let entry := entryAt (identityLookup key)
    (entry%4,(decode 10 128 (entry >>> 2)).map primeAt)
end OMA.FortySevenOnesHints

/- Disjoint certified windows in the physical q=47 exclusion below the prime 127. -/
namespace OMA.FortySevenAdaptiveOnes
open ElevenCensusReplay ElevenReplaySound FortySevenCompact FortySevenSinglePass FortySevenH3Wheels
open FortySevenOnes (book root_node)
private def info := FortySevenOnesHints.hint
private def cert := test book factor info
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q0 : interval cert 0 3=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q1 : interval cert 3 4=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q2 : interval cert 4 9=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q3 : interval cert 9 11=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q4 : interval cert 11 14=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q5 : interval cert 14 15=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q6 : interval cert 15 20=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q7 : interval cert 20 23=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q8 : interval cert 23 26=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q9 : interval cert 26 27=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q10 : interval cert 27 29=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q11 : interval cert 29 33=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q12 : PLift (interval cert 33 34=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q13 : interval cert 34 36=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q14 : interval cert 36 37=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q15 : interval cert 37 39=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q16 : PLift (interval cert 39 40=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q17 : interval cert 40 43=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q18 : interval cert 43 44=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q19 : interval cert 44 46=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q20 : interval cert 46 47=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q21 : interval cert 47 48=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q22 : interval cert 48 53=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q23 : interval cert 53 58=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q24 : interval cert 58 62=true := by decide +kernel
private def t62 : SplitTree := (.fork .leaf (.fork (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)))) (.fork (.fork (.fork .leaf (.fork (.fork .leaf .leaf) .leaf)) .leaf) (.fork .leaf .leaf))) .leaf))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h62 : PLift (header book factor 62=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v62 : PLift (t62.Evidence (piece book factor info 62) []) := ⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩⟩⟩,(at_leaf (by decide +kernel))⟩⟩⟩
private theorem s62 : cert 62=true := window_checked h62.down (t62.proven [] v62.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q26 : interval cert 63 70=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q27 : interval cert 70 72=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q28 : PLift (interval cert 72 73=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q29 : interval cert 73 74=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q30 : interval cert 74 75=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q31 : interval cert 75 76=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q32 : interval cert 76 77=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q33 : interval cert 77 78=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q34 : interval cert 78 80=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q35 : interval cert 80 81=true := by decide +kernel
private def t81 : SplitTree := (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h81 : PLift (header book factor 81=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v81 : PLift (t81.Evidence (piece book factor info 81) []) := ⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩
private theorem s81 : cert 81=true := window_checked h81.down (t81.proven [] v81.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q37 : interval cert 82 88=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q38 : interval cert 88 94=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q39 : interval cert 94 100=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q40 : interval cert 100 101=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q41 : interval cert 101 102=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q42 : interval cert 102 105=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q43 : interval cert 105 108=true := by decide +kernel
private def t108 : SplitTree := (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h108 : PLift (header book factor 108=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v108 : PLift (t108.Evidence (piece book factor info 108) []) := ⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩
private theorem s108 : cert 108=true := window_checked h108.down (t108.proven [] v108.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q45 : interval cert 109 116=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q46 : interval cert 116 119=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q47 : interval cert 119 121=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q48 : interval cert 121 123=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q49 : interval cert 123 125=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q50 : interval cert 125 126=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q51 : interval cert 126 127=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q52 : interval cert 127 129=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q53 : PLift (interval cert 129 130=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q54 : interval cert 130 135=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q55 : interval cert 135 136=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q56 : interval cert 136 138=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q57 : interval cert 138 139=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q58 : interval cert 139 142=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q59 : PLift (interval cert 142 143=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q60 : interval cert 143 145=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q61 : interval cert 145 146=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q62 : interval cert 146 152=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q63 : interval cert 152 153=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q64 : interval cert 153 154=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q65 : interval cert 154 155=true := by decide +kernel
private def t155 : SplitTree := (.fork (.fork (.fork .leaf (.fork (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h155 : PLift (header book factor 155=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v155 : PLift (t155.Evidence (piece book factor info 155) []) := ⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩
private theorem s155 : cert 155=true := window_checked h155.down (t155.proven [] v155.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q67 : interval cert 156 166=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q68 : interval cert 166 172=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q69 : interval cert 172 174=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q70 : PLift (interval cert 174 175=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q71 : interval cert 175 179=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q72 : interval cert 179 180=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q73 : interval cert 180 183=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q74 : interval cert 183 184=true := by decide +kernel
private def t184 : SplitTree := (.fork .leaf (.fork .leaf (.fork (.fork .leaf .leaf) (.fork .leaf (.fork .leaf .leaf)))))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h184 : PLift (header book factor 184=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v184 : PLift (t184.Evidence (piece book factor info 184) []) := ⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩⟩⟩⟩⟩⟩
private theorem s184 : cert 184=true := window_checked h184.down (t184.proven [] v184.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q76 : interval cert 185 188=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q77 : interval cert 188 189=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q78 : PLift (interval cert 189 190=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q79 : interval cert 190 191=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q80 : PLift (interval cert 191 192=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q81 : PLift (interval cert 192 193=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q82 : interval cert 193 196=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q83 : interval cert 196 198=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q84 : PLift (interval cert 198 199=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q85 : interval cert 199 201=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q86 : PLift (interval cert 201 202=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q87 : interval cert 202 204=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q88 : interval cert 204 205=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q89 : PLift (interval cert 205 206=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q90 : interval cert 206 209=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q91 : interval cert 209 210=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q92 : interval cert 210 211=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q93 : PLift (interval cert 211 212=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q94 : PLift (interval cert 212 213=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q95 : PLift (interval cert 213 214=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q96 : interval cert 214 216=true := by decide +kernel
private def t216 : SplitTree := (.fork (.fork .leaf (.fork .leaf .leaf)) (.fork (.fork .leaf .leaf) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h216 : PLift (header book factor 216=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v216 : PLift (t216.Evidence (piece book factor info 216) []) := ⟨⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩⟩,⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩⟩⟩
private theorem s216 : cert 216=true := window_checked h216.down (t216.proven [] v216.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q98 : interval cert 217 223=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q99 : PLift (interval cert 223 224=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q100 : interval cert 224 227=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q101 : interval cert 227 230=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q102 : interval cert 230 232=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q103 : PLift (interval cert 232 233=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q104 : interval cert 233 234=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q105 : interval cert 234 235=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q106 : interval cert 235 236=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q107 : PLift (interval cert 236 237=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q108 : interval cert 237 239=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q109 : interval cert 239 241=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q110 : interval cert 241 244=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q111 : PLift (interval cert 244 245=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q112 : interval cert 245 250=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q113 : interval cert 250 251=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q114 : interval cert 251 253=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q115 : interval cert 253 255=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q116 : PLift (interval cert 255 256=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q117 : interval cert 256 257=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q118 : interval cert 257 259=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q119 : interval cert 259 261=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q120 : interval cert 261 262=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q121 : interval cert 262 263=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q122 : interval cert 263 264=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q123 : interval cert 264 268=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q124 : interval cert 268 270=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q125 : interval cert 270 271=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q126 : interval cert 271 272=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q127 : interval cert 272 273=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q128 : interval cert 273 275=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q129 : PLift (interval cert 275 276=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q130 : interval cert 276 279=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q131 : PLift (interval cert 279 280=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q132 : interval cert 280 281=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q133 : PLift (interval cert 281 282=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q134 : PLift (interval cert 282 283=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q135 : interval cert 283 284=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q136 : PLift (interval cert 284 285=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q137 : interval cert 285 286=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q138 : PLift (interval cert 286 287=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q139 : interval cert 287 288=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q140 : interval cert 288 289=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q141 : interval cert 289 291=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q142 : PLift (interval cert 291 292=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q143 : interval cert 292 294=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q144 : interval cert 294 297=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q145 : interval cert 297 300=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q146 : PLift (interval cert 300 301=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q147 : interval cert 301 302=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q148 : interval cert 302 303=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q149 : interval cert 303 304=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q150 : interval cert 304 307=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q151 : interval cert 307 310=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q152 : interval cert 310 311=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q153 : PLift (interval cert 311 312=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q154 : interval cert 312 314=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q155 : interval cert 314 316=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q156 : interval cert 316 320=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q157 : interval cert 320 321=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q158 : PLift (interval cert 321 322=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q159 : interval cert 322 325=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q160 : interval cert 325 326=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q161 : interval cert 326 330=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q162 : interval cert 330 332=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q163 : interval cert 332 333=true := by decide +kernel
private def t333 : SplitTree := (.fork .leaf (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf))) (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf)) .leaf))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h333 : PLift (header book factor 333=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v333 : PLift (t333.Evidence (piece book factor info 333) []) := ⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩⟩,⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩⟩
private theorem s333 : cert 333=true := window_checked h333.down (t333.proven [] v333.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q165 : interval cert 334 337=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q166 : PLift (interval cert 337 338=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q167 : PLift (interval cert 338 339=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q168 : interval cert 339 343=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q169 : interval cert 343 344=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q170 : interval cert 344 345=true := by decide +kernel
private def t345 : SplitTree := (.fork (.fork (.fork (.fork .leaf (.fork (.fork .leaf (.fork .leaf .leaf)) .leaf)) (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf)) (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf))) (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h345 : PLift (header book factor 345=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v345 : PLift (t345.Evidence (piece book factor info 345) []) := ⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩,⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩,⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩⟩,⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩
private theorem s345 : cert 345=true := window_checked h345.down (t345.proven [] v345.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q172 : interval cert 346 353=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q173 : interval cert 353 354=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q174 : interval cert 354 355=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q175 : interval cert 355 357=true := by decide +kernel
private def t357 : SplitTree := (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork .leaf (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf))) .leaf)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h357 : PLift (header book factor 357=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v357 : PLift (t357.Evidence (piece book factor info 357) []) := ⟨⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩⟩,(at_leaf (by decide +kernel))⟩⟩
private theorem s357 : cert 357=true := window_checked h357.down (t357.proven [] v357.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q177 : interval cert 358 363=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q178 : interval cert 363 365=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q179 : interval cert 365 372=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q180 : interval cert 372 373=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q181 : interval cert 373 376=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q182 : interval cert 376 377=true := by decide +kernel
private def t377 : SplitTree := (.fork (.fork .leaf (.fork .leaf (.fork .leaf .leaf))) (.fork (.fork .leaf (.fork (.fork .leaf .leaf) .leaf)) .leaf))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h377 : PLift (header book factor 377=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v377 : PLift (t377.Evidence (piece book factor info 377) []) := ⟨⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩⟩⟩,⟨⟨(at_leaf (by decide +kernel)),⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩⟩
private theorem s377 : cert 377=true := window_checked h377.down (t377.proven [] v377.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q184 : interval cert 378 387=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q185 : interval cert 387 388=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q186 : PLift (interval cert 388 389=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q187 : interval cert 389 392=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q188 : interval cert 392 393=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q189 : interval cert 393 397=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q190 : interval cert 397 398=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q191 : interval cert 398 399=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q192 : interval cert 399 401=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q193 : interval cert 401 404=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q194 : interval cert 404 405=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q195 : interval cert 405 406=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q196 : PLift (interval cert 406 407=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q197 : interval cert 407 410=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q198 : interval cert 410 412=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q199 : PLift (interval cert 412 413=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q200 : interval cert 413 414=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q201 : PLift (interval cert 414 415=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q202 : interval cert 415 417=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q203 : interval cert 417 419=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q204 : interval cert 419 421=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q205 : PLift (interval cert 421 422=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q206 : interval cert 422 427=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q207 : interval cert 427 431=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q208 : PLift (interval cert 431 432=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q209 : interval cert 432 435=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q210 : PLift (interval cert 435 436=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q211 : interval cert 436 439=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q212 : PLift (interval cert 439 440=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q213 : interval cert 440 442=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q214 : interval cert 442 443=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q215 : PLift (interval cert 443 444=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q216 : interval cert 444 452=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q217 : interval cert 452 455=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q218 : PLift (interval cert 455 456=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q219 : interval cert 456 458=true := by decide +kernel
private def t458 : SplitTree := (.fork (.fork (.fork .leaf .leaf) (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork .leaf .leaf))) .leaf) .leaf) .leaf) (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)) .leaf)) .leaf)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h458 : PLift (header book factor 458=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v458 : PLift (t458.Evidence (piece book factor info 458) []) := ⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩
private theorem s458 : cert 458=true := window_checked h458.down (t458.proven [] v458.down)
private def t459 : SplitTree := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) .leaf))) .leaf) (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf))) .leaf)) .leaf) (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h459 : PLift (header book factor 459=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v459 : PLift (t459.Evidence (piece book factor info 459) []) := ⟨⟨⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩⟩,(at_leaf (by decide +kernel))⟩,⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩
private theorem s459 : cert 459=true := window_checked h459.down (t459.proven [] v459.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q222 : interval cert 460 469=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q223 : interval cert 469 474=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q224 : interval cert 474 475=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q225 : PLift (interval cert 475 476=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q226 : interval cert 476 485=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q227 : interval cert 485 493=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q228 : interval cert 493 500=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q229 : interval cert 500 505=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q230 : interval cert 505 506=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q231 : PLift (interval cert 506 507=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q232 : interval cert 507 511=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q233 : interval cert 511 512=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q234 : interval cert 512 518=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q235 : interval cert 518 520=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q236 : PLift (interval cert 520 521=true) := ⟨by decide +kernel⟩
private def t521 : SplitTree := (.fork (.fork (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))) .leaf))) .leaf) (.fork (.fork (.fork .leaf (.fork (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf))) (.fork .leaf (.fork .leaf .leaf)))) (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf))) (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h521 : PLift (header book factor 521=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v521 : PLift (t521.Evidence (piece book factor info 521) []) := ⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩⟩,(at_leaf (by decide +kernel))⟩⟩⟩,(at_leaf (by decide +kernel))⟩,⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩⟩,⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩⟩,⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩⟩⟩
private theorem s521 : cert 521=true := window_checked h521.down (t521.proven [] v521.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q238 : interval cert 522 526=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q239 : PLift (interval cert 526 527=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q240 : interval cert 527 539=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q241 : PLift (interval cert 539 540=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q242 : PLift (interval cert 540 541=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q243 : interval cert 541 546=true := by decide +kernel
private def t546 : SplitTree := (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h546 : PLift (header book factor 546=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v546 : PLift (t546.Evidence (piece book factor info 546) []) := ⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,⟨⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩⟩
private theorem s546 : cert 546=true := window_checked h546.down (t546.proven [] v546.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q245 : interval cert 547 552=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q246 : interval cert 552 560=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q247 : interval cert 560 564=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q248 : PLift (interval cert 564 565=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q249 : interval cert 565 566=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q250 : PLift (interval cert 566 567=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q251 : interval cert 567 569=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q252 : interval cert 569 572=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q253 : interval cert 572 577=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q254 : interval cert 577 580=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q255 : PLift (interval cert 580 581=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q256 : interval cert 581 582=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q257 : PLift (interval cert 582 583=true) := ⟨by decide +kernel⟩
private def t583 : SplitTree := (.fork .leaf (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h583 : PLift (header book factor 583=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v583 : PLift (t583.Evidence (piece book factor info 583) []) := ⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩⟩
private theorem s583 : cert 583=true := window_checked h583.down (t583.proven [] v583.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q259 : interval cert 584 585=true := by decide +kernel
private def t585 : SplitTree := (.fork (.fork .leaf (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) (.fork (.fork (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def h585 : PLift (header book factor 585=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def v585 : PLift (t585.Evidence (piece book factor info 585) []) := ⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),⟨⟨⟨⟨⟨⟨⟨⟨(at_leaf (by decide +kernel)),(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩,(at_leaf (by decide +kernel))⟩⟩⟩
private theorem s585 : cert 585=true := window_checked h585.down (t585.proven [] v585.down)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q261 : interval cert 586 591=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q262 : interval cert 591 595=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q263 : interval cert 595 600=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q264 : PLift (interval cert 600 601=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q265 : interval cert 601 605=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q266 : interval cert 605 606=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q267 : interval cert 606 607=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q268 : interval cert 607 608=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q269 : interval cert 608 609=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q270 : PLift (interval cert 609 610=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q271 : interval cert 610 611=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q272 : interval cert 611 612=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q273 : interval cert 612 613=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q274 : interval cert 613 614=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q275 : PLift (interval cert 614 615=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q276 : interval cert 615 620=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q277 : interval cert 620 624=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q278 : interval cert 624 625=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q279 : interval cert 625 626=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q280 : interval cert 626 630=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q281 : interval cert 630 631=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q282 : interval cert 631 633=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q283 : PLift (interval cert 633 634=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q284 : interval cert 634 638=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q285 : interval cert 638 639=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q286 : PLift (interval cert 639 640=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q287 : interval cert 640 642=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q288 : PLift (interval cert 642 643=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q289 : interval cert 643 649=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q290 : interval cert 649 654=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def q291 : PLift (interval cert 654 655=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q292 : interval cert 655 662=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q293 : interval cert 662 671=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q294 : interval cert 671 672=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q295 : interval cert 672 679=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q296 : interval cert 679 683=true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private theorem q297 : interval cert 683 685=true := by decide +kernel
private theorem all_checked : Covers cert 0 685 := (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q0) (certify_interval q1)) (join_intervals (certify_interval q2) (certify_interval q3))) (join_intervals (join_intervals (certify_interval q4) (certify_interval q5)) (join_intervals (certify_interval q6) (join_intervals (certify_interval q7) (certify_interval q8))))) (join_intervals (join_intervals (join_intervals (certify_interval q9) (certify_interval q10)) (join_intervals (certify_interval q11) (certify_interval q12.down))) (join_intervals (join_intervals (certify_interval q13) (certify_interval q14)) (join_intervals (certify_interval q15) (join_intervals (certify_interval q16.down) (certify_interval q17)))))) (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q18) (certify_interval q19)) (join_intervals (certify_interval q20) (certify_interval q21))) (join_intervals (join_intervals (certify_interval q22) (certify_interval q23)) (join_intervals (certify_interval q24) (join_intervals (point s62) (certify_interval q26))))) (join_intervals (join_intervals (join_intervals (certify_interval q27) (certify_interval q28.down)) (join_intervals (certify_interval q29) (join_intervals (certify_interval q30) (certify_interval q31)))) (join_intervals (join_intervals (certify_interval q32) (certify_interval q33)) (join_intervals (certify_interval q34) (join_intervals (certify_interval q35) (point s81))))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q37) (certify_interval q38)) (join_intervals (certify_interval q39) (certify_interval q40))) (join_intervals (join_intervals (certify_interval q41) (certify_interval q42)) (join_intervals (certify_interval q43) (join_intervals (point s108) (certify_interval q45))))) (join_intervals (join_intervals (join_intervals (certify_interval q46) (certify_interval q47)) (join_intervals (certify_interval q48) (certify_interval q49))) (join_intervals (join_intervals (certify_interval q50) (certify_interval q51)) (join_intervals (certify_interval q52) (join_intervals (certify_interval q53.down) (certify_interval q54)))))) (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q55) (certify_interval q56)) (join_intervals (certify_interval q57) (certify_interval q58))) (join_intervals (join_intervals (certify_interval q59.down) (certify_interval q60)) (join_intervals (certify_interval q61) (join_intervals (certify_interval q62) (certify_interval q63))))) (join_intervals (join_intervals (join_intervals (certify_interval q64) (certify_interval q65)) (join_intervals (point s155) (join_intervals (certify_interval q67) (certify_interval q68)))) (join_intervals (join_intervals (certify_interval q69) (certify_interval q70.down)) (join_intervals (certify_interval q71) (join_intervals (certify_interval q72) (certify_interval q73)))))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q74) (point s184)) (join_intervals (certify_interval q76) (certify_interval q77))) (join_intervals (join_intervals (certify_interval q78.down) (certify_interval q79)) (join_intervals (certify_interval q80.down) (join_intervals (certify_interval q81.down) (certify_interval q82))))) (join_intervals (join_intervals (join_intervals (certify_interval q83) (certify_interval q84.down)) (join_intervals (certify_interval q85) (certify_interval q86.down))) (join_intervals (join_intervals (certify_interval q87) (certify_interval q88)) (join_intervals (certify_interval q89.down) (join_intervals (certify_interval q90) (certify_interval q91)))))) (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q92) (certify_interval q93.down)) (join_intervals (certify_interval q94.down) (certify_interval q95.down))) (join_intervals (join_intervals (certify_interval q96) (point s216)) (join_intervals (certify_interval q98) (join_intervals (certify_interval q99.down) (certify_interval q100))))) (join_intervals (join_intervals (join_intervals (certify_interval q101) (certify_interval q102)) (join_intervals (certify_interval q103.down) (join_intervals (certify_interval q104) (certify_interval q105)))) (join_intervals (join_intervals (certify_interval q106) (certify_interval q107.down)) (join_intervals (certify_interval q108) (join_intervals (certify_interval q109) (certify_interval q110))))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q111.down) (certify_interval q112)) (join_intervals (certify_interval q113) (certify_interval q114))) (join_intervals (join_intervals (certify_interval q115) (certify_interval q116.down)) (join_intervals (certify_interval q117) (join_intervals (certify_interval q118) (certify_interval q119))))) (join_intervals (join_intervals (join_intervals (certify_interval q120) (certify_interval q121)) (join_intervals (certify_interval q122) (join_intervals (certify_interval q123) (certify_interval q124)))) (join_intervals (join_intervals (certify_interval q125) (certify_interval q126)) (join_intervals (certify_interval q127) (join_intervals (certify_interval q128) (certify_interval q129.down)))))) (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q130) (certify_interval q131.down)) (join_intervals (certify_interval q132) (certify_interval q133.down))) (join_intervals (join_intervals (certify_interval q134.down) (certify_interval q135)) (join_intervals (certify_interval q136.down) (join_intervals (certify_interval q137) (certify_interval q138.down))))) (join_intervals (join_intervals (join_intervals (certify_interval q139) (certify_interval q140)) (join_intervals (certify_interval q141) (join_intervals (certify_interval q142.down) (certify_interval q143)))) (join_intervals (join_intervals (certify_interval q144) (certify_interval q145)) (join_intervals (certify_interval q146.down) (join_intervals (certify_interval q147) (certify_interval q148))))))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q149) (certify_interval q150)) (join_intervals (certify_interval q151) (certify_interval q152))) (join_intervals (join_intervals (certify_interval q153.down) (certify_interval q154)) (join_intervals (certify_interval q155) (join_intervals (certify_interval q156) (certify_interval q157))))) (join_intervals (join_intervals (join_intervals (certify_interval q158.down) (certify_interval q159)) (join_intervals (certify_interval q160) (certify_interval q161))) (join_intervals (join_intervals (certify_interval q162) (certify_interval q163)) (join_intervals (point s333) (join_intervals (certify_interval q165) (certify_interval q166.down)))))) (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q167.down) (certify_interval q168)) (join_intervals (certify_interval q169) (certify_interval q170))) (join_intervals (join_intervals (point s345) (certify_interval q172)) (join_intervals (certify_interval q173) (join_intervals (certify_interval q174) (certify_interval q175))))) (join_intervals (join_intervals (join_intervals (point s357) (certify_interval q177)) (join_intervals (certify_interval q178) (join_intervals (certify_interval q179) (certify_interval q180)))) (join_intervals (join_intervals (certify_interval q181) (certify_interval q182)) (join_intervals (point s377) (join_intervals (certify_interval q184) (certify_interval q185))))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q186.down) (certify_interval q187)) (join_intervals (certify_interval q188) (certify_interval q189))) (join_intervals (join_intervals (certify_interval q190) (certify_interval q191)) (join_intervals (certify_interval q192) (join_intervals (certify_interval q193) (certify_interval q194))))) (join_intervals (join_intervals (join_intervals (certify_interval q195) (certify_interval q196.down)) (join_intervals (certify_interval q197) (certify_interval q198))) (join_intervals (join_intervals (certify_interval q199.down) (certify_interval q200)) (join_intervals (certify_interval q201.down) (join_intervals (certify_interval q202) (certify_interval q203)))))) (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q204) (certify_interval q205.down)) (join_intervals (certify_interval q206) (certify_interval q207))) (join_intervals (join_intervals (certify_interval q208.down) (certify_interval q209)) (join_intervals (certify_interval q210.down) (join_intervals (certify_interval q211) (certify_interval q212.down))))) (join_intervals (join_intervals (join_intervals (certify_interval q213) (certify_interval q214)) (join_intervals (certify_interval q215.down) (join_intervals (certify_interval q216) (certify_interval q217)))) (join_intervals (join_intervals (certify_interval q218.down) (certify_interval q219)) (join_intervals (point s458) (join_intervals (point s459) (certify_interval q222)))))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q223) (certify_interval q224)) (join_intervals (certify_interval q225.down) (certify_interval q226))) (join_intervals (join_intervals (certify_interval q227) (certify_interval q228)) (join_intervals (certify_interval q229) (join_intervals (certify_interval q230) (certify_interval q231.down))))) (join_intervals (join_intervals (join_intervals (certify_interval q232) (certify_interval q233)) (join_intervals (certify_interval q234) (certify_interval q235))) (join_intervals (join_intervals (certify_interval q236.down) (point s521)) (join_intervals (certify_interval q238) (join_intervals (certify_interval q239.down) (certify_interval q240)))))) (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q241.down) (certify_interval q242.down)) (join_intervals (certify_interval q243) (point s546))) (join_intervals (join_intervals (certify_interval q245) (certify_interval q246)) (join_intervals (certify_interval q247) (join_intervals (certify_interval q248.down) (certify_interval q249))))) (join_intervals (join_intervals (join_intervals (certify_interval q250.down) (certify_interval q251)) (join_intervals (certify_interval q252) (join_intervals (certify_interval q253) (certify_interval q254)))) (join_intervals (join_intervals (certify_interval q255.down) (certify_interval q256)) (join_intervals (certify_interval q257.down) (join_intervals (point s583) (certify_interval q259))))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (point s585) (certify_interval q261)) (join_intervals (certify_interval q262) (certify_interval q263))) (join_intervals (join_intervals (certify_interval q264.down) (certify_interval q265)) (join_intervals (certify_interval q266) (join_intervals (certify_interval q267) (certify_interval q268))))) (join_intervals (join_intervals (join_intervals (certify_interval q269) (certify_interval q270.down)) (join_intervals (certify_interval q271) (join_intervals (certify_interval q272) (certify_interval q273)))) (join_intervals (join_intervals (certify_interval q274) (certify_interval q275.down)) (join_intervals (certify_interval q276) (join_intervals (certify_interval q277) (certify_interval q278)))))) (join_intervals (join_intervals (join_intervals (join_intervals (certify_interval q279) (certify_interval q280)) (join_intervals (certify_interval q281) (certify_interval q282))) (join_intervals (join_intervals (certify_interval q283.down) (certify_interval q284)) (join_intervals (certify_interval q285) (join_intervals (certify_interval q286.down) (certify_interval q287))))) (join_intervals (join_intervals (join_intervals (certify_interval q288.down) (certify_interval q289)) (join_intervals (certify_interval q290) (join_intervals (certify_interval q291.down) (certify_interval q292)))) (join_intervals (join_intervals (certify_interval q293) (certify_interval q294)) (join_intervals (certify_interval q295) (join_intervals (certify_interval q296) (certify_interval q297))))))))))
theorem eliminated {a : ℕ} (ha : 262≤a) (V : Finset ℕ) (r : Realizes true a ⟨[47,61,73,191],[1,1,1],277383617559,39,192⟩ V) : False := by
  apply FortySevenSinglePass.closed book factor_dvd all_checked ha (i:=0) (by decide) V
  simpa only [root_node] using r
end OMA.FortySevenAdaptiveOnes

namespace OMA.FortySeven
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound
def Begins (S : Finset ℕ) : List ℕ → Prop
  | [] => True
  | p::ps => p∈S ∧ (∀ q∈S,p≤q) ∧ Begins (S.erase p) ps

theorem realizes_after_three {a i j p : ℕ} {parts : List ℕ} {R : Finset ℕ}
    (run : Realizes true a (along parts [31,47]) R) (ord : Begins R [i,j,p])
    (b1 : i+1<2^128) (b2 : j+1<2^128) (b3 : p+1<2^128) :
    Realizes true a (along parts [31,47,i,j,p]) (((R.erase i).erase j).erase p) := by
  obtain ⟨m1,l1,m2,l2,m3,l3,_⟩ := ord
  exact after_realizes (after_realizes (after_realizes run m1 l1 b1) m2 l2 b2) m3 l3 b3


end OMA.FortySeven

namespace OMA.FortySevenThirdPhysical
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound FortySeven
private def shape (v : List ℕ) := v=[2,1,1,1] ∨ v=[1,1,1,1,1]
private def physical (R : Finset ℕ) :=
  (∀r∈R,¬27∣r+1) ∧ (R.filter (fun r => 9∣r+1)).card≤1
private def counts (s : Node) := s.parts.sum=4 ∧ s.parts.count 2≤1 ∧
  s.parts.count 3=0 ∧ s.parts.count 4=0 ∧ s.parts.count 5=0

private theorem patterns {v : List ℕ} (job : v∈jobs true) :
    shape v ↔ counts (along v [31,47]) := by
  rw [job_names.1] at job
  simp only [List.mem_cons,List.not_mem_nil,or_false] at job
  rcases job with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold shape counts <;> decide +kernel

private theorem factor9 (r : ℕ) : 9∣r+1 ↔ 2≤cost r :=
  Nat.prime_three.pow_dvd_iff_le_factorization (k:=2) (Nat.succ_ne_zero r)
private theorem factor27 (r : ℕ) : 27∣r+1 ↔ 3≤cost r :=
  Nat.prime_three.pow_dvd_iff_le_factorization (k:=3) (Nat.succ_ne_zero r)

private theorem cost_two {R : Finset ℕ} (nc : ∀r∈R,¬27∣r+1) :
    (R.filter (fun r => 9∣r+1)).card=count R 2 := by
  unfold count
  congr 1
  ext r
  simp only [mem_filter]
  constructor
  · rintro ⟨hr,d⟩
    have lo := (factor9 r).mp d
    have hi : ¬3≤cost r := fun h => nc r hr ((factor27 r).mpr h)
    exact ⟨hr,by omega⟩
  · rintro ⟨hr,h⟩
    exact ⟨hr,(factor9 r).mpr h.ge⟩

private theorem equivalent {a : ℕ} {R : Finset ℕ} {v : List ℕ}
    (job : v∈jobs true) (run : Realizes true a (along v [31,47]) R)
    (sum : ∑r∈R,cost r=4) : shape v ↔ physical R := by
  rw [patterns job]
  let s := along v [31,47]
  have same (j : ℕ) (hj : 0<j) : s.parts.count j=count R j := run.counts j hj
  have fixed : s.parts.sum=4 := run.state.total.symm.trans sum
  have lim (r : ℕ) (hr : r∈R) : cost r≤4 :=
    (single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hr).trans sum.le
  constructor
  · rintro ⟨_,two,three,four,_⟩
    change s.parts.count 2≤1 at two
    change s.parts.count 3=0 at three
    change s.parts.count 4=0 at four
    have nc (r : ℕ) (hr : r∈R) : ¬27∣r+1 := by
      intro h
      have small := lim r hr
      have lo := (factor27 r).mp h
      have occ := count_pos hr
      rcases (show cost r=3 ∨ cost r=4 by omega) with e|e
      · rw [e,←same 3 (by decide),three] at occ
        omega
      · rw [e,←same 4 (by decide),four] at occ
        omega
    exact ⟨nc,by rw [cost_two nc,←same 2 (by decide)];exact two⟩
  · rintro ⟨nc,cap⟩
    have no (j : ℕ) (high : 3≤j) : count R j=0 := by
      unfold count
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hr,e⟩ := mem_filter.mp hr
      exact nc r hr ((factor27 r).mpr (by omega))
    rw [cost_two nc] at cap
    exact ⟨fixed,(same 2 (by decide)).le.trans cap,
      (same _ (by decide)).trans (no 3 (by decide)),(same _ (by decide)).trans (no 4 (by decide)),
      (same _ (by decide)).trans (no 5 (by decide))⟩


private theorem budget_sum {R : Finset ℕ}
    (h : (∑r∈R,(r+1).factorization 3)+(47+1:ℕ).factorization 3=5) : ∑r∈R,cost r=4 := by
  change (∑r∈R,cost r)+cost 47=5 at h
  rw [show cost 47=1 by decide +kernel] at h
  omega

private theorem prefix_of_filter {i j k : ℕ} {R : Finset ℕ}
    (ij : i<j) (jk : j<k) (f : R.filter (·≤k)=({i,j,k}:Finset ℕ)) : Begins R [i,j,k] := by
  have inR {p} (hp : p∈({i,j,k}:Finset ℕ)) : p∈R :=
    (Finset.mem_filter.mp (f.symm ▸ hp)).1
  have choice {p} (hp : p∈R) (lo : p≤k) : p=i ∨ p=j ∨ p=k := by
    have m : p∈R.filter (·≤k) := Finset.mem_filter.mpr ⟨hp,lo⟩
    rw [f] at m
    simpa only [Finset.mem_insert,Finset.mem_singleton] using m
  have hi : i∈R := inR (by simp)
  have hj : j∈R.erase i := Finset.mem_erase.mpr ⟨by omega,inR (by simp)⟩
  have hk : k∈(R.erase i).erase j :=
    Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,inR (by simp)⟩⟩
  refine ⟨hi,?_,hj,?_,hk,?_,trivial⟩
  · intro p hp
    by_contra! low
    rcases choice hp (by omega) with e|e|e <;> omega
  · intro p hp
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp hp
    by_contra! low
    rcases choice m (by omega) with e|e|e <;> omega
  · intro p hp
    obtain ⟨nj,m⟩ := Finset.mem_erase.mp hp
    obtain ⟨ni,hm⟩ := Finset.mem_erase.mp m
    by_contra! low
    rcases choice hm (by omega) with e|e|e <;> omega

private theorem cost_count {a R v} (run : Realizes true a (along v [31,47]) R)
    (free : ∀r∈R,¬27∣r+1) : (R.filter (fun r=>9∣r+1)).card=(along v [31,47]).parts.count 2 :=
  (cost_two free).trans (run.counts 2 (by decide)).symm

theorem ones
    (reject : ∀{a : ℕ},262≤a → ∀U : Finset ℕ,
      Realizes true a ⟨[47,61,73,191],[1,1,1],277383617559,39,192⟩ U → False) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro a R ha pr bal unused budget absent small
  have free (r : ℕ) (m : r∈R) : ¬27∣r+1 :=
    fun h => absent r m ((by decide : 9∣27).trans h)
  have zero : (R.filter (fun r=>9∣r+1)).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro r m
    exact absent r (mem_filter.mp m).1 (mem_filter.mp m).2
  obtain ⟨job,run⟩ := live_from_h4 pr bal unused budget
  have shape := (equivalent job run (budget_sum budget)).mpr ⟨free,zero.le.trans (by decide)⟩
  have cnt := (cost_count run free).symm.trans zero
  rcases shape with e|e
  · rw [e] at cnt
    exact (by decide +kernel : (along [2,1,1,1] [31,47]).parts.count 2≠0) cnt
  · rw [e] at run
    have ord := prefix_of_filter (by decide : 61<73) (by decide : 73<191) small
    exact reject ha _ (realizes_after_three run ord (by decide) (by decide) (by decide))

end OMA.FortySevenThirdPhysical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := OMA.FortySevenThirdPhysical.ones OMA.FortySevenAdaptiveOnes.eliminated
