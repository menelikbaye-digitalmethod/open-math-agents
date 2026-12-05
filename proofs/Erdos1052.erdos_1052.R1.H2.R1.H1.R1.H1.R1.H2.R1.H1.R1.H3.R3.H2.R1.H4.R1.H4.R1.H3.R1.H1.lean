import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1

/-! Certify the fourteen possible least ordinary primes in the 61, 73, 127 residual balance. -/

/-! The least remaining ordinary prime in the two 61 rows of the 47 census exceeds 487 whenever it is at least 487. -/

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


theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo≤p ∧ p≤hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega


end OMA.ElevenReplaySound

/- The numerical pruning premise of the recursive exponent-eleven replay. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound




end OMA.ElevenReplayCap

/- Put the normalized exponent-eleven balance into the exact replay start node. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The part list uses the descending order of the published census job names. -/
def encode (v : Pattern) : List ℕ :=
  List.replicate v.fives 5 ++ List.replicate v.fours 4 ++ List.replicate v.threes 3 ++
  List.replicate v.twos 2 ++ List.replicate v.ones 1









end OMA.ElevenReplaySound


/- The q = 47 starting profiles and their least residual primes. The census and forest lemmas are by @kaleidoKurt. -/


/- Restore the H4 balance after the first two residual primes 31 and 47.
The forest and the census of @kaleidoKurt supply the verified transition. -/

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

def windowExponent (s : Node) (K : List ℕ) :=
  s.openPrimes.toFinset.card+(K.toFinset.filter (fun p => binaryRoot p=true)).card+s.parts.length

def tailNum (W k : ℕ) := (W+2)^k*(W+1)
def tailDen (W k : ℕ) := W^k*(W-3)
end OMA.FortySevenWindow

namespace OMA.FortySevenLeaf
structure Leaf where
  denominator : ℕ
  ceiling : ℕ
  primes : List ℕ
  divisors : List ℕ

abbrev Table := Array (List Leaf)
end OMA.FortySevenLeaf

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

/-- Every actual prime up to H belongs to K provided the eligible generated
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

namespace OMA.FortySevenLeafHint
open ElevenCensusReplay ElevenReplaySound FortySevenHint
open FortySevenLeaf (Leaf Table)

private def stateMatches (s t : Node) := s.denominator==t.denominator && s.twos==t.twos &&
  s.first==t.first && s.parts==t.parts && s.openPrimes==t.openPrimes

private theorem stateMatches_sound {s t : Node} (h : stateMatches s t=true) : s=t := by
  cases s;cases t
  simp only [stateMatches,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩:=h
  rfl

private def checkLeaf (s : Node) (l : Leaf) := s.denominator==l.denominator &&
  FortySevenCatalog.validate [] 1 s (.bound l.ceiling l.primes l.divisors)

private def finish (cs : List Node) (rows : Table) (s : Node) :=
  cs.any (stateMatches s) || (rows[s.denominator % rows.size]?.getD []).any (checkLeaf s)

private theorem finish_sound {a s S} (ha : 262≤a) (r : Realizes true a s S)
    (cs : List Node) (closed : ∀t∈cs,∀V,¬Realizes true a t V) (rs : Table) (h : finish cs rs s=true) : False := by
  simp only [finish,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨t,ht,eq⟩|⟨l,_,check⟩
  · exact closed t ht S (stateMatches_sound eq ▸ r)
  · simp only [checkLeaf,Bool.and_eq_true] at check
    exact FortySevenCatalog.validate_sound ha [] (fun _ hn => (List.not_mem_nil hn).elim) 1 check.2 r

inductive Plan where
  | exit
  | wnd (W : ℕ) (K ws : List ℕ) (rows : Table) (children : List (Node×Plan))

def replay (ends : List Node) : ℕ→Node→Plan→Bool
  | 0,_,_ => false
  | _+1,s,.exit => ends.any (stateMatches s)
  | fuel+1,s,.wnd W K ws rows children => windowCore s W K ws (finish (children.map Prod.fst) rows) &&
    children.all (fun e => replay ends fuel e.1 e.2)

theorem replay_sound {a : ℕ} (ha : 262≤a) (ends : List Node) (close : ∀t∈ends,∀V,¬Realizes true a t V)
    (fuel : ℕ) {s S plan} (ok : replay ends fuel s plan=true) (r : Realizes true a s S) : False := by
  induction fuel generalizing s S plan with
  | zero => simp [replay] at ok
  | succ n ih =>
    cases plan with
    | exit =>
      obtain ⟨t,ht,eq⟩ := List.any_eq_true.mp ok
      exact close t ht S (stateMatches_sound eq ▸ r)
    | wnd W K ws rows cs =>
      simp only [replay,Bool.and_eq_true] at ok
      apply windowCore_sound r ha W K ws _ _ ok.1
      intro u U current checked
      apply finish_sound ha current _ _ rows checked
      intro t ht V real
      obtain ⟨⟨j,z⟩,hz,rfl⟩ := List.mem_map.mp ht
      exact ih (List.all_eq_true.mp ok.2 (j,z) hz) real
end OMA.FortySevenLeafHint

/- Removing the least ordinary prime 487 from the original 47-branch balances. -/
namespace OMA.FortySevenMin487
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

private theorem parts_sum (v : Pattern) : (encode v).sum=value v := by
  simp [encode,value,List.sum_replicate]
  omega

private theorem counts {S : Finset ℕ} (small : ∑p∈S,cost p≤5) (j : ℕ) (hj : 0<j) :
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

private theorem source257 {p : ℕ} (odd : Odd p) : 257*((2^(8*p)+1)/257)=2^(8*p)+1 := by
  have hv : 257∣2^(8*p)+1 := by
    rw [pow_mul,show (2:ℕ)^8=256 by decide]
    change (256+1:ℕ)∣256^p+1
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 256 1
  exact Nat.mul_div_cancel' hv

theorem root487 {p z G b D : ℕ} {S : Finset ℕ} (O : List ℕ) (podd : Odd p)
    (pr : ∀r∈S, r.Prime ∧ r∉({257,331,661}:Finset ℕ))
    (bal : ((2^(8*p)+1)/257)*2^z*(∏r∈S,(r+1))=2^(8*p+1)*G*(∏r∈S,r))
    (free : ∀r∈S,¬257∣r+1) (budget : ∑r∈S,cost r=b) (b5 : b≤5)
    (mem : 487∈S) (lower : ∀r∈S,487≤r) (nd : O.Nodup)
    (old : ∀r∈O,r.Prime ∧ 5≤r ∧ r≤487) (scalar : 61*D=257*G*487)
    (den : D=denominator b O.toFinset) :
    let T := S.erase 487
    let parts := encode (partition T)
    Realizes true (8*p) ⟨O,parts,D,z+3,488⟩ T ∧ value (partition T)=b := by
  let T := S.erase 487
  let parts := encode (partition T)
  have rem (r : ℕ) (hr : r∈T) : r∈S ∧ 488≤r := by
    obtain ⟨ne,m⟩ := mem_erase.mp hr
    have high := lower r m
    exact ⟨m,by omega⟩
  have sum : ∑r∈T,cost r=b := by
    have eq := add_sum_erase S cost mem
    change cost 487+(∑r∈T,cost r)=∑r∈S,cost r at eq
    rwa [show cost 487=0 by decide +kernel,zero_add,budget] at eq
  have valueEq := (partition_value T (bounded_cost (sum.le.trans b5))).trans sum
  have parts_b : parts.sum=b := (parts_sum _).trans valueEq
  have raw : (2^(8*p)+1)*2^z*(∏r∈S,(r+1))=2^(8*p+1)*(257*G)*(∏r∈S,r) := by
    calc
      _ = 257*(((2^(8*p)+1)/257)*2^z*(∏r∈S,(r+1))) := by
        rw [←source257 podd]
        have dv : 0<257 := by decide
        rw [Nat.mul_div_cancel_left _ dv]
        ring
      _ = _ := by rw [bal];ring
  rw [←mul_prod_erase S (fun r : ℕ => r+1) mem,←mul_prod_erase S (fun r : ℕ => r) mem] at raw
  have tail : (2^(8*p)+1)*2^(z+3)*(∏r∈T,(r+1))=2^(8*p+1)*D*(∏r∈T,r) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<61 by decide)
    calc
      _ = (2^(8*p)+1)*2^z*((487+1)*(∏r∈T,(r+1))) := by rw [pow_add];ring
      _ = 2^(8*p+1)*(257*G)*(487*(∏r∈T,r)) := raw
      _ = 2^(8*p+1)*(61*D)*(∏r∈T,r) := by rw [scalar];ring
      _ = _ := by ring
  have fixed : Disjoint (excluded true).toFinset T := by
    have table : ∀x∈(excluded true).toFinset,
        x<488 ∨ x∈({257,331,661}:Finset ℕ) := by decide +kernel
    apply disjoint_left.mpr
    intro r old memT
    rcases table r old with low|bad
    · have := (rem r memT).2;omega
    · exact (pr r (rem r memT).1).2 bad
  have eD : D=denominator parts.sum O.toFinset := parts_b ▸ den
  refine ⟨?_,valueEq⟩
  refine ⟨?_,eD,nd,?_,counts (sum.le.trans b5),parts_b.trans_le b5,fun r hr => (rem r hr).2,fixed,by change 2≤488;decide⟩
  · refine ⟨fun r hr => ⟨(old r (List.mem_toFinset.mp hr)).1,(old r (List.mem_toFinset.mp hr)).2.1⟩,
      fun r hr => ⟨(pr r (rem r hr).1).1,by have := (rem r hr).2;omega⟩,?_,
      fun r hr => free r (rem r hr).1,sum.trans parts_b.symm,?_⟩
    · apply disjoint_left.mpr
      intro r ho ht
      have := (old r (List.mem_toFinset.mp ho)).2.2
      have := (rem r ht).2
      omega
    · change (2^(8*p)+1)*2^(z+3)*(∏r∈T,(r+1))=2^(8*p+1)*denominator parts.sum O.toFinset*(∏r∈T,r)
      rwa [←eD]
  · simp [encode]

theorem profiles_two (v : Pattern) (sum : value v=2) : encode v=[2] ∨ encode v=[1,1] := by
  rcases v with ⟨a,b,c,d,e⟩
  change a+2*b+3*c+4*d+5*e=2 at sum
  have eq : (a=0 ∧ b=1 ∧ c=0 ∧ d=0 ∧ e=0) ∨ (a=2 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0) := by
    have : e=0 := by omega
    have : d≤1 := by omega
    have : c≤1 := by omega
    have : b≤2 := by omega
    interval_cases d <;> interval_cases c <;> interval_cases b <;> omega
  rcases eq with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide +kernel

theorem profiles_four (v : Pattern) (sum : value v=4) :
    encode v=[4] ∨ encode v=[3,1] ∨ encode v=[2,2] ∨
      encode v=[2,1,1] ∨ encode v=[1,1,1,1] := by
  rcases v with ⟨a,b,c,d,e⟩
  change a+2*b+3*c+4*d+5*e=4 at sum
  have eq : (a=0 ∧ b=0 ∧ c=0 ∧ d=1 ∧ e=0) ∨ (a=1 ∧ b=0 ∧ c=1 ∧ d=0 ∧ e=0) ∨
    (a=0 ∧ b=2 ∧ c=0 ∧ d=0 ∧ e=0) ∨ (a=2 ∧ b=1 ∧ c=0 ∧ d=0 ∧ e=0) ∨
    (a=4 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0) := by
    have : e=0 := by omega
    have : d≤1 := by omega
    have : c≤1 := by omega
    have : b≤2 := by omega
    interval_cases d <;> interval_cases c <;> interval_cases b <;> omega
  rcases eq with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide +kernel

end OMA.FortySevenMin487

namespace OMA.Min487H2P211
open ElevenCensusReplay ElevenReplaySound FortySevenLeafHint
open FortySevenLeaf (Table)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s7 : Node := ⟨[71,487,3547,6007,6091],[],1153261657260735871,61,6673⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k7 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d7 : Table := #[[],[⟨604491742899066910023259,335445,[],[3,5]⟩,⟨79231337233523598963658580389,449227,[],[3,11,3,3,5]⟩,⟨2535389783536909899459145881169,515190,[],[3,457,11,5,3,5,5,3]⟩,⟨19343636529338373091371439,375873,[],[3,5]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w7 : replay k7 2 s7 (.wnd 262110 [8191,15583,16381,131071,194911] [0,3,7,3,0,181,3,7,3,5,3,7,3,0,3,7,3,13,3,7,3,0,41,3,5,3,19,41,3,5,3,13,3,3,0,3,5,3,23,3,5,3,23,3,3,13] d7 (k7.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x7 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s7 U) : False := by
  apply replay_sound ha k7 _ 2 w7 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s6 : Node := ⟨[71,751,761,887,15583,16381],[],2361191258057644070917,72,131071⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k6 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d6 : Table := #[[],[⟨182687704701323504930863379216493547414111254161,83608402543,[],[3,3,5,0,5,7,3,0,5]⟩,⟨11150372600260958116067671153336816070817307,179186039913,[],[3,223,19,3,0,3,5,3,7,3,3,5,23,3,3,5,3,0,4073,3]⟩,⟨21778071487087743891068983141019612882599,73509247807,[],[3,3,5,23,3]⟩,⟨6739986669605635497460002992248984010067264312301779567548591014319,43052098202,[],[]⟩],[⟨5986310707097824711469279634889068114470414789553407,182495143168,[],[3,223,3,5,17,3,5,3,17,3,5,3,23,3,3,5,7,3,3,11,3,0,3,31]⟩,⟨22300745208687204998096552451326131853138867,35131103002,[],[]⟩,⟨365375409351690023943500431458282114470969675927,269730875563,[],[3,223,7,3,5,3,5,3,3,7,3,0,3,11,5,3]⟩],[⟨11692013102102236186857598759290258137221111755961,54145156107,[],[]⟩,⟨178405961653907829716388756870724507822583087,38038002756,[],[]⟩],[⟨22300745198837650441111610056467066406755097,1162150478719,[],[223,3,7,3,5,3,23,3,3,1511,3,5,3,11,3,7,3,677,3,5,3,3533,3,2243,3,5,3,17,3,0,3,7,3,7,3,5,3,19,3,0,3,0]⟩,⟨182687704741672615323157652870020881812614146611,38813078715,[],[]⟩,⟨1532495540915902049191157729968665881060442238554434537,490269231905,[],[3,223,3,3,0,3,0,7,3,5,3,17,3,5,0,3,11,3,5,3,677,7,3,5]⟩,⟨44601490404485561737799802432539686698085679,84104840302,[],[3,3,3,17,5,7]⟩,⟨12554203476355316088285944958332749140346813012258835143169,35985111209,[],[]⟩],[⟨100433627769343997269251666002464592522478175419534741850951,572614871041,[],[3,223,3,7,3,0,3,0,3,5,3,23,17,3,5,3,5,3,1511,3,17,3,5,5,3,677,3,7,3,5,3,3,3,11,3,3,0,3]⟩,⟨11417981544600000035551509335051843407876127029,69614269148,[],[3,17,0,5,7,3,23,3,3,4073,3,0,5,3,29]⟩,⟨87112285959696779712770988442923929666767,43655094946,[],[]⟩,⟨1684996667061723549173590575022523908161988992443817696716894011823,83139331601,[],[3,3,3,3,17,19,3,5]⟩],[⟨49039857321254895247406211424669164541945275300326549191,65162261391,[],[3]⟩,⟨23384026197616419302809345709479111691294181324469,1307292783479,[],[223,3,7,3,5,3,23,3,3,5,3,7,3,11,3,7,3,677,3,5,5,3,13,3,3,3533,3,2243,3,5,3,17,3,3,5,3,3623,0,3,7,3,7,3,5,3,19,1607,3,5,3,3,0,3,0]⟩,⟨91343852342300576984603985822644995885291609009,160267404685,[],[3,223,7,3,17,3,0,3,5,3,7,3,23,3,3,5,3,0]⟩],[⟨10889035744285569022846960187353218068377,61879669190,[],[0,23,3,3,3,0,5,29]⟩,⟨191561942644895250718890525946436492657466935809336397,94058798040,[],[3,3,17,0,5,7,3,3,0,5,3]⟩,⟨1461501637701390149752683055188610944162088161431,55227336291,[],[7]⟩],[⟨12259964327842187783949362338657833838794772466727003847,241159353692,[],[3,223,3,7,3,17,3,5,3,17,3,5,3,7,3,7,3,3,11,3,0,3,0]⟩,⟨187072209582488868380038926066007455389129945963651,2896628923872,[201595027327],[3,223,3,7,3,0,3,0,3,0,3,7,19,3,0,3,7,3,0,3,11,3,7,3,5,3,677,3,5,3,7,3,5,3,113,3,3,5,3,13,3,5]⟩,⟨365375409377759785718119159691890522319696895407,113586386986,[],[3,3,3,3,17,5]⟩],[⟨2923003275665657318707851496220535493147413161087,52412194325,[],[]⟩,⟨45671926176210964642494122844102492013706471987,75959661825,[],[3,3,3,0,5,3,3,0,3]⟩,⟨178405961641178453846759570464415411027088407,47185335171,[],[]⟩,⟨3138550868456115798821979834216741466034848366147971062273,65834337059,[],[3,3]⟩],[⟨12259964330549970745470748919650627815747967167498774997,60913025993,[],[3]⟩,⟨10633823970907709437893943344607736359,32165348706,[],[]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w6 : replay k6 2 s6 (.wnd 43647960786 [524287,908287,1048573,1163263,1994623,2664547,3633151,4425571,6152191,6915967,16777183,33548287,49217527,55288483,98435053,148897663,170531071,196870111,232479151,255311743,442307863,442621951,465042943,585227263,756731347,1191178927,1321466767,1574961151,1595929627,1770163621,2147477503,2147483647,3191865343,3540972571,3720347647,4084987903,4127256127,6299826583,6988884103,7081951231,7440687103,12599687167,12890419747,14163890287,14881390591,18127142911,18727269403,19058862847,20109794623,21827953183,24215412223,31403858911,32673935743,32679903103,36254254657] [0,3,7,3,47,3,31,3,7,3,233,3,0,3,7,3,31,5,67,5,13,7,24391,61,7,5,3,17,3,5,3,5,3,13,3,5,5,3,11,23,3,5,797,3,37,5,3,11,9241,3,5,3,5,3,29,3,11,3,13,3,11,3,5,3,43,3,7,3,227,3,5,3,36353,43,3,5,3,53,263,3,5,3,103,5,3,809,3,5,3,5,3,7,3,5,3,79,3,13,3,7,3,5,3,53,3,5,3,5,3,7,3,5,3,0,373,3,83,3,7,3,19,7,3,7607,3,89,3,7,7,3,11,3,17,3,7,5,3,13,3,5,3,47,3,5,3,103,3,5,3,281,3,5,3,0,3,5,3,11,3,5,0,3,5,3,7,3,5,3,13,397,3,5,3,1483,3,5,3,23,3,5,3,19,3,5,3,17,3,5,3,33773,61,3,5,3,7,3,5,3,53,3,5,3,19,3,0,3,0,3,13,3,1123,3,0,3,13,3,11,3,61,3,19,3,29,3,223,3,11,7,3,2267,3,2411,3,7,3,379,3,13,3,7,7,3,5,3,1153,3,5,3,41,3,5,3,7,5,3,7,3,5,3,0,3,5,3,0,3,5,3,5,3,43,3,5,3,0,3,5,3,37,3,5,3,53,5,3,7,3,5,3,13,3,5,3,0,3,5,3,7,11,3,5,3,7,3,5,3,0,3,5,3,0,3,5,0,3,5,3,0,3,5,3,7,3,5,3,59,3,5,3,19,3,233,3,7,3,0,3,1381,3,7,3,7247,3,11,3,7,5,5,41,263,3,5,3,0,3,5,3,139,3,5,3,7,3,5,3,89,3,5,0,173,367,17,3,5,3,7,3,5,3,0,3,0,3,0,3,1873,3,719,3,37,3,13,3,0,3,0,3,3,3,5,3,17,3,19,3,3,0,3,3,5,3,11,3,29,3,5,3,11,3,5,3,3,241,3,5,3,3,5,3,11,3,3,5,3,6959,3,5,3,11,3,0,3,71,3,13,3,17,3,3,0,3,5,3,11,3,5,3,97,3,3,17,3,5,3,37,3,5,3,17,3,5,3,0,3,5,3,3,3,19,3,3,0,3,3,11,3,3,2579,3,3,17,3,19,3,13,3,17,3,0,3,0,3,3,23,3,17,3,3,401,3,29,3,3,0,3,173,3,37,3,89,3,5,3,127,3,5,3,71,3,3,11,3,73,3,31,3,547,3,1637,3,7,3,5,3,3041,3,5,3,13,3,5,3,7,3,5,7,7,3,29,3,7,3,0,3,89,3,7,3,19,3,0,3,7,3,59,5,7,3,5,90023,3,2767,140269,3,13,13,3,7,13,3,5,3,5,3,13,3,5,3,0,3,5,5,3,0,3,5,7,3,5,3,0,19,3,5,3,7,3,11,3,2731,3,7,3,997,3,167,3,7,5,3,79,3,5,3,59,3,5,3,7,3,0,3,1051,3,347,3,0,3,13,3,41,3,19,3,3,3,13,3,367,3,5,3,43,3,5,3,0,3,5,3,163,3,5,3,601,3,29,2003,3,5,3,113,3,3,0,3,5,3,7,3,5,3,821,3,5,3,11,3,5,3,3,3,3,3,3,163,3,887,3,3203,3,3,7,3,3,13,3,17,3,11,3,31,3,3,7,3,727,3,198647,3,13,3,5,3,11,3,23,3,5,3,0,3,3,11,3,5,3,13,3,3,0,3,7,3,13,3,3,30467,3,11,3,7,3,13,3,307,3,0,3,31,3,2687,3,3,13,3,0,3,7,3,0,3,3,7,3,17,3,0,3,7,3,3,11,3,61,3,7,3,50053,3,45893,3,17,3,5,3,7,3,5,3,17,3,5,3,233,3,3,0,3,17,3,7,3,8747,3,83,3,7,3,0,3,3,5,3,59,3,5,3,11,3,5,3,149,3,5,3,17,3,5,29,3,5,3,76441,101,3,173,3,0,571,3,11,3,0,3,23,3,19,3,0,3,11,3,0,3,89,0,3,59,3,19121,5,3,29,3,5,3,23,3,7,3,19,3,11,3,3,5,3,967,3,5,3,31,3,5,3,7,3,5,3,11,3,3,7,3,5,3,3,7,3,73,3,11,3,5,3,13,3,5,3,0,89,3,17,3,907,3,11,3,59,3] d6 (k6.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x6 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s6 U) : False := by
  apply replay_sound ha k6 _ 2 w6 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s5 : Node := ⟨[71,487,751,761,887],[],4504728766546273,53,6673⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k5 : List Node := [s6]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d5 : Table := #[[],[⟨73791961924794498013,947264,[131071,524287,908287],[0,3,0,3,19,13,3,0,5,3,17,3,29,3,23,3,3,3,43,3,5,3,3,5,3,571,3,7,3,5,13,3,7]⟩,⟨4722602370445106278133,1281324,[131071,524287,1163263],[0,3,0,3,3,5,3,3,19,3,5,3,17,3,29,3,3,23,3,5,3,43,3,5,3,0,3,571,3,7,3,5,13,3,7,3]⟩,⟨73795783744983990733,117305,[],[]⟩,⟨4722846962628530103653,137614,[131071],[0]⟩,⟨2361313548456027777397,1014792,[131071,262111,524287,908287],[0,3,0,17,3,13,3,5,3,0,3,13,3,0,3,29,3]⟩,⟨151121404966407360585677,1490588,[131071,262111,524287,1048447],[0,3,0,3,17,3,13,3,5,3,3,5,3,0,3,0,3,29,3]⟩],[],[⟨2361445334003776663463,144161,[131071],[0,13]⟩,⟨1180667700064108576087,993216,[131071,262111,524287,908287],[0,3,0,3,5,0,3,13,3,0,5,3,17,3,29,3,3,5,3,3,5,3,571,3,7,3,5]⟩,⟨75561401724395999479967,1366860,[131071,262111,524287,1048447,1163263],[0,3,0,3,3,5,3,3,5,3,0,3,0,5,3,17,3,29,3,3,3,5,3,0,3,3,571,3,7,3,5]⟩,⟨147582558115807929703,960392,[131071,524287,908287],[0,3,0,17,3,13,3,19,13,3,0,3,29,3,23,3,3,43]⟩,⟨9445117335467946725423,1376092,[131071,524287],[0,3,0,3,17,3,13,3,5,3,3,19,3,3,29,3,23,3,5,43]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w5 : replay k5 2 s5 (.wnd 131070 [8191,15583,16381,56767,108061] [0,3,7,3,7,181,3,7,5,3,7,0,3,7,3,3,23,3,0,3,5,3,113,3,3,7,3,97,3,0,3,5,3,3,5,3,23,17,0,3,3] d5 (k5.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x5 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s5 U) : False := by
  apply replay_sound ha k5 _ 2 w5 r
  intro n hn
  simp only [k5,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl
  · exact x6 ha
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s4 : Node := ⟨[15583,108061,1048573,3633151,49209343,67108351],[],5444517891973005747701275070642287413449,133,485659777⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k4 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d4 : Table := #[[]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w4 : replay k4 2 s4 (.wnd 1533658383936 [536866807,2147477503,2147483647,226620342271,453240684541] [233,3,0,3,7,3,31,3,223,3,7,3,557,0,3,9241,3,5,3,17,3,5,3,7,5,3,29,3,5,3,1511,3,5,29,3,5,3,59,3,5,3,7,3,5,0,3,7,3,761,3,11,3,7,3,18583,3,3,5,3,607,3,5,3,137,3,5,3,3,379,3,13,3,7,3,28603,3,631,3,5,3,0,3,5,3,7,3,5,3,13,3,43,3,13,3,7,3,107,3,0,3,7,19861,5,3,17,7,3,5,3,89,3,5,3,11,3,5,3,5,3,13,3,173,3,7,3,19,3,5,3,181,3,5,3,13,3,5] d4 (k4.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x4 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s4 U) : False := by
  apply replay_sound ha k4 _ 2 w4 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s3 : Node := ⟨[71,487,761,887,6007],[],36031831825091161,56,6673⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k3 : List Node := [s4]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d3 : Table := #[[],[⟨79228164156130363808954076919,675569311,[],[233,2113,3,3,3,0,61,3]⟩,⟨10141204972263814926072839020279,833011927,[],[233,5,2113,3,3,61,3]⟩,⟨664614015054271336706385754028464921,619621250,[],[233,3,5,7]⟩],[],[],[],[⟨4951760327459500204470097223,465177933,[],[]⟩,⟨633825319432261514638163158343,524957453,[],[5,3]⟩,⟨40564819778216558044005185198927,1136840237,[691194991],[233,3,3,3,5,3,5,3,5,3,0,3,0,3,61,3,179,3]⟩,⟨5192296911274633284422988471593807,6300876512,[691194991,1595929627,2147483647,3191865343],[233,3,0,3,5,3,7,3,3,5,3,607,3,5,3,59,3,5,3,5,3,0,3,0,3,0,3,127,3,3,5,3,11,61,3,7,3,3,179,3,7,3,11,3,23]⟩,⟨664614013990835958253731600305011601,660552525,[536866807],[233,0,5,7]⟩,⟨40564820510901572319362094982583,435646103,[],[]⟩,⟨5192297005058314744338598882162103,496112669,[],[]⟩,⟨324518562763320987858181472355467,498990956,[],[]⟩,⟨2596148496237017046074517799733087,542725017,[],[233,3,5]⟩,⟨10633824166217313793881685824528086729,850969792,[],[233,3,5,3,7]⟩,⟨332307002872380674463591621973781567,1184951167,[],[233,3,79,3,3,5,3,5,3]⟩,⟨42535296201063317006178694944519978047,1772588842,[],[233,3,79,3,5,3,3,5,3,5,3]⟩,⟨2658456085352094416394364554173410319,396859537,[],[]⟩,⟨2658456012133725705112716402428032883,1809889911,[1073733343],[233,3,3,5,3,5,3,0,5,3,43,3]⟩,⟨21267648048986445999188904605738436263,10229415768,[1073733343,2147477503,2147483647],[233,3,0,3,7,5,3,53,3,3,5,3,607,3,0,3,5,3,5,3,0,3,5,43,3,13,3]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w3 : replay k3 2 s3 (.wnd 485659776 [15583,56767,108061,131071,524287,908287,1048573,1163263,1816543,1994623,3633151,4194271,4425571,6915967,16777183,18285307,23718847,29064703,33554167,37224163,49209343,55288483,67108351,73141231,110584063,148897663,255311743,297793303,379501567,442307863,442621951,465042943] [3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,5,5,3,13,3,31,3,5,3,0,5,3,7,5,3,0,17,3,5,5,3,13,3,2239,3,5,3,229,3,5,3,5,3,19,3,61,3,5,3,7,3,13,3,11,3,61,3,7,3,0,3,229,3,7,3,2267,3,2411,3,7,5,3,7,3,5,3,0,5,3,7,3,5,3,1931,3,5,3,43,3,5,3,0,3,5,3,7,3,5,3,13,3,11,3,5,3,7,3,5,3,0,0,3,5,3,0,3,5,3,7,11,3,13,3,0,3,71,3,0,3,11,17,3,13,3,7,3,11,3,17,3,7,3,7,3,5,3,0,3,5,3,0,3,5,3,7,5,3,7,3,5,3,0,3,5,3,139,3,5,3,41,3,5,3,19,3,5,3,7,3,5,3,0,3,5,3,15053,3,23,3,0,3,13,3,0,3,0,3,1873,3,719,3,37,3,3,7757,3,43,3,5,3,3,0,3,5,3,3,5,3,61,3,5,5,3,113,3,5,3,17,3,5,3,37,3,5,3,17,3,3,17,3,31,3,11,3,3,11,3,73,3,3,0,3,0,3,149,7,3,5,3,3041,3,5,3,13,0,3,5,3,23,3,5,3,7,3,5,3,47,3,5,349,3,61,3,5,23,3,73,3,7,3,257,3,11,7,3,17,3,31,3,7,3,5,3,17,3,5,3,0,3,5,3,47,3,31,3,0,3,13,3,0,5,3,23,3,5,3,0,3,5,3,7,3,5,3,821,3,3,3,307,3,13,3,7,3,11,3,3,0,3,5,3,3,7,3,5,3,3,23,3,7,3,149,3,0,3,17,3,7,3,8747,3,61,3,211,3,7,3,17,3,59,17,3,5,3,59,3,5,3,11,3,5,3,0,3,571,3,11,3,0,3,23,3,19,3,0,3,23,3,3,13,3,7,3,733,3,11,3,7,3,17,3,3,11,3,41,6389,3,5,3] d3 (k3.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x3 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s3 U) : False := by
  apply replay_sound ha k3 _ 2 w3 r
  intro n hn
  simp only [k3,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl
  · exact x4 ha
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s2 : Node := ⟨[71,127,487,2251,3547],[],9010747866686791,54,6673⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k2 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d2 : Table := #[[⟨18891711626114573242289,117775,[],[]⟩,⟨604526379449426399473709,133347,[131071],[0]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w2 : replay k2 2 s2 (.wnd 131070 [8191,15583,16381,36067,72031] [0,3,7,3,53,181,3,7,5,3,7,0,3,7,3,41,3,5,3,13,3,11,3,0,3,0,3,5,3,3,5,3,7,3,7,3,5,3,23,3,3,0,3] d2 (k2.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x2 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s2 U) : False := by
  apply replay_sound ha k2 _ 2 w2 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s1 : Node := ⟨[37,71,487,761,2251],[],563225499828623,50,6673⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k1 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d1 : Table := #[[]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w1 : replay k1 2 s1 (.wnd 72072 [8191,15583,16381,36037,72031] [0,3,7,3,181,3,5,3,0,3,7,3,11,3,0,5,3,113,3,0,3,5,3,5,3,3,3,19,3,3,0,7,3,11] d1 (k1.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x1 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1 U) : False := by
  apply replay_sound ha k1 _ 2 w1 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s0 : Node := ⟨[37,47,71,127,487],[1,1],17663072260653,45,488⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k0 : List Node := [s1,s2,s3,s5,s7]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d0 : Table := #[[],[⟨4514408498773911,6684,[],[]⟩,⟨2253322063081811,82900,[8191,15583,36067,56767,72031],[0,3,7,3,3,11,3,0,3,23,3,0,3,0,3,5,3,5,3,7,3,5,3,23,3,3,0,3]⟩,⟨1153869674302400779,68156,[8191,13627,15583],[0,3,7,3,41,3,5,41,3,5,3,3,0,3,19,3,0,3,5,3,5,3,7]⟩],[⟨18487191957890900479,7314,[],[]⟩,⟨281922965820157,8812,[8191],[0,3]⟩,⟨144336215493357749,9144,[8191],[0,3]⟩],[⟨144342252222937841,8901,[8191],[0,3,3]⟩],[⟨9024038662602219,8576,[7103,8191],[0,3,5,0]⟩,⟨144412311735868601,6806,[],[]⟩,⟨36051344178524159,89548,[8191,15583],[0,3,7,3,41,3,5,3,3,7,3,3,7,3,3,0,3,5,3,5,3,23,3]⟩],[⟨1128740206292187,6360,[],[]⟩,⟨72123738635361587,61068,[8191,13627,15583,36037],[0,3,7,41,3,5,3,0,3,19,5,3,113,3,0,3,3,19,3,3,0]⟩,⟨288502711830380543,14833,[8191],[0,41,3,41,3,3,3]⟩],[⟨1127738217649229,8590,[8191],[0,3]⟩,⟨9239132791682792759,9381,[8191],[0,3,3]⟩,⟨2254517839864447,11614,[8191],[0,3,3,7]⟩,⟨2255324126220933,10240,[8191,9011],[0,3,0,3,3,3,5]⟩],[⟨9019752819650179,10061,[8191],[0,3,3,3]⟩],[],[⟨2257490958930693,7142,[7103],[5,0]⟩,⟨9018753862125873,49960,[8191,9011,15583,36067,46751,48767],[0,3,7,11,5,23,41,3,5,13,31,3,7,3,0,67,11,3,0,3,13,5,0,3,5,3,73,37,0,3,5,3,5,43,137,3,0]⟩],[⟨4618152035791730473,11429,[8191],[0,3,3,3,3]⟩,⟨36055588590056963,75368,[8191,15583,56767],[0,3,7,3,13,3,7,3,23,3,0,3,7,3,3,0,3,5,3,5,3,23,3]⟩],[⟨9028112983554659,6045,[],[]⟩,⟨2253687716101583,66856,[8191,9007,15583,36067],[0,3,7,3,41,3,5,3,0,3,137,3,0,3,5,3,5,3,7,3,5,3,3,0]⟩,⟨288548745730541159,12690,[8191],[0,41,3,3,3,3]⟩],[⟨72241239243011933,6295,[],[]⟩,⟨9244003802656045091,7170,[],[3]⟩,⟨72171291774361921,8888,[8191],[0,3,3]⟩,⟨564211344730283,6264,[],[]⟩],[⟨577406792604202823,9767,[8191,9397],[0,3,3,3,3,3,0]⟩,⟨282059802992677,6754,[],[]⟩,⟨1154322780244722589,13182,[8191],[0,3,5,3,3,3,3,7]⟩,⟨4508024335684813,14265,[8191],[0,13,3,3,3,3,7]⟩,⟨9015377018988139,61740,[8191,15583,56767],[0,3,7,3,7,3,3,23,3,0,3,7,3,3,0,3,3,5,3]⟩],[⟨281982806090283,8886,[7103,8191],[0,3,3,5,0]⟩,⟨563725922307369,46500,[7103,8191,9011,14207,15583,15761,36037,36527],[0,3,7,11,5,5,3,23,7,0,3,7,0,67,11,3,0,3,13,5,3,5,3,5,43,137,3,19,3,0,0,5,0,7,3,11,0,29]⟩,⟨2310162410397782527,8559,[8191],[0,3]⟩,⟨2256474918419011,6759,[6673],[0]⟩],[⟨4622588986903749033,7633,[7103],[5,0]⟩,⟨36090229477288323,9401,[7103,8191],[0,3,3,5,0]⟩,⟨36089978032569997,8260,[8191],[0]⟩,⟨1128101191659881,7176,[],[3]⟩,⟨18467401658346412613,14305,[8191],[0,3,41,3,3,3,3,3]⟩,⟨144181705444117303,121392,[8191,15583],[0,3,7,3,13,3,7,3,41,3,5,3,13,3,7,3,97,3,0,3,5,3,5,3,23,3,3]⟩],[⟨577919815076529969,7131,[7103],[5,0]⟩,⟨4512029688270939,8565,[7103,8191],[0,3,5,0]⟩,⟨4511998252448821,7523,[],[]⟩,⟨147714622851780160541,67212,[8191,15583,24571,36067],[0,3,7,3,3,0,3,41,3,5,41,3,5,3,3,0,3,5,3,5,3,7,3,5,3,3,0]⟩],[⟨4509056744740833,52888,[7103,8191,14207,15583,15761,36037,36527,46751],[0,3,7,11,5,23,41,3,5,23,5,3,113,23,7,0,3,0,3,13,5,0,3,5,3,5,43,137,3,19,3,0,0,5,0,7,3,11,0,29]⟩,⟨18478223168121810439,9393,[8191],[0,3,3]⟩],[⟨9233045194314312373,61096,[8191,15583,24571,36037],[0,3,7,3,0,3,41,3,5,5,3,113,3,0,3,3,5,3,3,19,3,3,0,7,3,11]⟩,⟨2256209289468223,7165,[6673],[41,0]⟩,⟨72111011655208723,75604,[8191,15583,56767],[0,3,7,3,41,3,5,3,7,3,3,23,3,0,3,0,3,5,3,5,3,23,3]⟩],[⟨73939721494746821387,7747,[],[3]⟩,⟨577274233939536697,9936,[8191],[0,3,3,3]⟩],[⟨70527019026579,7131,[7103],[5,5,0]⟩,⟨1127191112009189,12223,[8191],[0,3,3,3,3,3,7]⟩,⟨281920442114081,8862,[6673,8191],[0,3,3,0]⟩,⟨36074597643355487,11029,[8191],[0,3,3,3,3]⟩],[⟨1155749504583597061,6540,[],[]⟩,⟨9023355733519991,7820,[6673],[41,3,0]⟩,⟨36939066949402030561,12969,[8191],[0,3,41,3,3,3,3]⟩,⟨288396698615808491,97108,[8191,15583,56767],[0,3,7,3,13,3,7,41,3,5,3,3,23,3,0,3,0,3,5,3,5,3,23,3]⟩],[⟨282233346122349,6700,[],[]⟩,⟨72138021903848361,14352,[8191],[0,11,41,41,3,3,13,3,73,3,5,43]⟩],[⟨144415825960091599,7687,[],[]⟩,⟨1127506752994469,9825,[8191,9007],[0,0,3,3,3]⟩],[⟨564310923233227,5806,[],[]⟩,⟨140868927766999,60024,[8191,9007,15583,36037],[0,3,7,5,3,113,0,3,137,3,0,3,3,5,3,3,19,3,3,3,0,7,3,11]⟩,⟨2257304387552503,5743,[],[]⟩,⟨72146012233873003,11425,[8191],[0,3,3,3]⟩],[⟨73900759892994056063,10393,[8191],[0,3,3,3]⟩,⟨18033140697823879,13472,[8191],[0,41,3,5,3,3,7]⟩,⟨564422678455281,6134,[],[]⟩,⟨18039589915058781,11459,[8191],[0,3,29,3,3,3,5]⟩],[⟨9028418667373059,6809,[],[]⟩,⟨4510401034505137,9286,[8191],[0,3,3,3,3]⟩,⟨9016968156343691,12924,[8191],[0,3,5,3,3,3]⟩,⟨36068842447913399,12611,[8191],[0,3,41,3,3,3]⟩],[⟨141094991309759,5527,[],[]⟩,⟨1128192614552067,7875,[7103],[3,5,0]⟩,⟨18054544050880193,6298,[],[]⟩,⟨288362748975225863,121996,[8191,15583],[0,3,7,3,41,3,5,3,41,3,5,3,13,3,7,3,11,3,0,3,5,3,5,3,23,3]⟩],[⟨18045785153891513,8051,[],[3,3]⟩,⟨2257664566228639,5391,[],[]⟩,⟨563580773662843,50036,[8191,9007,15583,36067],[0,3,7,3,23,3,0,3,137,3,0,3,3,5,3,3,5,3,3,0]⟩],[⟨2311283695750968247,6799,[],[]⟩,⟨18045030437075357,8249,[8191],[0]⟩],[⟨36109256793788127,7182,[7103],[3,0]⟩,⟨1127363932557661,43128,[6673,8191,15583],[0,3,7,41,3,5,5,3,3,0,3,3,5,3,53,3,0,3,5]⟩,⟨144257720226586147,14171,[8191,13627],[0,41,3,0,3,3,3]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w0 : replay k0 2 s0 (.wnd 6672 [563,751,761,887,1523,2251,3407,3547,5843,6007,6091,6143] [7,3,23,3,13,5,37,0,0,0,0,0,7,3,0,3,0,17,3,17,3,5,19,3,0,5,3,0,3,11,7,3,5,23,0,3,5,3,17,0,0,11,5,0,0,3,5,3,7,23,13,0,0,0,0,0,3,31,3,0,7,5,13,0,0,0,3,7,3,5,0,5,53,0,0,0,0,3,3] d0 (k0.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x0 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s0 U) : False := by
  apply replay_sound ha k0 _ 2 w0 r
  intro n hn
  simp only [k0,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl
  · exact x1 ha
  · exact x2 ha
  · exact x3 ha
  · exact x5 ha
  · exact x7 ha
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem eliminated {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[37,47,71,127,487],[1,1],17663072260653,45,488⟩ U) : False := x0 ha U r
end OMA.Min487H2P211

namespace OMA.Min487H2P22
open ElevenCensusReplay ElevenReplaySound FortySevenLeafHint
open FortySevenLeaf (Table)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s0 : Node := ⟨[37,47,71,127,487],[2],17663072260653,45,488⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k0 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d0 : Table := #[[],[⟨9033680179531751,5460,[],[3]⟩,⟨282233346122349,5956,[],[0,19,7,3]⟩,⟨36094509042980411,8790,[6007,8191],[0,0,3,3,3]⟩,⟨144346676911241383,39912,[6007,8191,9397,15583,36037,36067,37591],[0,3,7,5,3,23,0,3,7,3,0,3,3,5,3,3,5,3,3,0,3,19,3,0,0,3,0,3,7,3]⟩,⟨564025012516807,7347,[5107,6007],[0,0]⟩,⟨2257019221392839,6055,[6007],[3,0]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w0 : replay k0 2 s0 (.wnd 5106 [751,1151,1277,2663,4603] [7,3,23,3,0,0,0,5,0,7,17,3,3,0,19,3,0,7,3,5,0,3,5,3,17,0,0,0,5,7,3,5,3,7,0,0,0,0,5,0,3,31,0,0,0,0,5,19,17,3,7,3,5,0,0,0,5,11,0,3] d0 (k0.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x0 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s0 U) : False := by
  apply replay_sound ha k0 _ 2 w0 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem eliminated {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[37,47,71,127,487],[2],17663072260653,45,488⟩ U) : False := x0 ha U r
end OMA.Min487H2P22

namespace OMA.Min487H3P1111
open ElevenCensusReplay ElevenReplaySound FortySevenLeafHint
open FortySevenLeaf (Table)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s0 : Node := ⟨[47,73,127,487],[1,1,1,1],4417448981823,43,488⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k0 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d0 : Table := #[[],[],[⟨75626396186121982651859,17658,[],[]⟩],[⟨4724841854584305005973,34359,[24571,27011,28031],[7,5,181,0,0,3,7,3,5,3,0]⟩,⟨36932962487118012039,14971,[],[]⟩,⟨605075884871644115521437,17770,[],[]⟩,⟨9233008918351657239,15331,[],[]⟩,⟨2363079641512220744703,19939,[18013],[5,0,7]⟩,⟨38714535981479815337479749,24106,[18013],[5,0,7]⟩],[],[],[⟨295430135316255028629,18843,[18013],[0,0,7,3]⟩,⟨2363716831122030312693,16795,[],[]⟩,⟨1181797399076848166061,17644,[],[]⟩],[],[⟨1210166132170653404757347,15613,[],[]⟩,⟨19357103787361013006646479,21674,[],[5]⟩,⟨288558903082219391,10542,[],[]⟩,⟨4727485201896931501253,12931,[],[]⟩],[⟨18905664408814231536561,21010,[18013],[0,7,3]⟩,⟨9228129630639536679,31036,[23371,27011,28031],[5,0,0,3,7,3,0]⟩,⟨151185237412704773938557,39152,[24571,27011,28031,36527,36857],[7,5,181,5,0,0,3,0,3,7,0,3,5,0]⟩,⟨75627576050218424444649,19529,[],[5,7,3]⟩,⟨18033069846926397,13523,[],[]⟩,⟨295437326436702001551,16334,[],[]⟩],[],[⟨9455434833400160392517,14138,[],[]⟩,⟨151243559507369576098169,18932,[],[3]⟩,⟨36937431203946912083,11770,[],[]⟩],[⟨1181735212852493877549,18602,[],[7,3]⟩,⟨147668553433611137133,28099,[27011],[5,0,5,0,3,7,0,5]⟩,⟨2420740633985209908628923,15084,[],[]⟩,⟨72136615513442391,14607,[],[]⟩,⟨590997622743278563287,13475,[],[]⟩,⟨576863690517228267,22908,[],[0,5,7]⟩,⟨18911625579729851295861,15363,[],[]⟩,⟨9453249448491460039059,17761,[],[]⟩,⟨154873394652633920425760097,21300,[],[5]⟩],[⟨147637276675443810889,32642,[23371,24571],[5,0,0,3]⟩,⟨4840070442973374291433687,17734,[],[]⟩],[⟨288513033254337527,14292,[],[]⟩,⟨591008218623911230529,11616,[],[]⟩,⟨9679142733793666902963269,20020,[],[5]⟩],[⟨4616673904522560591,16662,[],[]⟩,⟨36918720507218561667,26338,[],[5,0,3,7,3,0]⟩,⟨18034926763705209,14058,[],[]⟩,⟨151245919091518497232059,20912,[],[5,7,3]⟩],[⟨1209296933248560254991799,208552,[23371,24571,72031,93487,131071],[7,3,0,5,3,41,3,3,7,3,0,3,7,3,0,3,0,3,3,0,3,3,113,3,5]⟩,⟨590745868954119237973,18378,[18013],[0]⟩],[⟨4726883391389835843971,14652,[],[]⟩,⟨77440935092273634922025393,17783,[],[]⟩],[⟨577113078065681529,15926,[],[]⟩,⟨36915636012805649103,26670,[24571],[5,5,0,3,7,5]⟩,⟨1210224699158668464792849,16773,[],[]⟩,⟨75634084967914986371037,17863,[],[]⟩],[⟨2418446229220445066172709,260320,[23371,24571,72031,93487,131071],[7,3,0,181,3,7,5,3,41,3,0,3,7,3,0,3,0,3,3,0,3,3,113,3,5]⟩],[⟨1181680226320799280059,15198,[],[]⟩],[⟨590903676727597665039,17499,[],[]⟩,⟨140898437207067,12257,[],[]⟩,⟨2308351153792063161,14727,[],[]⟩,⟨604715033525769337956243,43174,[24571,27011,36527,36857],[7,5,181,5,3,0,0,3,0,3,7,0,3,5]⟩,⟨4726913267358131321649,16635,[],[]⟩,⟨77441424552818780428997067,19866,[],[5]⟩],[⟨9448643490008016548689,38661,[23371,24571],[7,3,0,0,3,3,3,5]⟩,⟨4615696075527208003,16116,[],[]⟩],[],[⟨18909834815663908378293,16712,[],[]⟩,⟨4508968683569529,11759,[],[]⟩,⟨73870819786551595107,14098,[],[]⟩,⟨1209906887183512165138461,22200,[18013],[5,0,7]⟩,⟨590573140118131330779,34073,[23371,27011],[7,5,5,3,0,0,3,7]⟩,⟨9675410291363502201028857,43500,[24571,27011,36527,36857],[7,5,5,5,3,3,0,0,3,0,3,7,0]⟩,⟨9455414392514096081919,15935,[],[]⟩,⟨288497087231378433,15145,[],[]⟩,⟨154908863115816395556945477,18625,[],[0,7]⟩,⟨4726472467522868433339,18419,[18013],[0,7]⟩],[⟨4838799412603190678236843,25007,[18013,23371,24571],[5,0,0,0,3]⟩],[⟨18909715298001224196047,14943,[],[]⟩],[⟨75643715830046408806719,15861,[],[]⟩,⟨36924817229307111003,18859,[18013],[0,7,3]⟩,⟨604942440415918213622649,22709,[18013],[0,7,3]⟩,⟨18028147165622163,20982,[],[0,5,7]⟩,⟨4840104164527544070291033,19798,[],[5]⟩,⟨147708875116174117827,17518,[],[]⟩,⟨2419927140843026094704241,20989,[],[5,7,3]⟩],[],[⟨37823956680791753496329,13443,[],[]⟩,⟨36925716023222952257,16042,[],[]⟩],[⟨72140602701452529,13907,[],[]⟩,⟨18463535677019385033,17595,[],[]⟩,⟨302489684967144013661139,21087,[18013],[0,7,3]⟩,⟨2420199817571888986005363,18554,[],[]⟩,⟨577086224802604239,12918,[],[]⟩,⟨9454453003640432234037,15564,[],[]⟩],[],[⟨36932729056133791781,13178,[],[]⟩,⟨605072060551854366831623,15894,[],[]⟩],[⟨9453409265160696570171,19614,[18013],[0,7,3]⟩,⟨4614346487062355469,27752,[23371,27011],[5,0,0,3,7,3]⟩,⟨75597233358614541440127,34565,[24571,27011,28031],[7,5,5,3,0,0,3,7,3,0]⟩,⟨2254124731659063,13575,[],[]⟩,⟨1210355025950401035604947,16939,[],[]⟩,⟨36929518369813699629,16401,[],[]⟩,⟨295470616233901719693,14651,[],[]⟩,⟨2363450518163575852551,18765,[],[0,5,7,3]⟩],[⟨9677008079337427237235713,27643,[18013,23371,24571],[5,0,0,0,3]⟩],[],[⟨2308057299888964527,16679,[],[]⟩,⟨37813100250267786640341,19922,[],[7,3,3]⟩,⟨590871017670606624681,18492,[18013],[0,0,7]⟩,⟨1210371386321193360504897,15073,[],[]⟩,⟨4725090489026616734997,31224,[27011],[5,0,5,5,0,3,7,0]⟩,⟨4727969540588453459529,13503,[],[]⟩,⟨77458729567539067774465107,15940,[],[]⟩,⟨2308223571962983119,15515,[],[]⟩,⟨18910710380304948360783,14244,[],[]⟩,⟨619699984734017646057228429,15283,[],[]⟩],[],[],[⟨2307427244628506433,26218,[],[5,0,3,7,5,3,0]⟩,⟨295495304348841339177,15312,[],[]⟩,⟨4509039028985019,13265,[],[]⟩,⟨19361536871071364077076139,18615,[],[7]⟩,⟨18906659277948794727729,19795,[18013],[0,5,0,7]⟩],[⟨2420182955765515464326557,16611,[],[]⟩],[⟨147743393013142889117,12209,[],[]⟩,⟨302458539946219201937087,21312,[],[5,3]⟩],[⟨288434274744173433,22635,[],[7,3]⟩,⟨9455892436967012515239,15254,[],[]⟩,⟨590954533089777802107,16150,[],[]⟩,⟨4727995805450397473109,15119,[],[]⟩,⟨77459159867019845919476247,17624,[],[]⟩,⟨37811010332325626472339,21218,[18013],[0,5,0,7]⟩],[⟨37807166554643360752573,21426,[18013],[0,3]⟩],[⟨2420184520948293666625577,16600,[],[]⟩],[⟨151278196680745967850429,16762,[],[]⟩,⟨147724085121509366919,17713,[],[]⟩,⟨1181930563684790323623,15891,[],[]⟩,⟨295399717162501309257,18771,[],[5,7,3]⟩,⟨4839558844359615487406931,22595,[],[5,7,3]⟩,⟨4617183625414503777,13439,[],[]⟩],[],[⟨4726131997739303029787,20083,[],[3,3]⟩,⟨9681305629278289867295549,15650,[],[]⟩,⟨2363585975146459031681,13773,[],[]⟩,⟨38722831288737765926763323,16654,[],[]⟩,⟨77454213155380117348229603,14940,[],[]⟩],[⟨9232784181416684781,17658,[],[]⟩,⟨73832933784488738697,28919,[27011,28031],[5,0,0,3,7,0,3,0,0]⟩,⟨151293806051471677547061,15294,[],[]⟩,⟨295493436701214895083,13684,[],[]⟩,⟨36933538686416290629,16601,[],[]⟩,⟨144279990120479571,14009,[],[]⟩],[⟨2308595173812963397,11745,[],[]⟩],[],[⟨1153784052301574763,24079,[],[0,7,5,3,0]⟩,⟨563627628436401,13309,[],[]⟩,⟨4507229948384637,19866,[],[0,7,3]⟩,⟨73861416005552454549,15877,[],[]⟩,⟨1210077898923501679447767,18908,[],[3]⟩,⟨9681359410960597225769529,17510,[],[]⟩,⟨4725870785937210110973,21579,[18013],[5,0,7]⟩,⟨77424345490492107806526159,26250,[18013,24571],[5,5,0,0,3,7]⟩],[⟨18896133440339557939699,181384,[23371,24571,72031,93487,131071,149503],[7,3,0,181,3,7,0,3,7,0,3,0,3,0,3,3,113,3,3,5,3,0,3]⟩],[⟨604880154176415180921917,23197,[],[5,3]⟩],[⟨2308611258169198923,13345,[],[]⟩,⟨18466433460980524161,16883,[],[]⟩,⟨302375974580891071802673,37663,[24571,27011,36527,36857],[7,5,5,3,3,0,0,3,0,3,7,0,3,5]⟩,⟨4841212625130115166285853,17576,[],[]⟩,⟨147711743033025535971,17154,[],[]⟩,⟨72100249068261669,23666,[23371],[5,0,7]⟩,⟨1181224550282444414727,29862,[24571,27011],[5,5,0,0,3,7]⟩,⟨2363700362839023746427,15026,[],[]⟩,⟨38724705312093492170158041,17838,[],[]⟩],[⟨18909703068701983184827,14952,[],[]⟩,⟨4841425780668258695131927,13538,[],[]⟩],[⟨75643295615681811014939,14168,[],[]⟩,⟨18467491831926737591,12463,[],[]⟩,⟨302554498991529156871853,14987,[],[]⟩,⟨605175806522824421108933,13584,[],[]⟩],[⟨2362565144429524589703,30775,[24571,27011,28031],[5,0,0,3,7,5,3,0]⟩,⟨1154121507161603781,15390,[],[]⟩,⟨563343485174259,20043,[],[7,3]⟩,⟨9229304524308941697,24893,[24571],[5,0,3,7,3]⟩,⟨18468385581424460397,13656,[],[]⟩,⟨302569141366030710523551,16130,[],[]⟩,⟨73862568333803596239,17590,[],[]⟩],[],[],[⟨18468514253656021923,15272,[],[]⟩,⟨9233780384524233771,15970,[],[]⟩,⟨2420754081706902712108383,16682,[],[]⟩,⟨1181669898725699806971,19727,[18013],[0,5,0,7]⟩,⟨2420595004190876381202627,15884,[],[]⟩,⟨9449604114362716241727,34920,[27011],[7,5,0,181,5,5,0,3,7,0]⟩,⟨1181922329040622886697,14213,[],[]⟩,⟨19363534656697258675646451,16822,[],[]⟩,⟨37819112042458229654253,15061,[],[]⟩],[⟨1153539676475157679,26126,[23371,24571],[0,0,3,3]⟩,⟨37817097542230153406257,15855,[],[]⟩],[⟨9232864874389205549,13618,[],[]⟩],[⟨140859974643093,18402,[],[7]⟩,⟨37817361020069647557663,17715,[],[]⟩,⟨1154099099163085797,15682,[],[]⟩,⟨18907704300710789351751,18662,[],[7,3]⟩,⟨2419666062623991304740951,24006,[18013],[5,0,7,5]⟩,⟨1181074179987194399889,39162,[23371,27011,36527],[7,5,181,5,3,0,11,3,0,3,7,0]⟩,⟨19349639358176721957642987,204096,[24571,27011,36527,36857,72031,93497,131071],[7,3,0,5,23,197,421,181,3,7,5,17,5,3,7,0,5,5,3,41,3,29,5,0,3,7,3,0,5,379,3,0,3,0,89,103,3,113,3,5,7,0,5,7]⟩,⟨1181950849830374462919,13915,[],[]⟩,⟨38731729069514224048632177,15124,[],[]⟩],[⟨75609717413211194297143,23332,[18013],[0,3]⟩],[⟨2363210255386278683657,18655,[],[3]⟩,⟨4840948318748456889263039,14769,[],[]⟩,⟨38729470725579545888489633,14135,[],[]⟩],[⟨288574154351748819,15111,[],[]⟩,⟨295319078720056652103,31056,[27011],[5,0,5,0,3,7,0,5]⟩,⟨605149289470035614133339,15871,[],[]⟩,⟨1181923093414436106117,14204,[],[]⟩,⟨2364001301025181134861,13424,[],[]⟩,⟨37819351075770200437407,16844,[],[]⟩],[⟨295468557656637219427,12902,[],[]⟩],[]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w0 : replay k0 2 s0 (.wnd 18012 [563,751,761,1523,2251,5843,6007,6091,6143,8191,9007,9011,9137,9343,13723,15583,16381] [7,3,23,3,0,3,13,5,37,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,13,41,3,7,3,11,5,3,0,3,0,3,17,3,5,5,23,0,19,3,0,3,5,0,0,3,0,3,0,11,5,59,0,7,3,5,3,0,23,0,13,0,0,3,5,3,17,3,5,0,0,11,5,73,0,0,0,0,0,11,3,5,3,0,5,17,31,7,5,0,0,0,0,0,0,0,0,0,3,31,3,53,0,7,5,13,7,0,0,0,0,0,0,0,0,0,0,3,3,0] d0 (k0.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x0 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s0 U) : False := by
  apply replay_sound ha k0 _ 2 w0 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem eliminated {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[47,73,127,487],[1,1,1,1],4417448981823,43,488⟩ U) : False := x0 ha U r
end OMA.Min487H3P1111

namespace OMA.Min487H3P211
open ElevenCensusReplay ElevenReplaySound FortySevenLeafHint
open FortySevenLeaf (Table)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s12 : Node := ⟨[73,487,751,1151,1523],[1],36084555787022583,56,2251⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k12 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d12 : Table := #[[],[⟨144313524615724129,10188,[8191,9343],[0,3,0]⟩,⟨577159342373194793,11568,[8191,9343],[0,3,0]⟩,⟨1154316035108728153,11590,[8191,9343],[0,3,0]⟩,⟨4616506217890520801,53640,[8191,9343,23371],[0,3,7,13,3,7,41,3,5,3,0,3,3,5,3,0,3,5]⟩],[],[⟨73889142066559909123,11573,[8191,9343],[0,3,0]⟩,⟨295508052742886675291,52520,[8191,9343,15583,24571],[0,3,7,3,0,3,13,3,7,3,5,3,3,7,3,0,3,0,3,5]⟩,⟨144306872534895699,48188,[8191,9011,9137,9343,15583,27617,28031,36551,46751],[0,3,7,11,5,5,3,23,0,3,7,0,5,0,3,7,3,0,67,11,0,3,13,5,0,0,3,5,5,0]⟩,⟨577132738417629483,54972,[8191,9011,9343,15583,27617,28031,46751],[0,3,7,11,5,23,13,3,7,5,5,3,23,0,3,7,3,0,67,11,0,3,13,5,0,0,3,5,5,0]⟩,⟨591014748859953893611,52620,[8191,9343,15583,24571],[0,3,7,3,0,3,41,3,5,3,7,3,3,5,3,0,3,0,3,5]⟩,⟨2363670935854221382787,60816,[8191,9343,15583,24571],[0,3,7,3,0,3,13,3,7,41,3,5,3,5,3,0,3,0,3,5]⟩,⟨1154262827319731643,55080,[8191,9137,9343,15583,27617,28031,36551,46751],[0,3,7,11,5,23,41,3,5,23,5,3,23,0,3,7,3,0,5,0,0,3,13,5,0,0,3,5,5,0]⟩,⟨4616293421670706131,64128,[8191,9343,15583,27617,28031,46751],[0,3,7,11,5,23,13,3,7,5,41,3,5,23,5,3,23,0,5,0,3,5,13,5,0,0,3,5,5,0,7]⟩],[],[⟨577128717468443237,12098,[8191,9343],[0,3,5,3,0]⟩,⟨2308135927839978829,56376,[8191,9343,23371],[0,3,7,13,3,7,3,0,3,5,3,23,3,7,3,0,3,5]⟩,⟨4616261259431342909,56508,[8191,9343,23371],[0,3,7,41,3,5,3,0,3,5,3,23,3,7,3,0,3,5]⟩,⟨18462014006038286053,67712,[8191,9343,23371],[0,3,7,3,13,3,7,41,3,5,3,0,3,5,3,23,0,3,5]⟩],[],[⟨36084555787022583,10356,[8191,9011,9137,9343],[0,0,3,0,0]⟩,⟨144314530071408111,11585,[8191,9011,9343],[0,3,0,0]⟩,⟨295492372660621426319,54908,[8191,9343,15583,24571],[0,3,7,3,0,3,5,3,23,3,7,3,3,7,3,0,3,0,3,5]⟩,⟨1181775470699832638023,63892,[8191,9343,15583,24571],[0,3,7,3,0,3,13,3,7,5,3,23,3,7,3,0,3,5,0,3,5]⟩,⟨288628397620032831,11604,[8191,9137,9343],[0,0,3,0]⟩,⟨1154324077415377527,52680,[8191,9343,15583,28031,46751],[0,3,7,11,5,23,13,3,7,5,41,3,5,23,3,5,3,7,23,0,3,13,5,0,0,3,5,5,0]⟩,⟨2363545516075037160983,64040,[8191,9343,15583,24571],[0,3,7,3,0,3,41,3,5,5,3,23,3,7,3,0,3,5,0,3,5]⟩,⟨9452630163107715920911,76612,[8191,9343,15583,24571],[0,3,7,3,3,0,3,13,3,7,41,3,5,5,3,23,3,0,3,5,0,3,5,3,97]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w12 : replay k12 2 s12 (.wnd 8190 [4603,5843,6007,6091,6143] [3,37,0,3,0,3,0,5,3,0,5,5,3,23,0,5,3,31,7] d12 (k12.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x12 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s12 U) : False := by
  apply replay_sound ha k12 _ 2 w12 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s11 : Node := ⟨[487,761,4603,6007,9343,16381,24571],[],9903642143754728797601190547,94,93497⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k11 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d11 : Table := #[[],[⟨11417984012092143036393668921856634592272895507,92436680,[86011657],[3,3,3,5,3,0,3,7]⟩,⟨44601500151401759610654410207179421581042727,82304592,[72800653],[3,0,3,3,3]⟩],[⟨11150375621666693068026832835198881215936877,81163366,[73141231],[3,3,5,3,0,3,7]⟩,⟨23384032060412436787051520964898615755855867837823,87743197,[86011657],[3,3,5,3,0,3,7]⟩,⟨22835968645697963902713625987334354643441830569,82108293,[72800653,73141231],[3,0,3,3,0]⟩,⟨91343875449319747922608361311662453343151682403,79030395,[72800653],[3,0,3,3]⟩,⟨182687746482214150013868160266097626535695276167,87377272,[86011657],[3,3,5,3,0]⟩,⟨730750992861079636727040601942239389211663181229,83900040,[],[3,3,5,3]⟩,⟨730750934920254824676880996161313681657623058133,113143858,[72800653],[3,0,3,3,23,3]⟩],[⟨22835968592483831108422850354451850870591497679,91191528,[73141231,86011657],[3,3,5,3,0,0,3,7]⟩,⟨91343875236463214726195230596131882632144971973,87741369,[86011657],[3,3,5,3,0,3,7]⟩,⟨89203002522723622201384550155828570840188019,82106532,[72800653,73141231],[3,0,3,3,0]⟩,⟨187072251343998098899659306140244700072044571502881,89581887,[72800653],[3,0,3,3]⟩,⟨713624009699876629088195959365739120232431517,87375278,[86011657],[3,3,5,3,0]⟩,⟨1496577988769821792489744141054331509186104642647183,95890545,[86011657],[3,3,3,5,3,0]⟩],[⟨1496577966150133517400684076287368195112403462640137,103382218,[72800653],[3,5,0,3,23,3,3]⟩,⟨11972623553343769390542533063840795106609131660509991,111876479,[86011657],[3,5,3,3,23,5,3,0]⟩],[⟨2854496159131763002400143534453324947773153527,81164930,[73141231],[3,3,5,3,0,3,7]⟩,⟨11417984744843041524256990078986871213325287549,78420340,[],[3,3,5,3,3,7]⟩,⟨91343869374456201526091243209293693032019544139,107203096,[86011657],[3,3,3,23,5,3,0,3,7]⟩,⟨11150375647650157120998514985236774188029947,73155959,[72800653,73141231],[3,0,3,0]⟩,⟨89203003870962174354153293529381849519804821,77309551,[],[3,3,5,3]⟩,⟨356811990577304119373725030971580737318526079,95289887,[72800653],[3,0,3,3,3]⟩],[],[⟨1393796994247050817894718476620875336182501,73123518,[],[3,3,3,7]⟩,⟨44601500047467909082776734770733301093957857,92434448,[86011657],[3,3,3,5,3,0,3,7]⟩,⟨91343869587312721062404151849471014937721455629,95292522,[72800653],[3,0,3,3,3]⟩],[⟨5575187672088336286116924259320111672349241,81243975,[],[3,3,3,5,3,3,7]⟩],[],[⟨187072250908067931907516269706990628679171903141271,99579439,[86011657],[3,5,3,5,3,0,3,7,13]⟩,⟨182687743721021677510018966240988438883246370513,93554906,[72800653,73141231],[3,0,3,3,0]⟩,⟨730750981816309641936132412771578423784686267931,89579792,[72800653],[3,0,3,3]⟩,⟨1461501928301217570187616528724873571374465492959,100457117,[86011657],[3,3,3,5,3,3,0]⟩,⟨5846007768662652921339239589752408659236884009333,95888144,[86011657],[3,3,3,5,3,0]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w11 : replay k11 2 s11 (.wnd 67108350 [131071,524287,786271,1048573,4194271,16777183,18285307,23718847,33548287,33554167,36400327,49209343] [0,3,0,3,7,3,47,3,31,17,397,2239,229,5,7,3,0,3,5,3,7,3,5,89,3,13,3,2531,3,0,3,5,3,0,3,11,3,13,3,0,3,71,3,3,7,3,0,3,11,3,7,3,2213,7,3,19,3,233,3,7,3,0,3,3,5,3,331,3,5,3,19,3,3,19,3,5,3,7,3,5,3,0,5,3,7,3,5,3,29,3,5,7,3,5,3,17,3,5,3,37,3,5,3,3,89,3,61,3,3,0,3,3,19,3,17,3,23,3,5,3,7,3,5,3,47,7,3,7,3,5,31,3,0,7,3,17,3,23,3,67,3,3,47,3,31,3,0,3] d11 (k11.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x11 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s11 U) : False := by
  apply replay_sound ha k11 _ 2 w11 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s10 : Node := ⟨[9343,15583,786271,221201767,1073733343,2147483647,6382951423],[],95780971308440822617859107370280510081095107023106823,177,34359214081⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k10 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d10 : Table := #[[]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w10 : replay k10 2 s10 (.wnd 19083030560766 [98019687943,103058112511,113255304703,784157503543,824464900087] [31,3,223,3,7,3,13367,3,431,3,131,3,5,3,5,3,7,3,5,3,4273,3,5,3,29,7,3,0,3,83,3,7,5,3,0,3,5,3,47,13171,3,5,3,577,3,5,3,7,3,17,3,5,3,7,3,5,3,17,5,3,7,3,5,3,17,3,5,3,3,0,3,5,3,13,3,5,3,3,0,3,11,3,137,3,89,3,3,11,3,5,3,7,3,5,3,67,3,3,0,3,5,3,13,3,5,3,3,41,3,5,3,983,3,5,3,4177,3,7,7,3,5,3,11,3,5,3,167,3,43,3,11,3,17,3,1091,3] d10 (k10.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x10 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s10 U) : False := by
  apply replay_sound ha k10 _ 2 w10 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s9 : Node := ⟨[761,4603,6007,8191,9343,15583,24571],[],158457778965705915508248527353,98,93497⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k9 : List Node := [s10]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d9 : Table := #[[],[⟨43556142994952125595873856287972859792433,26967890502,[],[]⟩,⟨93536104808053293265029237053249839184073681843151,99108444915,[98019687943],[31,3,3,17,5,3,3,3,3,3,0,3,41,7,3,43,11,13,5,5,3,17,7,3,11,3,3,3]⟩,⟨766247770784238374510993547489377579883954752406850777,39261877576,[37271544061],[31,0,3,3]⟩],[⟨803469022628902989156485866691331188865145952346650638211141,32176867882,[],[]⟩,⟨6427752180367772507327376085937800092225368462550483576891089,38584129766,[],[31,3,5]⟩,⟨1569275434905894889800529956371147696779147645294465750319,26667578523,[],[]⟩,⟨748288838750219895986386582142474424200726217465311,30836247820,[],[]⟩,⟨11150372600581724167101729652704168154733177,135524350123,[98019687943,103058112511,113255304703],[31,3,0,3,5,3,3,0,3,0,3,11,3,0,11,13,3,5,3]⟩,⟨23384026204321434801744986737012815695031893538521,53243923769,[37271544061],[31,0,3,5,3,13]⟩,⟨5708990773433606810960313869357031849723421991,30625669667,[],[]⟩],[],[⟨11972621414788367799228489905746258646462897831512849,486030305704,[37271544061,103058112511,113255304703,206091064351],[31,3,223,3,0,3,0,3,3,17,3,5,5,3,7,3,3,0,3,5,3,0,3,11,11,3,23,13,3,0,3,17,3,5,3,3,7,3,5,3,3,311,3,5]⟩,⟨5575186303054706241136042469591973869155567,26067114441,[],[]⟩],[⟨3291009116359976269727918387783291610940949903989024979623178003,42153999936,[],[31,3,5,7,37,11,3]⟩,⟨803469022674668951638938415263373805486271985005890714879213,29475701227,[],[]⟩,⟨182687704731064275471291702608860970954093385479,50823910173,[],[31,5,3,3,3,5]⟩,⟨713623846658682869115038052119173716509096321,37349925301,[],[31,3]⟩,⟨3213876088984518263143620074543980233735623043347664692350751,495992226196,[37271544061,113255304703],[31,3,223,3,0,3,0,3,3,5,3,19,3,17,3,5,223,3,5,3,3,0,3,5,3,5,3,79,11,3,23]⟩,⟨1496577677540991427695663414075804710300372798763233,26194088092,[],[]⟩,⟨44601490419843379891338985069477695576182009,31323837311,[],[]⟩,⟨784637717160132994043838248975734031487170409903584900321,53016532457,[37271544061],[31,0,0,3,223,3]⟩],[],[⟨5986310709573089170314446777172721277519675831337223,39053329335,[],[31,3,3,3]⟩,⟨89202980798266112606932495406905245902428561,1550000857772,[113255304703,817117528063],[31,3,223,3,7,3,223,3,5,3,13,5,3,7,3,5,3,3,0,3,5,3,3,11,3,5,3,3,41,3,5,3,983,3,43,3,11,3,17,11,3,23,3,7,5,3,0,3,5,5,3,11,3,5,3,17,3,5,3,0,3,13,3,11,3,2683,3,31,3,0,3,7,3,3,5,3,3,311,3,5,3,3,17,3,3,383,3,7]⟩],[⟨25108406946538872073817749119941724797258526000840992693249,100591576309,[],[31,3,3,3,17,223,3,3,5,3,3,41,3,43,11,5,5,3]⟩,⟨11692013106416391758357240296108166265006499488767,27088643822,[],[]⟩,⟨1569275434816508244327306972931079254514499042657484616183,29125437726,[],[]⟩,⟨6129982165642475330229997863719271575614239075921223679,50639621561,[],[31,3,3,3,3]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w9 : replay k9 2 s9 (.wnd 34359214080 [131071,262111,524221,524287,786271,1048447,1048573,1994623,2096893,4194271,16777183,18285307,33554167,49209343,67108351,73141231,86011657,221201767,255311743,306151423,344046631,536866807,585129823,612228103,1073733343,1595929627,1610283007,1820165887,2147205121,2147477503,2147483647,2752373047,3191472667,3191865343,4084987903,4681038847,4723135903,6298784017,6382945333,6382951423,8588877823,9362077183,9446259793,12597568033,12767360923,18635772031,19306344487,32679903103] [0,3,0,3,7,3,47,3,31,3,7,3,233,3,0,3,7,3,5,5,5,5,5,3,5,3,5,3,0,3,5,3,941,3,5,3,11,5,3,11,0,3,5,7,3,5,9241,3,5,5,3,29,11,3,67,3,13,3,5,3,7,3,5,3,11,3,5,3,5,3,17,3,5,3,67559,3,5,5,3,13,3,5,29,3,5,3,59,2477,3,0,3,37,3,5,3,41,3,5,3,5,3,7,3,5,3,0,11,3,5,3,5641,3,5,7,3,5,3,337,3,5,3,13,3,2113,3,7,3,67,3,31,3,0,3,7,3,761,3,5,3,7,3,5,3,607,3,5,17,3,5,3,0,3,5,3,17,229,3,5,3,0,3,5,3,0,3,5,3,19,3,5,3,17,3,5,3,7,3,0,3,229,3,7,3,31,3,43,3,5,3,7,3,5,3,13,3,5,3,21407,3,5,3,5,3,7,3,5,3,0,3,5,3,0,3,5,3,5,3,7,3,5,3,13,3,5,3,0,3,5,3,0,3,5,3,29,3,5,3,7,3,5,3,0,3,5,89,3,13,3,2531,3,23,3,11,3,0,3,19,3,13,0,3,5,3,0,3,5,3,7,3,5,3,59,3,5,17,3,41,3,1447,3,29,3,17,3,43,3,37,3,73,3,0,3,13,3,137,3,761,3,41,3,5197,3,71,3,13,3,131,11,3,13,3,0,3,71,3,0,3,11,3,8941,3,13,3,61,7,3,0,3,11,3,7,3,2213,3,47,3,7,3,11,3,8039,3,569,23,5003,3,29,3,13,7,3,5,3,0,3,5,3,139,3,5,3,7,3,5,3,89,3,5,173,11,5,17,3,5,3,5,3,1031,5,3,113,3,5,3,7,3,5,3,3,5,3,331,3,5,3,19,3,5,3,0,3,5,3,1129,3,5,5399,17,5,3,1511,3,5,3,5,3,7,5,3,7,3,5,3,29,3,5,3,2131,11,3,31,3,17,3,0,3,0,3,0,3,7,3,1531,3,11,3,7,3,19,3,33601,3,7,3,5,5,5,3,11,3,37273,3,1447,3,5,151,3,61,199,3,13,3,0,3,13,3,53,53,3,7,3,257,3,29,5,3,7,3,5,3,419,3,5,3,0,3,5,3,97,3,19,3,5,3,7,3,5,3,0,3,5,3,53,3,5,3,7,3,181,13,23,3,821,3,0,3,0,3,7,31,3,5,23,3,5,3,11,3,5,3,8377,593,3,5,3,0,3,5,15053,3,7,3,83,3,31,3,17,3,5519,3,53,3,257,3,17,23,3,5,3,4603,3,5,3,7,5,3,7,3,5,3,29,3,5,3,5477,3,5,3,7,3,5,3,7,7,7,3,7,3,5,3,13,7,3,0,5,3,17,5,3,13,3,5,3,13,3,5,5,3,11,3,5,3,7,3,7,3,263,3,569,3,7,3,0,3,0,3,4663,3,103,3,101,5,3,401,3,5,3,7,3,5,7,3,0,3,17789,3,7,3,29,3,5,3,17,3,5,3,37,3,5,3,17,3,5,3,0,3,5,3,3,3,3,0,3,3,11,3,31,3,13,3,17,3,23,3,17,3,3,0,3,701,3,3,4801,3,5,3,3,0,3,173,3,37,3,15439,3,5,3,19,3,23,3,5,3,7,3,3,17,3,5,3,7,3,5,3,59,3,5,3,11,3,5,3,53,3,11,3,73,3,31,3,547,3,1637,3,3,61,3,7,3,1699,3,0,3,7,3,44621,3,11,3,5,3,313,3,5,3,0,3,5,3,0,3,0,3,149,3,23,3,0,3,919,3,19,3,17,3,1787,3,937,3,13829,3,17,3] d9 (k9.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x9 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s9 U) : False := by
  apply replay_sound ha k9 _ 2 w9 r
  intro n hn
  simp only [k9,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl
  · exact x10 ha
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s8 : Node := ⟨[761,4603,6007,9343,16381,23371],[],19342849000695195821382181,85,93497⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k8 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d8 : Table := #[[]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w8 : replay k8 2 s8 (.wnd 86011656 [747871,18285307,33548287,49209343,73141231] [3,7,3,47,3,31,3,397,229,3,13,3,19,3,1231,3,0,3,37,3,29,3,193,3,233,3,7,3,0,3,3,331,3,5,3,19,3,5,5,3,7,3,5,3,0,7,3,5,3,29,3,5,3,7,17,3,5,3,37,3,5,3,11,3,89,3,61,3,3,0,3,0,3,19,3,17] d8 (k8.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x8 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s8 U) : False := by
  apply replay_sound ha k8 _ 2 w8 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s7 : Node := ⟨[73,487,751,761,1151],[1],18030431355170181,55,2251⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k7 : List Node := [s8,s9,s11]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d7 : Table := #[[],[⟨77380485550047650885677717,150855,[131071,149503],[0,3,7,3,5,3,3,0,3,3]⟩,⟨75570704066279052882001,94168,[],[]⟩,⟨2476016645434070931727958653,1305396,[131071,149503,524287,786271],[0,3,0,3,3,7,3,0,7,3,19,3,7,3,5,3,3,19,3,5,5,3,7,3,3,5,3,17,0,3,5,3,19,23,3,11,3,83]⟩,⟨4952123362401256552173332017,981692,[131071,262111,524287,786271],[0,3,0,3,7,3,0,3,5,3,3,0,3,3,19,3,5,5,3,7,3,5,3,17,3,23,3,3]⟩,⟨19810519727525410778540809729,102496,[],[3,3,97]⟩,⟨2418258631516912279317133,95070,[],[]⟩,⟨77373878932351708174813057,1885396,[131071,524287],[0,3,0,3,181,3,5,3,7,3,19,3,3,5,3,331,3,19,3,5,3,5,3,7,3,3,5,3,17,3]⟩,⟨1180810023850509481801,75693,[],[]⟩,⟨309542353475807269339489501,86370,[],[]⟩],[],[⟨38691491503722549717761139,118742,[93497],[197,5,0,5,3,61,3]⟩],[],[⟨19345908702695971649127761,112493,[],[7,3,3,3]⟩,⟨619029353827743996321063449,751176,[131071,149503,524287],[0,3,0,7,3,19,7,3,5,7,3,11,3,19,3,5,3,7,3,5,3,0,3,5,23,3,11,3]⟩,⟨1238081226455208131537209661,157845,[131071],[0,3,3,7,3,5,3,3]⟩,⟨4835919160971376029452573,1433652,[131071,373951,524287],[0,3,0,3,7,3,19,3,3,5,3,331,3,19,3,5,3,0,3,5,3,7,3,3,5,3,17]⟩,⟨39616056985321372307483240549,1443704,[131071,262111,524287,1048447],[0,3,0,3,7,3,5,3,3,5,3,331,3,0,3,0,7,3,11,3,3,19,3,5,5,3,7,3,3,5,3,17]⟩,⟨38692452439949483328054977,90693,[],[]⟩],[],[⟨38692604672513296404650887,99804,[],[3,3,3]⟩,⟨1238083898586806361136909183,154913,[131071,149503],[0,3,7,3,3,5,3,0,3]⟩,⟨151132182066868168143091,146958,[131071],[0,7,3,3,3]⟩,⟨604548128230940243686327,113507,[],[3,3,3]⟩,⟨1238161353414316851506324971,100704,[],[3,3,97]⟩,⟨19346457568507867211064799,84937,[],[]⟩,⟨39618620883481107796761934339,157093,[131071],[0,3,7,7,3,5,3,97]⟩,⟨9672014905359523165431991,1017528,[131071,262111,524287,747871],[0,3,0,11,3,0,3,5,3,3,0,3,3,19,3,5,5,3,7,3,5,3,17]⟩,⟨38689301162010429257059627,168448,[131071],[0,3,3,3,5,3]⟩,⟨19345352089574644794072583,121911,[],[3,3,3]⟩,⟨619046916406690132956925591,128807,[],[7,3]⟩],[],[],[],[⟨37784662180339339628603,105503,[],[3,3]⟩,⟨309533571650268669425909939,114734,[],[7,3,3,3]⟩,⟨2476011301497102234490420151,1358556,[131071,524287],[0,3,0,3,7,3,19,3,3,5,3,331,7,3,11,3,3,19,3,5,5,3,7,3,3,5,3,17,3,23,3,5,3]⟩,⟨2418285836963814107246123,89114,[],[]⟩,⟨9905058324334558837471350887,115925,[],[7,3,97]⟩,⟨79241264540256336537873154991,108866,[],[3,3,3]⟩,⟨2418107188054242174302303,151400,[131071],[0,3,3,3,5,3]⟩,⟨4836534853536976230922139,93059,[],[]⟩,⟨77380181103505370088739907,138666,[131071],[0,7,7,7,3,3]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w7 : replay k7 2 s7 (.wnd 93496 [4603,5843,6007,6143,8191,9011,9343,15583,16381,23371,24571,27617,28031,36527,36857,46751,93487] [3,0,3,7,3,37,0,11,5,23,3,3,3,3,157,43,3,181,3,5,3,5,3,41,29,3,7,3,5,0,3,7,5,3,0,3,0,5,41,3,5,23,11,3,0,3,0,11,5,5,3,23,3,0,5,3,0,3,5,3,19,5,7,23,101,17,3,5,3,113,5,23,7,0,5,3,0,3,7,3,5,0,67,11,5,5,3,0,3,5,23,0,13,5,0,5,3,0,3,5,3,31,7,5,0,7,97] d7 (k7.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x7 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s7 U) : False := by
  apply replay_sound ha k7 _ 2 w7 r
  intro n hn
  simp only [k7,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl
  · exact x8 ha
  · exact x9 ha
  · exact x11 ha
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s6 : Node := ⟨[73,127,487,563,1151],[1],2255763882630471,52,2251⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k6 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d6 : Table := #[[],[⟨18476961962626187961,11008,[9007,9343],[3,0,0]⟩,⟨151305765328557061159073,14333,[9007,9343],[3,5,0,0]⟩,⟨73875029090357991297,15103,[9343],[11,5,3,7,13,73,0,5]⟩,⟨604954312175101145060521,88644,[9343,15583,16381,18541,24571,72031,74167],[3,7,3,0,3,7,3,0,3,5,3,23,3,11,3,0,0,3,5,5,3,7,0,3,5,3,97,0,3,0]⟩,⟨9021511544291473,8826,[],[]⟩,⟨36070022177975321,12251,[9343],[3,3,0]⟩],[],[⟨4619052510332994451,10034,[9007,9343],[3,0,0]⟩,⟨9021095700910563,10388,[9007,9343],[5,0,0]⟩,⟨18468005685185738027,13899,[9343],[3,3,0]⟩,⟨36068359543072251,14588,[9343],[11,5,5,13,73,0,5]⟩,⟨295516603367435767979,12826,[9007,9343],[3,5,0,0]⟩,⟨1181541517193779598083,19903,[9343,16381,18541],[3,0,3,5,3,11,5,0,3,0]⟩],[],[⟨37834659112137557548141,12222,[9007,9343],[3,0,0]⟩,⟨73891794886158421533,12691,[9007,9343],[11,5,0,13,73,0]⟩,⟨151271434567356380179157,17489,[9343,15583,16381],[3,0,3,3,0,5,0]⟩,⟨295435933017304807941,18464,[9343,15583,16381],[3,11,0,5,3,11,5,0,13,5,73,0,5]⟩,⟨36078208200150869,10224,[9007,9343],[5,0,0]⟩,⟨144248750725647613,15122,[9343],[3,5,0]⟩],[],[⟨2255763882630471,9106,[9007],[0]⟩,⟨18472196963564529503,11613,[9007,9343],[5,0,0]⟩,⟨9019048845117567,12180,[9343],[3,13,0]⟩,⟨73855977557697612631,17127,[9343,15583],[3,3,5,0,5,0]⟩,⟨73895201059291455343,10926,[9007,9343],[3,0,0]⟩,⟨295449551659795854311,15673,[9343],[3,3,0]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w6 : replay k6 2 s6 (.wnd 9006 [2251,4603,5843,6143,8191] [3,0,37,0,7,3,3,0,5,0,3,11,5,5,3,23,0,17,3,11,5,5,3,31,7] d6 (k6.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x6 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s6 U) : False := by
  apply replay_sound ha k6 _ 2 w6 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s5 : Node := ⟨[73,2251,4603,6091,15583,16381],[],302240412868027469233169,79,18013⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k5 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d5 : Table := #[[],[⟨87112295110901147495093496049033064879129,189804899,[],[7,3,13,11,3,3767,5,0,7,5,23,541,3,3,5,47,3,11]⟩,⟨5708991058486715010146368509770127484861067513,396922340,[],[7,3,31,3,3,5,3,5,13,3,3767,3,5,3,0,3,7,3,5,3,23,3,3,5,3,47,3,3,11,3]⟩,⟨5846007658837679461445824978888336181827897611371,105379606,[],[3,3,3]⟩,⟨22300747630451133665159958788050575718795277,183400302,[],[7,3,13,11,3,3767,1381,5,0,5,7]⟩,⟨1461501716350511736606953106081037595834541237869,369908620,[],[7,3,31,3,3,19,3,5,13,3,3767,3,1381,3,5,3,0,3,5,3,7,3]⟩,⟨87112295388177034103407721561898132227537,165815590,[],[7,3,5,3,3,3,5,0,7]⟩,⟨1496577966169429308482337263873439244372800857281223,103375328,[],[3]⟩],[⟨2787593286267830668222008686572451332456433,367725370,[],[7,3,3,5,19,3,5,3,3,839,3,37,5,3,0,3,7,3]⟩],[⟨1361129643424580710198782423982940462309,139411736,[],[7,3,19,5,3,3]⟩,⟨95780992688827703044426810690663164159940669731585869,89578952,[],[]⟩],[⟨11150373327261643235651769582955188089306873,306330483,[],[7,3,3,5,3,5,13,3,3,11,3767,3,5,3,0,3,7,3,5,3,23,3,3,5,3,5,47,3,3,11]⟩,⟨2854495582282716555333179779177522611509693549,289986696,[],[7,3,3,3,5,13,3,3,11,3767,1381,3,5,3,0,5,7,3]⟩],[⟨5444518388490982500632942526644920382699,210312146,[153064063],[7,3,5,13,3,3767,1381,5,0,5,7,5,23,3,3,5,0,47,3,11]⟩,⟨2993156052296091823417875391680757713103584650836229,85635895,[],[]⟩,⟨11417984119336499908225248116295027445879892243,79731780,[],[]⟩],[⟨21778074102360272525530164618703668480587,166281639,[153064063],[7,31,13,11,3767,1381,5,0,5,7,5,23,541,3,0,47,3]⟩,⟨45671929785785029709672681663493857806567074479,252387278,[],[7,3,3,13,11,3,3,3767,5,0,7]⟩,⟨2993155425866525873668180758094627588233147790816463,824414957,[536866807,798355423],[7,3,233,31,3,0,3,19,3,3,5,3,3,5,3,0,13,3,5,3767,3,151,5,3,7,0,3,5,5,7,3,263]⟩,⟨3064991583354392593075940721520106919436045305775991021,122203088,[],[3]⟩],[⟨664614103514079768477187967518715567,113263306,[],[3,3]⟩,⟨383123959337372660026196417452141201094038221264809573,103378119,[],[3]⟩],[⟨42535303892324661822428058436433810501,95380055,[],[]⟩,⟨23384027701870105395565322734891850188273480321199,310838843,[],[7,3,31,3,3,19,3,5,13,3,11,3,3767,3,5,3,0,3,7,3]⟩,⟨23945247704739106865125763613664103962766298999944333,98162219,[],[]⟩],[⟨1361129574882715596660560471977103488979,228550091,[],[7,19,5,3,3,3,1381,5,0,5,7]⟩],[⟨44601494432162248952121408325835799898637849,221067551,[],[7,31,3,13,11,3,3767,5,0,7,5,23,541,3,5,47,3,11]⟩,⟨45671936665310048833983684638589420785547559883,87004778,[],[3,3]⟩,⟨20769191972757663761288140442080463,82369883,[],[]⟩,⟨11417982616648480337751836680074407314272346637,212427427,[],[7,31,3,13,11,3,3767,1381,5,0,5,7]⟩,⟨11692015829342681775603777735519899630466221536679,85633980,[],[]⟩],[⟨42535301615002628811334735474845873227,147951827,[],[7,13,11,3,3767,1381,5,7,541,3,47,3]⟩,⟨2787593373368687306782837006209719689399019,249390648,[153064063],[7,31,3,5,13,3767,1381,5,0,5,7,5,23,3,5,0,47,3,11]⟩,⟨2854496012253025832822524112160177805636478273,91075586,[],[3,3]⟩,⟨42535301750391249354934929670342134131,130093424,[],[5,5]⟩,⟨5846006778258512309258830099166360571388602799823,510713463,[],[7,3,3,19,3,5,3,5,3,13,3,3,11,3767,3,5,3,7,0,3,7,3]⟩],[⟨730750979132957545107224440410842584341058979123,91077753,[],[3,3]⟩,⟨187072251346410072856748945610353369610837063082799,89576714,[],[]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w5 : replay k5 2 s5 (.wnd 82890822 [72031,131071,144061,149503,194911,524287,1048573,1994623,4194271,12474367,16777183,21033343,24948607,33548287,33554167,38273023,67108351] [3,0,3,0,3,7,3,47,3,31,3,5,17,397,1499,5,5,3,941,3,7,3,0,3,5,3,7,3,5,5,3,7,3,5,3,0,3,5,3,0,3,5,457,3,113,3,313,3,0,3,5,3,23,3,5,3,7,3,5,23,3,7,3,19,3,67,3,7,11,3,13,3,0,3,71,3,0,0,3,7,3,13,3,17,3,7,3,3,7,3,19,3,233,3,7,3,0,3,3,7,3,5,3,0,3,5,3,139,3,7,3,0,3,11,3,7,3,0,3,13,23,3,5,3,7,3,5,3,29,3,5,3,5,3,0,3,7,3,101,3,13,3,7,3,139,7,5,7,3,5,3,5,3,0,3,5,3,41,3,5,3,0,3,97,5,3,23,3,5,3,5,3,4987,5,3,23,5,3,541,3,5,3,13,3,53,3,131,3,5,3,37,3,5,3,179,23,3,1087,3,37,3,103,5,3,41,3,5,3,0,3] d5 (k5.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x5 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s5 U) : False := by
  apply replay_sound ha k5 _ 2 w5 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s4 : Node := ⟨[487,2251,4603,6091,8191,9343],[],604491820515676651070741,80,18013⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k4 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d4 : Table := #[[],[],[],[],[],[⟨81132173956925410992593517123551,575965,[524221,524287],[0,0,3]⟩,⟨19343469712823058575422721,471363,[],[]⟩,⟨2535367918729431110539231464191,684021,[524287],[0,3,7,3,3,7]⟩,⟨5070700639170365192977915397021,929096,[524287],[0,3,3,3,3,11,7]⟩,⟨38686670881967522892004451,592529,[524287],[0,3,3,7]⟩,⟨81131463868403115347887742438111,3200012,[524221,524287],[0,3,7,0,3,13,3,13,3,7,3,13,3,331,3,11,3,7,7,3,5,5,3]⟩,⟨618988669258669845716350241,531048,[524221,524287],[0,0]⟩,⟨162261801395871516432259111540541,4627672,[524221,524287,4194271],[0,3,7,3,0,3,13,3,3,7,3,19,3,13,3,0,3,331,3,11,3,7,7,3,5,5,3,7,23]⟩,⟨1237968745152409888016869571,690017,[524221,524287],[0,0,3,3,7]⟩,⟨81131357151120037298688580515011,849675,[524287],[0,3,3,7,3,3,7]⟩,⟨618987855064202129370254141,555290,[524287],[0,3]⟩,⟨162261587962786906932936868814441,5055028,[524287,1048447,4194271],[0,3,7,3,3,113,3,3,7,3,19,3,13,3,0,3,331,3,5,3,0,3,7,7,3,5,3,5,3,7,23]⟩,⟨1237967116774777845083480471,731512,[524287],[0,3,3,3,7]⟩,⟨2596193523896621181344959410007331,4145200,[524221,524287],[0,3,7,0,3,13,3,113,3,3,13,3,7,3,13,3,331,3,7,3,5,5,3,7]⟩,⟨19807535792788802872831972061,640033,[524221,524287],[0,0,7,3,7]⟩,⟨5192351005068250392271885682068361,6904404,[524221,524287,4194271],[0,3,7,3,0,3,13,3,3,113,3,313,3,7,3,19,3,13,3,0,3,331,3,5,7,3,5,3,5,3,7,23]⟩,⟨39614796599310681937819087991,3544248,[524221,524287],[0,3,7,0,3,13,3,113,3,3,7,3,3,331,3,7,3,5,5,3]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w4 : replay k4 2 s4 (.wnd 524220 [72031,131071,144061,194911,262111] [7,3,0,3,457,23,11,0,3,3,41,3,5,3,7,3,0,3,7,3,0,3,23,3,5,3,3,0,3,7,3,5,3,23,3] d4 (k4.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x4 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s4 U) : False := by
  apply replay_sound ha k4 _ 2 w4 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s3 : Node := ⟨[73,487,563,1151,1523],[],9017134890409993,54,2251⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k3 : List Node := [s4,s5]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d3 : Table := #[[],[⟨590710414946157651449,22798,[],[3,3,3]⟩,⟨37790566145057375710303,51973,[],[7,5,3,3,7,3,5,3,3,5]⟩,⟨2419264045723554670183859,27407,[],[5,3,5,3]⟩],[⟨1209511173347902676317051,33062,[18013],[7,181,5,0,3,7,3]⟩],[⟨37795064612467301983637,37486,[18013],[7,181,0,3,3,3,23,3,3,5]⟩,⟨302390752268488750006549,30374,[18013],[0,3,7,3]⟩,⟨73840141331774948419,19446,[18013],[5,0,5]⟩,⟨590780201433007213763,17076,[],[]⟩],[⟨144219144131879893,19424,[],[3,3,3]⟩,⟨36052523336257361,21275,[],[5,3]⟩,⟨1153868525764370261,17059,[],[]⟩,⟨75576518620703805580573,64822,[],[7,181,5,3,3,7,3,5,3,3,5]⟩,⟨37805734259591886666761,22570,[],[5,5,3]⟩,⟨302476117981010331465097,19782,[],[5,5,3]⟩],[⟨9450317419929026583661,27078,[18013],[0,3,7,3]⟩,⟨18463066039778894507,15838,[],[]⟩,⟨38703927637357117076991151,33838,[18013],[7,181,5,5,0,3,5]⟩],[⟨9451838622686496012839,21284,[],[5,3,3]⟩,⟨73799514163798883051,82407,[72031],[7,3,5,3,41,3,7,3,23,3,3,0,3,5]⟩,⟨590455151588198424427,51880,[],[7,5,5,3,3,23,3,7,3]⟩],[⟨4725697915909826392219,22698,[18013],[0,5,3]⟩,⟨37809363800220125486363,19880,[18013],[0,5,3]⟩],[⟨295296412293796774607,27840,[18013],[5,0,3,3]⟩,⟨2362607530144337276239,23225,[18013],[5,0,3]⟩],[⟨1180968309672848353003,50164,[],[7,3,3,23,3,7,3,3,3,5]⟩,⟨18450669242905040549,65810,[],[7,3,5,3,3,7,3,23,3,3,5]⟩,⟨75602841189615766266959,26896,[],[5,3,7,3]⟩,⟨4836674787579055633717273,79658,[72031],[7,3,5,3,5,3,41,3,7,3,7,3,0,5,3,19]⟩],[⟨295388911586236511471,19612,[],[5,3,3]⟩,⟨18452907580276752403,41916,[],[7,5,3,3,23,3,7,3]⟩],[⟨295373237825772377939,20975,[],[3,3,3]⟩,⟨144186421300816537,28340,[],[3,5,3]⟩,⟨4614716474347195837,21320,[],[3,3,3]⟩,⟨1153606716938189849,23572,[],[5,3]⟩,⟨1209705866462464825314449,24814,[],[5,3,5,3]⟩],[⟨4725447163582116888271,24544,[18013],[0,3,7,3]⟩,⟨73827266935071390593,25655,[18013],[0,3,3,3]⟩,⟨19353145185128633537490661,29971,[18013],[5,0,3,5]⟩],[⟨9445619012175407656841,682272,[72031,131071,149503,194911,284407,524287],[7,3,0,3,0,181,3,7,3,19,3,7,3,0,3,3,23,3,5,3,7,3,0,3,7,3,3,5,3,23,3,3,5,3,0,3,5,23,5,3,97,3,0,3]⟩,⟨75572508421934959061257,82568,[72031],[7,3,181,3,5,3,3,23,3,3,0,7,3,3,5,3]⟩,⟨37803728232961525028549,24395,[],[5,3,7,3]⟩,⟨18453886770048341167,36172,[],[7,5,3,3,5,3]⟩,⟨590620493422271927467,25468,[],[5,3,3,3]⟩,⟨147645856936349421359,28749,[],[5,7,5]⟩],[⟨4723097816295022533251,103333,[72031],[7,3,3,7,3,7,3,3,23,3,3,0,3,5,3,5,3,97]⟩,⟨37788560923268985389827,62792,[],[7,5,3,3,3,23,3,7,3,3,5]⟩,⟨302361724022291288464903,37138,[],[7,181,5,3,3,23,3,137,3]⟩,⟨75585687163255054695131,43467,[],[7,181,5,3,3,7,5,3,3]⟩,⟨2419135676094009210961031,30146,[],[5,3,7,3]⟩],[⟨576620414637409661,50562,[],[7,3,7,3,23,3,3,3,5]⟩,⟨4613424603011718397,37151,[],[7,5,3,23,3,7,3]⟩,⟨151155786533465962498897,60375,[],[7,5,3,3,3,7,3,5,3,3]⟩,⟨4837772461621829357882197,37410,[],[7,5,5,3,3,3,3,23,3,137]⟩,⟨1209367214165638110351569,43840,[],[7,5,5,3,3,3,7,5,3]⟩],[⟨1181030976874988254567,43011,[],[7,3,3,3,5,3,3,3,5]⟩,⟨37799142641377881100867,29925,[],[3,3,3,3]⟩,⟨9449192618440713053159,33903,[],[7,5,3,7,5,3]⟩,⟨75606852997970296116251,24695,[],[5,3,5,3]⟩,⟨604915308099979274780827,21396,[],[5,5,3]⟩],[⟨151129431768635187136859,705788,[72031,131071,149503,194911,262111,524287],[7,3,0,3,0,5,3,7,3,5,3,7,3,0,3,3,7,3,0,3,3,23,3,5,3,7,3,0,3,7,3,3,5,3,0,3,5,23,5,3]⟩,⟨4615276307283790139,17998,[],[]⟩,⟨302293119180161876656627,78437,[72031],[7,3,181,3,5,3,41,3,7,3,0,5,3,19,3,5]⟩,⟨9674954302750236443836927,43635,[],[7,181,5,5,3,3,3,23,3,137]⟩,⟨2418586782474339871281779,52641,[],[7,181,5,5,3,3,7,3,5,3]⟩],[⟨2363092624448904974537,19803,[18013],[0,5,3]⟩],[⟨576907235207192881,18091,[18013],[0]⟩,⟨1209364459663404449303933,44115,[18013],[7,181,5,0,3,3,3,23,3,5]⟩,⟨151230973931828924906837,20997,[18013],[5,0,5]⟩,⟨2362732900149997990171,21347,[18013],[5,0,5]⟩],[⟨2307250144219968377,22957,[18013],[0,3,3]⟩,⟨18459846912184161529,19725,[18013],[0,3,3]⟩,⟨604824597648568602500029,26757,[18013],[5,0,3,5]⟩,⟨4839080629937762087932733,22926,[18013],[5,0,5]⟩],[⟨36060705387104429,15823,[],[]⟩,⟨2361917767328675692597,51451,[],[7,181,3,7,3,5,3,3,3,5]⟩,⟨75593670566281415005897,33780,[],[7,181,5,3,3,3,3]⟩,⟨18897231630164487916469,38936,[],[7,181,5,3,7,5,3,3,5]⟩,⟨9452985269636914036033,18329,[],[3]⟩,⟨147687201374980445039,18259,[],[3]⟩],[⟨604792504785585179275561,29361,[18013],[5,0,3,7]⟩,⟨9448878835265369894663,31909,[18013],[5,5,0,3,3]⟩],[⟨302277079072513481113543,106007,[72031],[7,3,181,3,5,3,41,3,23,3,3,0,7,3,11,3,5]⟩],[⟨18902523315618055327349,23164,[],[5,3,3]⟩],[⟨144178770561939733,31748,[],[3,7,3,3]⟩,⟨151190091048567727477933,32531,[],[5,3,3,3,3]⟩,⟨37795150696185956474441,37287,[],[7,5,3,3,7,5,3,3]⟩,⟨1209641677729444444599341,27038,[],[5,3,7,3]⟩,⟨590486483650232649703,43357,[],[7,5,5,3,3,3,5,3]⟩],[⟨1181618441295463075907,18414,[18013],[0]⟩,⟨18460826470186219981,18354,[18013],[0]⟩],[⟨4837250529784684964837267,200092,[18013,131071,194911],[7,3,0,181,3,7,5,3,41,3,0,3,5,3,3,7,3,0,3,23,3,5,3,5,3]⟩,⟨38701873951294388922071059,38113,[18013],[7,181,5,5,3,0,3,3,23,7]⟩],[⟨9450818893971293630929,24848,[18013],[0,3,5,3]⟩,⟨75614111636113524062033,21510,[18013],[0,5,3]⟩],[⟨576937848359153509,16931,[],[]⟩],[⟨151212629617295327864371,24969,[18013],[0,3,5,3]⟩],[⟨1153929754936698329,16024,[],[]⟩,⟨9672245838166278390538687,737572,[72031,131071,524287],[7,3,0,3,0,181,3,7,3,19,5,3,7,3,5,5,3,41,3,5,3,3,23,3,5,3,7,3,0,3,7,3,7,3,11,3,31]⟩],[⟨77395766539658644807184633,202068,[18013,131071,194911],[7,3,0,5,3,7,5,3,41,3,0,3,5,3,3,7,3,3,7,3,0,3,23,3,5]⟩],[⟨18898685931305760976007,32797,[18013],[7,0,3,3,3,3,3]⟩,⟨151204606057700467084039,27221,[18013],[0,3,7,3]⟩,⟨302443484797618070919167,22824,[18013],[5,0,5]⟩],[⟨302406798408120469508761,27596,[18013],[0,3,5,3]⟩],[⟨2362453800024324527233,29752,[],[3,3,3,3]⟩,⟨590576384771231830541,33680,[],[7,181,7,5,3,3]⟩,⟨18901520320546149245441,25090,[],[3,7,3,3]⟩,⟨4615521213477217271,16850,[],[]⟩],[⟨2361792440575134766273,62032,[],[7,181,3,23,3,7,3,3,3,5]⟩,⟨18458074844166490963,22808,[],[5,3,3]⟩,⟨4614229116858253751,25403,[],[5,7,5]⟩,⟨147679364879678237651,19615,[],[5,3,3]⟩,⟨9672759088674461034784843,114427,[72031],[7,3,181,3,5,3,5,3,41,3,7,3,3,0,5,3,19]⟩],[⟨604719143465169760347263,37762,[18013],[7,5,0,3,3,3,3,23,3,5]⟩,⟨1209575355155805430051639,29797,[18013],[5,0,3,5]⟩,⟨9677570479674091168651703,25122,[18013],[5,0,7,5]⟩],[⟨151147765990046878932973,75484,[72031],[7,3,5,3,41,3,7,3,23,3,3,0,7,3,3,5]⟩,⟨2361432914198106765059,529660,[72031,131071,194911,524287],[7,3,0,3,0,5,3,7,3,5,5,3,41,3,5,3,7,3,0,3,3,23,3,5,3,3,0,3,7]⟩],[⟨2418772913098489380805937,42009,[18013],[7,5,3,0,3,3,3,3,23,3]⟩,⟨19352118279412266629673649,33277,[18013],[7,5,5,0,3,3,7]⟩],[⟨590741760553551494861,21196,[],[5,3,3]⟩,⟨4726406667162419678797,18719,[],[5,3,3]⟩,⟨4836418146658933294481557,108249,[72031],[7,3,5,3,5,3,41,3,7,3,23,3,3,0,7,3,11]⟩],[⟨1181299009584228203563,26721,[],[3,3,3,3]⟩,⟨295306218647284043951,29847,[],[7,5,3]⟩,⟨9451337094535956807851,22900,[],[3,3,3]⟩,⟨4613669410945840033,32568,[],[5,3,5,3]⟩,⟨18904816469530251352003,19706,[],[5,5,3]⟩],[⟨73836223267682234071,20992,[18013],[5,0,3]⟩,⟨154782084200482024244474603,250288,[18013,131071,194911],[7,3,0,181,3,7,5,3,7,3,5,3,41,3,0,3,5,3,3,7,3,0,3,23,3,5]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w3 : replay k3 2 s3 (.wnd 18012 [2251,4603,6091,8191,9007,9343,15583,16381] [3,0,3,0,13,5,7,3,11,3,0,3,3,0,3,0,3,0,5,3,0,5,3,0] d3 (k3.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x3 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s3 U) : False := by
  apply replay_sound ha k3 _ 2 w3 r
  intro n hn
  simp only [k3,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl
  · exact x4 ha
  · exact x5 ha
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s2 : Node := ⟨[73,487,563,761],[2],35230637816109,46,2251⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k2 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d2 : Table := #[[],[⟨140859974643093,16102,[13697,15583],[0,0,0]⟩,⟨577091357025117581,12813,[],[]⟩,⟨36933538686416290629,14756,[13697],[0]⟩,⟨147668553433611137133,99908,[13697,15583,16381,72031,73727],[3,7,3,0,0,0,7,191,0,5,3,41,0,0,3,7,0,0,11,3,0,0,0,31,5,3,113,3,0,0,0,0,5,11,0,3,5,0,0,0,47,7,23]⟩,⟨590871017670606624681,16437,[13697,15583,16381],[3,0,0,0]⟩,⟨9017188174601381,10834,[],[]⟩],[],[⟨1153784052301574763,21404,[13697,15583,16381,21023],[3,7,0,11,0,0,0,47,3,0,0]⟩,⟨4616673904522560591,14811,[13697],[0,0]⟩,⟨18028147165622163,18359,[13697,15583],[3,11,0,0,0,47]⟩,⟨73859788338159911771,14203,[],[]⟩,⟨72136615513442391,12782,[],[]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w2 : replay k2 2 s2 (.wnd 13696 [2251,8191,9007,9343,10133] [3,0,0,0,0,7,17,5,7,3,0,17,3,5,0,0,0,3,0,0,0,0,0,5,3,0,0,0,5,5,3,0,0,0,37,5,23] d2 (k2.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x2 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s2 U) : False := by
  apply replay_sound ha k2 _ 2 w2 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s1 : Node := ⟨[73,487,563,761,1151],[],4505607125149051,53,2251⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k1 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d1 : Table := #[[],[⟨18014425646022227,9293816,[],[]⟩,⟨18446756210418466771,21278800,[21033343],[3,3,7,37,3,5,3,3,3,3,0,23,29]⟩,⟨36028830725542097,12826755,[],[3]⟩,⟨288230778198556261,8602903,[],[]⟩,⟨2535303348016963649796552383269,21249908,[16777183],[3,0,71,19,5,3,37,3,3,19,5,3,3,67,3]⟩,⟨81129687793565763169548073648069,29574023,[16777183,23718847],[3,3,0,19,5,3,37,3,3,61,3,83,19,3,5,3,3,67,3,0]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w1 : replay k1 2 s1 (.wnd 10134000 [2251,4603,8191,9007,9343,15583,16381,18013,72031,131071,144061,144103,149503,262111,284407,524221,524287,657583,1048447,1048573,1178623,1751821,1994623,2096893,2629897,4194271,5184103,8968591,9101023,9224191] [3,0,3,7,3,0,3,0,3,7,3,47,7,7,5,3,5,3,37,3,5,3,353,5,3,7,0,3,5,5,3,19,0,3,5,3,17,3,41,3,7,3,5,3,0,0,3,13,3,137,5,3,23,3,5,3,5,3,7,3,5,3,23,3,7,3,19,3,11,3,13,3,0,3,0,3,7,3,13,3,17,5,3,0,3,5,3,1231,3,5,181,3,7,3,19,3,233,3,7,5,3,7,3,5,3,0,3,5,5,3,41,3,5,3,331,3,5,3,0,3,5,3,13,3,5,3,53,3,0,3,7,3,0,3,0,3,7,3,5,3,23,3,5,3,7,3,5,3,29,7,3,11,3,0,3,7,3,101,3,13,3,3,0,3,5,3,19,3,5,3,0,3,5,3,3,17,3,5,3,113,3,5,3,17,3,5,3,3,3,11,0,3,7,0,3,0,3,137,3,101,3,13,3,43,3,0,3,3,3,11,5,3,0,5,3,7,3,5,3,0,3,5,3,23,3,5,3,7,3,31,43,7,23,3,17,3,5,3,17,3,0,3,47,3,31,3,67,3,5,3,5,3,0,3,5,3,0,3,5,3,41,3,5,0,3,5,3,541,13,3,53,11,3,7,433,3,7,5,3,59,3,23,3,1087,3,5,3,41,3,5,3,7,3,257,3,11,3,11,3,83,3,7,3,3,5,3,0,3,5,3,97,3,0,3,11,3,23,3] d1 (k1.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x1 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1 U) : False := by
  apply replay_sound ha k1 _ 2 w1 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s0 : Node := ⟨[47,73,127,487],[2,1,1],4417448981823,43,488⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k0 : List Node := [s1,s2,s3,s6,s7,s12]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d0 : Table := #[[],[⟨564942642008697,5105,[4603],[3,37,0,0,3,0,5,23,17,11,0,0,5,3,31,0,31,5,13,0]⟩,⟨1128402494930757,7216,[4603,5843,6143],[3,37,0,3,0,5,17,3,5,5,23,0,5,3,31,7,31,3,5,13,3]⟩,⟨17658201573009,4281,[],[3,37,7,0,3,5,23,5,31,37,0,31,5,17,0]⟩,⟨17638466501889,24396,[2251,5843,6143,8191,9007,9343,10133,15583,18287,18541,21023],[3,0,3,37,0,11,7,17,5,7,0,0,0,0,3,0,3,11,5,59,0,13,5,3,0,23,0,13,5,5,47,17,3,5,11,5,73,37,5,7,41,0,0,0,5,3,0,3,31,7,5,37,5,23,0,0,0,0,0]⟩,⟨9027062215926201,32728,[4603,5843,6007,6143,8191,9011,9343,15583,18541,28031],[3,0,3,37,0,11,5,0,0,0,0,3,0,3,5,5,7,23,0,3,0,3,7,5,0,67,0,0,5,3,0,3,23,0,13,5,0,0,17,3,5,3,11,5,73,37,0,0,0,0,5,3,0,3,31,7,5,0,0,0,0,0,0]⟩,⟨282155518751697,6635,[5843,6007,6091,6143],[3,37,0,7,17,0,3,0,3,0,5,5,23,0,5,3,31,37,5,0]⟩],[],[⟨4417448981823,4100,[],[3,37,7,0,0,5,23,17,11,5,5,31,37,0,31,5,17,0]⟩,⟨8823303609363,5190,[],[3,37,7,17,0,17,5,5,23,5,3,31,37,0,31,5,13,17,0,0]⟩,⟨2258287778948151,5571,[4603],[3,37,3,3,0,5,23,5,3,31,31,5,13]⟩,⟨70585195432959,5871,[5843],[3,37,7,17,0,0,0,3,5,5,23,0,17,11,5,7,5,3,31,37,5,0]⟩,⟨70507570819887,28448,[2251,6091,8191,9007,9343,10133,15583,21023],[3,0,3,0,0,0,0,7,17,5,7,3,0,3,7,0,0,79,0,3,0,3,0,0,0,0,0,13,5,3,0,0,0,0,0,5,47,5,3,0,3,0,0,0,0,37,5,23,0]⟩,⟨140985127885779,36444,[5843,6007,6143,8191,9011,9343,13697,15583,21023,28031],[3,0,3,7,37,0,11,5,7,17,5,7,0,0,0,0,17,3,5,3,5,23,7,0,5,3,0,3,7,5,0,67,11,7,5,5,3,0,3,23,0,13,5,5,47,7,0,5,3,0,3,31,7,5,0,37,5,23,0,0,0,0,0]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w0 : replay k0 2 s0 (.wnd 2250 [563,751,761,1151,1523] [7,3,23,13,5,5,0,0,0,0,0,3,19,3,7,3,3,5,3,0,0,11,3,5,17,13,0,3,0,7,5,19] d0 (k0.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x0 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s0 U) : False := by
  apply replay_sound ha k0 _ 2 w0 r
  intro n hn
  simp only [k0,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · exact x1 ha
  · exact x2 ha
  · exact x3 ha
  · exact x6 ha
  · exact x7 ha
  · exact x12 ha
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem eliminated {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[47,73,127,487],[2,1,1],4417448981823,43,488⟩ U) : False := x0 ha U r
end OMA.Min487H3P211

namespace OMA.Min487H3P22
open ElevenCensusReplay ElevenReplaySound FortySevenLeafHint
open FortySevenLeaf (Table)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s0 : Node := ⟨[47,73,127,487],[2,2],4417448981823,43,488⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k0 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d0 : Table := #[[],[⟨295698426071962564323,9670,[9343],[0]⟩,⟨591426876604771817487,9414,[9343],[0]⟩,⟨288755178731988021,8805,[],[]⟩,⟨2365193668993713880011,10617,[9343],[0,23]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w0 : replay k0 2 s0 (.wnd 9342 [751,1151,4603,6007,8191] [7,3,23,3,0,0,0,0,0,5,0,7,17,5,0,0,0,0,0,0,0,0,5,3,0,3,0,19,3,0,0,0,7,3,5,3,0,0,5,3,5,3,17,3,0,0,0,0,5,7,41,0,11,3,5,3,0,0,0,0,13,37,5,0,0,0,3,31,3,0,0,0,0,0,5,19,17,67,0,0,0,3] d0 (k0.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x0 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s0 U) : False := by
  apply replay_sound ha k0 _ 2 w0 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem eliminated {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[47,73,127,487],[2,2],4417448981823,43,488⟩ U) : False := x0 ha U r
end OMA.Min487H3P22

namespace OMA.Min487H3P31
open ElevenCensusReplay ElevenReplaySound FortySevenLeafHint
open FortySevenLeaf (Table)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s0 : Node := ⟨[47,73,127,487],[3,1],4417448981823,43,488⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k0 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d0 : Table := #[[],[⟨4506302420941751,23343,[],[3]⟩,⟨2306911705755829951,30222,[],[53,3,7,3]⟩,⟨36928691053876193101,14688,[],[]⟩,⟨75618520488128359348951,19948,[],[5]⟩,⟨38711394351900570849277151,24038,[],[5,7]⟩],[],[⟨1181510202323514418153,20581,[18541],[3,0]⟩,⟨75608550334936263833753,23868,[],[3]⟩,⟨18892983656107151658203,85934,[],[7,3,181,3,5,3,3,5,3,11,3,113,3,5,3]⟩,⟨9231325854129155653,16250,[],[]⟩,⟨75613176038517480036853,21874,[],[5]⟩,⟨18907733820952141075103,16562,[],[]⟩,⟨4838724723028035504692453,25625,[],[5,3,3]⟩,⟨9679437464775007290009703,19286,[],[5]⟩,⟨1209095356326769892171903,114110,[],[7,3,5,3,5,3,41,3,7,3,5,3,3,11,3,3,113,3]⟩],[],[],[],[⟨1153946289233906957,15766,[],[]⟩,⟨36044418964843007,32304,[],[3,3,3,3,3]⟩,⟨18452221859487710407,47161,[],[7,5,53,3,3,3,5]⟩,⟨604847473464962789093407,25167,[],[5,3,3]⟩,⟨309639608351353833677240807,32047,[],[5,53,5,3,3]⟩],[],[⟨1180998303119893727659,46465,[],[7,181,53,3,7,3,3,5]⟩,⟨18905240873437519261009,19176,[],[3]⟩,⟨144192424282413359,26138,[],[3,7,3]⟩,⟨75580415995886252863759,53623,[],[7,53,5,3,3,3,113,7,3,3]⟩,⟨1209879782165768851362109,20294,[],[5]⟩,⟨2419637381450727358798159,21681,[],[5]⟩],[],[⟨590832922576621024561,17602,[],[]⟩,⟨302465138359064719254761,20711,[],[3]⟩,⟨37811568360799669826461,18539,[],[]⟩,⟨19356878770308136000636661,22020,[],[5]⟩],[],[⟨590750225106788599313,20802,[18541],[3,0]⟩,⟨72126866633509213,14578,[],[]⟩,⟨9446413857311853025363,89920,[],[7,3,181,3,53,3,3,5,3,113,3,5,3,5,3,97]⟩,⟨4615624829676836813,16407,[],[]⟩,⟨37816657936598505604363,16040,[],[]⟩,⟨1153347393694350263,37915,[],[7,5,3,3,3,3,5]⟩,⟨37806275966089846582013,22123,[],[5]⟩,⟨604542688265364475303063,121246,[],[7,3,53,3,5,5,3,41,3,7,3,5,3,3,113,3,3,5]⟩,⟨19353877164280318567643863,27990,[],[5,3,3,3]⟩],[],[],[],[⟨36924563211932973217,19013,[18541],[3,0]⟩,⟨18902794163940629862617,22694,[18541],[3,0]⟩,⟨590443627063093297667,63912,[],[7,181,3,5,3,11,3,113,3,5,3,5]⟩,⟨288497445354610717,15125,[],[]⟩,⟨302265846280268184177067,140626,[131071],[7,3,0,181,3,7,5,3,7,53,3,5,3,5,3,3,113,3,3,5,3,3]⟩,⟨147690516880604000117,17740,[],[]⟩,⟨2363063385147790077517,20111,[],[5]⟩,⟨1209723199958065871226917,24275,[],[5]⟩,⟨302501831826055865381167,17903,[],[]⟩,⟨37786654593540200056967,78288,[],[7,3,5,3,41,3,7,3,5,3,11,3,113,3,5]⟩,⟨19344124663735471496196367,943944,[131071,262111,524287],[7,3,0,3,0,5,3,7,3,5,53,3,5,3,61,3,5,3,41,3,5,3,3,7,3,0,3,3,5,3,19,3,5,3,113,3,5,3,17]⟩],[],[⟨4726609591791594926219,17825,[],[]⟩,⟨1181080147297247823569,38684,[],[7,5,3,3,3,7,3,5]⟩,⟨18906551022557022648419,17707,[],[]⟩,⟨4840505047544335540711169,16131,[],[]⟩,⟨151151604740399549281069,67410,[],[7,3,181,3,53,3,5,3,3,113,7,3,3,5]⟩,⟨73854386481836682419,15340,[],[]⟩,⟨2419611855897626608980919,21995,[],[5]⟩,⟨18454655069460109769,32660,[],[5,5,3,3,7]⟩,⟨295419306194319964619,15240,[],[]⟩],[],[⟨295434495380324938171,16495,[],[]⟩,⟨151241801373487523070371,19196,[],[3]⟩,⟨9447659512635968061821,51654,[],[7,181,5,3,3,3,113,7,3,3]⟩,⟨4616233470980303971,14213,[],[]⟩,⟨151236693824846220290471,20005,[],[5]⟩,⟨4836540978787774489624021,92379,[],[7,3,181,3,5,3,53,3,5,3,41,3,113,7,3]⟩,⟨2363188715701151996171,16499,[],[]⟩,⟨77422610986555883876282671,24121,[],[5,3]⟩],[],[⟨36063135651473573,14705,[],[]⟩,⟨576668937019220623,38781,[],[7,53,3,3,3,3,5]⟩,⟨75613790071171913953723,21634,[],[3]⟩,⟨151217120826145139846623,23864,[],[5]⟩,⟨9676858709305609767106223,28399,[],[53,5,3,3]⟩,⟨2418043099986426273186173,202073,[131071],[7,3,0,181,3,7,5,3,7,5,3,41,3,3,5,3,19,3,11,3,3,113,3,5]⟩,⟨1181483252809982209123,18553,[],[]⟩],[],[],[],[⟨4725876652353878155177,21543,[],[3]⟩,⟨2419318357021174125916577,26393,[],[3,3,3]⟩,⟨302442198592974189943477,22963,[],[5]⟩,⟨605008657355025080848727,17739,[],[]⟩,⟨154829255357178392750764877,28558,[],[53,5,3,3]⟩],[],[⟨9452642134432684224929,19124,[],[3]⟩,⟨2362016102170213233779,45378,[],[7,181,5,3,3,7,3,5]⟩,⟨37810793834758465145129,18989,[],[3]⟩,⟨9680419140986907641605379,17187,[],[]⟩,⟨604941279672724265694029,20235,[],[5]⟩,⟨151162079673947759117879,52180,[],[7,5,5,3,3,3,3,113,7,3]⟩,⟨2419779537037674830194229,20084,[],[5]⟩],[],[⟨73817739957446823131,38394,[],[7,181,3,3,7,3,3,5]⟩,⟨1181663132742563853281,17646,[],[]⟩,⟨37789520651986250427331,57103,[],[7,181,5,53,3,3,113,7,3,3,5]⟩,⟨18464387910326885981,14653,[],[]⟩,⟨604928888153545919187481,20773,[],[3]⟩,⟨302532511176321890615531,16080,[],[]⟩,⟨4724118128807839228031,43153,[],[7,5,3,3,3,3,7,3]⟩,⟨75622963135297929943181,18588,[],[]⟩,⟨2418418115942290510012231,68309,[],[7,3,5,3,53,3,5,3,3,7,3,113,7,3]⟩,⟨38713668676569149919457381,22090,[],[5]⟩],[],[⟨590791164595073963683,19084,[18541],[3,0]⟩,⟨37806582979882970335283,21878,[],[3]⟩,⟨75628699018364072800033,17084,[],[]⟩,⟨9447068501750423004233,64720,[],[7,5,3,3,3,5,3,11,3,113,3,5]⟩,⟨75607936344831861416183,24161,[],[5]⟩,⟨9231250889820227083,16405,[],[]⟩,⟨1209011570806364970081733,902348,[131071,524287],[7,3,0,3,0,181,3,7,3,19,53,3,5,3,61,3,5,3,41,3,5,3,3,5,3,19,3,5,3,113,3,5,3,17,3,5,3,23,3,3]⟩,⟨590736750461242278683,18758,[],[5]⟩,⟨4840014179474518326870733,17965,[],[]⟩,⟨147612667113511157633,53381,[],[7,5,5,3,3,5,3,3,113]⟩],[],[],[],[⟨18463408660578901387,17729,[],[]⟩,⟨9451974055114931884787,20887,[18541],[3,0]⟩,⟨295239835741029070337,51386,[],[7,3,3,5,3,3,113,3,3,5]⟩,⟨151142149251063835943737,91527,[],[7,3,5,3,53,3,3,7,3,5,3,113,3,5,3]⟩,⟨288495102569623987,15259,[],[]⟩,⟨147689317538525927387,17924,[],[]⟩,⟨151260149226983919988837,16759,[],[]⟩,⟨4613191868336002937,42891,[],[7,5,3,3,3,3,3]⟩,⟨2361631627851968196337,73739,[],[7,3,5,3,53,3,5,3,3,5,3,113]⟩],[],[⟨72095617063664839,26547,[],[3,7,3]⟩,⟨9453297210496105773139,17662,[],[]⟩,⟨1209808704958966694705639,21926,[],[5]⟩,⟨302305704692826058125989,65145,[],[7,181,5,3,5,3,3,11,3,113,7,3]⟩,⟨147709992152538145339,15203,[],[]⟩,⟨4839263654769155340423839,21749,[],[5]⟩],[],[⟨36911123129933882441,33491,[],[7,3,3,3,7,3,3]⟩,⟨590867634472519414091,16534,[],[]⟩,⟨18895913781846003128641,46891,[],[7,5,53,3,3,7,3,5]⟩,⟨302482908422299897690291,19249,[],[3]⟩,⟨576744979710394241,28410,[],[5,3,3,7]⟩,⟨9232445749639595891,14246,[],[]⟩,⟨295253096806530400441,39297,[],[7,5,53,5,3,3,7]⟩,⟨4726366582415962632091,16543,[],[]⟩],[],[⟨295393144121220036443,19274,[18541],[3,0]⟩,⟨4723495263124436122993,66955,[],[7,3,53,3,3,7,3,5,3,113,3,5,3,5]⟩,⟨151218348816489698751793,23578,[],[3]⟩,⟨4615587347831747843,16565,[],[]⟩,⟨73805724363980524393,55115,[],[7,53,5,3,3,5,3,113,3]⟩,⟨9677529323766564274926493,25291,[],[5,3,3]⟩],[],[],[],[⟨2363082574899616382947,19908,[],[3]⟩,⟨1209733023769027364958347,23980,[],[3]⟩,⟨4725838275193010531047,21781,[],[5]⟩,⟨2419298710598593216526447,26751,[],[5]⟩,⟨75568695995212064110997,111622,[],[7,3,181,3,5,3,41,3,5,3,3,11,3,3,113,3,3,5]⟩,⟨36923720985590793547,17100,[],[]⟩,⟨302522795457848143411997,16616,[],[]⟩,⟨38685887695843091024196397,9469216,[524287,1994623],[3,0,3,7,3,47,3,19,3,233,3,7,3,5,3,0,3,5,3,61,3,5,3,11,3,5,3,331,3,5,19,3,5,3,7,3,5,3,17,3,5,3,3]⟩,⟨18902363002951824288947,20520,[],[5]⟩],[],[⟨590535199368478696249,39471,[],[7,53,3,3,7,3,3,5]⟩,⟨9453197484544699363099,17870,[],[]⟩,⟨18905440313165267814649,18937,[],[3]⟩,⟨9227251372956446449,33301,[],[7,53,5,3,7,3]⟩,⟨147708433911093743299,15378,[],[]⟩,⟨1209892545721439948471749,20026,[],[5]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w0 : replay k0 2 s0 (.wnd 18012 [563,751,761,863,1523,2251,5843,6007,6091,6143,6857,6911,7883,8191,9007,9011,9137,9343,10151,13723,13807,15583,15767,16381] [7,3,23,3,0,3,13,5,37,0,11,0,0,0,0,0,0,11,5,0,23,0,0,0,0,0,0,3,3,3,3,13,41,3,7,3,11,5,3,0,3,0,3,7,3,0,31,5,0,3,17,3,5,5,23,0,19,3,0,3,5,0,0,3,0,3,0,11,5,59,0,7,3,5,3,0,23,0,13,0,0,3,5,3,17,3,5,0,0,11,5,73,0,0,0,0,5,11,3,5,3,0,5,17,31,7,5,0,0,0,0,7,0,0,0,0,3,31,3,53,0,7,5,13,7,0,0,0,0,0,43,5,0,0,0,3,3,0] d0 (k0.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x0 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s0 U) : False := by
  apply replay_sound ha k0 _ 2 w0 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem eliminated {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[47,73,127,487],[3,1],4417448981823,43,488⟩ U) : False := x0 ha U r
end OMA.Min487H3P31

namespace OMA.Min487H3P4
open ElevenCensusReplay ElevenReplaySound FortySevenLeafHint
open FortySevenLeaf (Table)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
def s0 : Node := ⟨[47,73,127,487],[4],4417448981823,43,488⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private def k0 : List Node := []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private noncomputable def d0 : Table := #[[],[⟨563810141297833,9178,[],[]⟩,⟨4618168867370550103,11399,[9343],[11,0]⟩,⟨4509730384522081,10300,[9343],[0]⟩,⟨36939201579620365471,12930,[9343],[41,11,0]⟩]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
private theorem w0 : replay k0 2 s0 (.wnd 9342 [647,751,2591,6007,8191] [7,3,23,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,71,3,19,3,0,0,0,3,13,3,0,0,7,3,5,3,0,0,0,3,5,3,17,3,0,0,0,0,0,0,0,0,11,3,5,3,0,0,0,0,0,0,0,0,0,0,3,31,3,0,0,0,0,0,0,0,0,0,0,0,23,3] d0 (k0.map fun t => (t,.exit)))=true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem x0 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s0 U) : False := by
  apply replay_sound ha k0 _ 2 w0 r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 48000 in
theorem eliminated {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[47,73,127,487],[4],4417448981823,43,488⟩ U) : False := x0 ha U r
end OMA.Min487H3P4

namespace OMA.FortySevenMin487
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem h2 (p : ℕ) (S : Finset ℕ) (prime : p.Prime) (floor : 53≤p)
    (pr : ∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ))
    (bal : ((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8608629087*(∏r∈S,r))
    (free : ∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1)
    (cost : (∑r∈S,(r+1).factorization 3)=2)
    (small : 487∈S ∧ ∀r∈S,487≤r) : False := by
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨run,eq⟩ := root487 (D:=17663072260653) [37,47,71,127,487] odd
    (fun r h => (pr r h).2) bal (fun r h => (free r h).2.2) cost
    (by decide) small.1 small.2 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rcases profiles_two _ eq with v|v
  · rw [v] at run
    exact Min487H2P22.eliminated (by omega) (S.erase 487) run
  · rw [v] at run
    exact Min487H2P211.eliminated (by omega) (S.erase 487) run

theorem h3 (p : ℕ) (S : Finset ℕ) (prime : p.Prime) (floor : 53≤p)
    (pr : ∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ))
    (bal : ((2^(8*p)+1)/257)*2^40*(∏r∈S,(r+1))=2^(8*p+1)*2152976517*(∏r∈S,r))
    (free : ∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1)
    (cost : (∑r∈S,(r+1).factorization 3)=4)
    (small : 487∈S ∧ ∀r∈S,487≤r) : False := by
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨run,eq⟩ := root487 (D:=4417448981823) [47,73,127,487] odd
    (fun r h => (pr r h).2) bal (fun r h => (free r h).2.2) cost
    (by decide) small.1 small.2 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rcases profiles_four _ eq with v|v|v|v|v
  · rw [v] at run
    exact Min487H3P4.eliminated (by omega) (S.erase 487) run
  · rw [v] at run
    exact Min487H3P31.eliminated (by omega) (S.erase 487) run
  · rw [v] at run
    exact Min487H3P22.eliminated (by omega) (S.erase 487) run
  · rw [v] at run
    exact Min487H3P211.eliminated (by omega) (S.erase 487) run
  · rw [v] at run
    exact Min487H3P1111.eliminated (by omega) (S.erase 487) run

end OMA.FortySevenMin487

/-! Actual terminal paths, quantitative seed-prime bounds and the least support prime in the registered Q47 equations. -/
namespace OMA.Q47TerminalParity
open Finset

def seed (p : ℕ) := (2^(8*p)+1)/257

/-- Data shared by the three residual equations after removing 127. -/
structure Source (p z D v : ℕ) (S : Finset ℕ) : Prop where
  prime : p.Prime
  large : 53 ≤ p
  row : D ∈ ({8608629087,2152976517,8631514233}:Finset ℕ)
  order : ∀r : ℕ, r.Prime → r ∣ seed p → r=257 ∨ 32*p ∣ r-1
  ordinary : ∀r∈S, 127<r ∧ r.Prime
  balance : seed p*2^z*(∏r∈S,(r+1)) = 2^(8*p+1)*D*(∏r∈S,r)
  budget : ∑r∈S,(r+1).factorization 3 = v

private theorem scalar_small {r D : ℕ} (row : D∈({8608629087,2152976517,8631514233}:Finset ℕ))
    (rp : r.Prime) (dv : r∣D) : r≤127 := by
  have h : ∀d∈({8608629087,2152976517,8631514233}:Finset ℕ),∀x∈d.primeFactors,x≤127 := by
    decide +kernel
  have pos : ∀d∈({8608629087,2152976517,8631514233}:Finset ℕ),d≠0 := by decide
  exact h D row r ((Nat.mem_primeFactors_of_ne_zero (pos D row)).mpr ⟨rp,dv⟩)

theorem seed_dvd_support {p z D v S} (src : Source p z D v S) : seed p ∣ ∏r∈S,r := by
  have dv : seed p ∣ 2^(8*p+1)*D*(∏r∈S,r) := by
    rw [←src.balance]
    exact (dvd_mul_right (seed p) _).mul_right _
  refine Nat.Coprime.dvd_of_dvd_mul_left ?_ dv
  apply Nat.coprime_of_dvd
  intro t tp td ds
  have small : t ≤ 127 := by
    rcases tp.dvd_mul.mp ds with a|b
    · exact (Nat.le_of_dvd (by decide) (tp.dvd_of_dvd_pow a)).trans (by decide)
    · exact scalar_small src.row tp b
  rcases src.order t tp td with eq|step
  · omega
  · have bound := Nat.le_of_dvd (show 0<t-1 by have := tp.two_le; omega) step
    have := src.large
    omega

theorem seed_squarefree {p z D v S} (src : Source p z D v S) : Squarefree (seed p) := by
  have h : Squarefree (∏r∈S,r) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro r rm t tm ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (src.ordinary r rm).2 (src.ordinary t tm).2).mpr ne)
    · exact fun r rm => (src.ordinary r rm).2.prime.squarefree
  exact h.squarefree_of_dvd (seed_dvd_support src)

theorem prime_in_support {p z D v S t} (src : Source p z D v S)
    (tp : t.Prime) (dt : t∣seed p) : t∈S := by
  obtain ⟨r,rm,dr⟩ := (Prime.dvd_finsetProd_iff tp.prime _).mp (dt.trans (seed_dvd_support src))
  exact (Nat.prime_dvd_prime_iff_eq tp (src.ordinary r rm).2).mp dr ▸ rm


theorem seed_exact {p : ℕ} (odd : Odd p) : 257 * seed p = 2^(8*p)+1 := by
  unfold seed
  apply Nat.mul_div_cancel'
  obtain ⟨u,rfl⟩ := odd
  have a : 2^16 ≡ 1 [MOD 257] := by decide
  have b := (a.pow u).mul (Nat.ModEq.refl (2^8))
  rw [one_pow,one_mul,←pow_mul,←pow_add] at b
  change _ % 257 = _ at b
  norm_num only [Nat.reducePow,Nat.reduceMod] at b
  rw [show 8*(2*u+1)=16*u+8 by omega]
  omega

end OMA.Q47TerminalParity

/- The scalar pays for at most eight exceptional predecessor branches,
including all four powers of three in the 61,73,127 branch. -/
namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity

def tokens (D : ℕ) := if D=2152976517 then 8 else 7

private theorem scalar_row {D : ℕ} (row : D∈({8608629087,2152976517,8631514233}:Finset ℕ)) :
    D≠0 ∧ (∀c∈D.primeFactors,c≠2 ∧ c≤127) ∧ (∑c∈D.primeFactors,D.factorization c)≤tokens D := by
  have all : ∀d∈({8608629087,2152976517,8631514233}:Finset ℕ),
      d≠0 ∧ (∀c∈d.primeFactors,c≠2 ∧ c≤127) ∧ (∑c∈d.primeFactors,d.factorization c)≤tokens d := by decide +kernel
  exact all D row

theorem ledger {p z D v S} (src : Source p z D v S) {c : ℕ} (c2 : c≠2) :
    (seed p).factorization c+(∑r∈S,(r+1).factorization c)=D.factorization c+(if c∈S then 1 else 0) := by
  have kn := (seed_squarefree src).ne_zero
  have dn := (scalar_row src.row).1
  have den : (∏r∈S,r)≠0 := (prod_pos (fun r m=>(src.ordinary r m).2.pos)).ne'
  have num : (∏r∈S,(r+1))≠0 := (prod_pos (fun r _=>Nat.succ_pos r)).ne'
  have f := congrArg Nat.factorization src.balance
  rw [Nat.factorization_mul (a:=seed p*2^z) (mul_ne_zero kn (by positivity)) num,
    Nat.factorization_mul (a:=seed p) kn (by positivity),
    Nat.factorization_mul (a:=2^(8*p+1)*D) (mul_ne_zero (by positivity) dn) den,
    Nat.factorization_mul (a:=2^(8*p+1)) (by positivity) dn,
    Nat.prime_two.factorization_pow,Nat.prime_two.factorization_pow,
    Nat.factorization_prod (g:=fun r:ℕ=>r+1) (fun r _=>Nat.succ_ne_zero r),
    Nat.factorization_prod (g:=fun r:ℕ=>r) (fun r m=>(src.ordinary r m).2.ne_zero)] at f
  have val := congrArg (fun F:ℕ→₀ℕ=>F c) f
  have thin : (∑r∈S,r.factorization c)=(if c∈S then 1 else 0) := by
    calc
      _ = ∑r∈S,(if r=c then 1 else 0) := by
        apply sum_congr rfl
        intro r m
        rw [(src.ordinary r m).2.factorization,Finsupp.single_apply]
      _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,Ne.symm c2,
    if_false,zero_add,add_zero,thin] using val

private theorem small_off {p z D v S c} (src : Source p z D v S) (cm : c∈S) :
    D.factorization c=0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro div
  obtain ⟨above,cp⟩ := src.ordinary c cm
  obtain ⟨nz,small,_⟩ := scalar_row src.row
  have le := (small c (Nat.mem_primeFactors.mpr ⟨cp,div,nz⟩)).2
  omega

theorem supported {p z D v S c r} (src : Source p z D v S) (rm : r∈S)
    (cp : c.Prime) (c2 : c≠2) (cd : ¬c∣D) (dvd : c∣r+1) : c∈S := by
  by_contra off
  have law := ledger src c2
  rw [Nat.factorization_eq_zero_of_not_dvd cd,if_neg off] at law
  have pos : 0<(r+1).factorization c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero r) dvd
  have inc := single_le_sum (f:=fun n:ℕ=>(n+1).factorization c) (fun _ _=>Nat.zero_le _) rm
  omega

theorem unique {p z D v S c x y} (src : Source p z D v S) (cm : c∈S) (xm : x∈S) (ym : y∈S)
    (cx : c∣x+1) (cy : c∣y+1) : x=y := by
  by_contra ne
  obtain ⟨high,cp⟩ := src.ordinary c cm
  have l := ledger src (by omega : c≠2)
  rw [small_off src cm,if_pos cm] at l
  have ox : 0<(x+1).factorization c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero x) cx
  have oy : 0<(y+1).factorization c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero y) cy
  have inc := single_le_sum (f:=fun n:ℕ=>(n+1).factorization c) (fun _ _=>Nat.zero_le _)
    (mem_erase.mpr ⟨Ne.symm ne,ym⟩ : y∈S.erase x)
  have total := sum_erase_add S (fun n:ℕ=>(n+1).factorization c) xm
  omega

theorem terminal {p z D v S c} (src : Source p z D v S) (m : c∈(seed p).primeFactors) :
    c∈S ∧ ∀r∈S,¬c∣r+1 := by
  obtain ⟨cp,div,nz⟩ := Nat.mem_primeFactors.mp m
  have cm := prime_in_support src cp div
  refine ⟨cm,?_⟩
  intro r rm dvd
  have high := (src.ordinary c cm).1
  have row := ledger src (by omega : c≠2)
  rw [small_off src cm,if_pos cm] at row
  have seedCost := cp.factorization_pos_of_dvd nz div
  have shiftCost : 0<(r+1).factorization c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero r) dvd
  have inc := single_le_sum (f:=fun n:ℕ=>(n+1).factorization c) (fun _ _=>Nat.zero_le _) rm
  omega

def paid (D : ℕ) (S : Finset ℕ) := S.filter fun r=>∃c∈D.primeFactors,c∣r+1

theorem paid_count {p z D v S} (src : Source p z D v S) : (paid D S).card≤tokens D := by
  classical
  obtain ⟨_,small,bound⟩ := scalar_row src.row
  have one (c : ℕ) (mem : c∈D.primeFactors) : (∑r∈S,(r+1).factorization c)≤D.factorization c := by
    obtain ⟨c2,lim⟩ := small c mem
    have off : c∉S := fun cm=>(not_lt_of_ge lim) (src.ordinary c cm).1
    have row := ledger src c2
    rw [if_neg off,add_zero] at row
    omega
  calc
    _ = ∑r∈paid D S,1 := by simp
    _ ≤ ∑r∈paid D S,∑c∈D.primeFactors,(r+1).factorization c := by
      apply sum_le_sum
      intro r m
      obtain ⟨c,cm,dv⟩ := (mem_filter.mp m).2
      have cp := (Nat.mem_primeFactors.mp cm).1
      exact (cp.factorization_pos_of_dvd (n:=r+1) (Nat.succ_ne_zero r) dv).trans_le
        (single_le_sum (f:=fun c:ℕ=>(r+1).factorization c) (fun _ _=>Nat.zero_le _) cm)
    _ ≤ ∑r∈S,∑c∈D.primeFactors,(r+1).factorization c :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>Nat.zero_le _)
    _ = ∑c∈D.primeFactors,∑r∈S,(r+1).factorization c := sum_comm
    _ ≤ ∑c∈D.primeFactors,D.factorization c := sum_le_sum one
    _ ≤ _ := bound

end OMA.Q47SourceHeight

/- Count the actual pure Mersenne roots needed by distinct seed primes
below each cutoff. The charged roots spend factors of the scalar D. -/
namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity

def exponents (L : ℕ) := (range (L+1)).filter fun h=>13≤h ∧ h.Prime ∧ (2^h-1).Prime
def actualExponents (S : Finset ℕ) (L : ℕ) := (exponents L).filter fun h=>2^h-1∈S

private theorem leaf_count {L : ℕ} {W : Finset ℕ} (lp : 0<L) (pr : ∀r∈W,127<r ∧ r.Prime)
    (bound : ∀r∈W,r≤2^L) (Y : Finset ℕ) (ydef : ∀r,r∈Y ↔ r∈W ∧ ∃h:ℕ,r+1=2^h) :
    Y.card≤(actualExponents W L).card := by
  classical
  let h (r : ℕ) := if m:r∈Y then ((ydef r).mp m).2.choose else 0
  have form (r : ℕ) (m : r∈Y) : r+1=2^(h r) := by
    simpa only [h,dif_pos m] using ((ydef r).mp m).2.choose_spec
  apply card_le_card_of_injOn h
  · intro r m
    have rm := ((ydef r).mp m).1
    obtain ⟨lower,rp⟩ := pr r rm
    have f := form r m
    have eight : 8≤h r := by
      by_contra! le
      have x := Nat.pow_le_pow_right (by decide : 0<2) (show h r≤7 by omega)
      omega
    have top : h r≤L := by
      by_contra! small
      have x := Nat.pow_le_pow_right (by decide : 0<2) (show L+1≤h r by omega)
      rw [pow_succ] at x
      have lim := bound r rm
      have base := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤L by omega)
      omega
    have mer : (2^(h r)-1).Prime := by rw [←f,Nat.add_sub_cancel];exact rp
    have hp := (Nat.prime_of_pow_sub_one_prime (by omega : h r≠1) mer).2
    have thirteen : 13≤h r := by
      by_contra! tiny
      have check : ∀ i : Fin 13, 8 ≤ i.val → i.val.Prime → ¬(2^i.val-1).Prime := by decide +kernel
      exact check ⟨h r,tiny⟩ eight hp mer
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),thirteen,hp,mer⟩,?_⟩
    rwa [←f,Nat.add_sub_cancel]
  · intro r rm s sm same
    have re := form r rm
    have se := form s sm
    rw [same] at re
    omega

/-- All crossings of a binary cutoff require disjoint ordinary children or
an actual paid or Mersenne vertex. -/
theorem frontier_count {p z D v S L} {A : Finset ℕ} (src : Source p z D v S) (lp : 0<L)
    (active : ∀r∈A,r∈S ∧ r≤2^L) (boundary : ∀r∈A,∀b∈S,b≤2^L → ¬r∣b+1) :
    A.card≤tokens D+(actualExponents S L).card := by
  classical
  let V := S.filter fun r=>r≤2^L
  let X := paid D V
  let Y := V.filter fun r=>∃h:ℕ,r+1=2^h
  let C := V\(X∪Y)
  have vsub : V⊆S := filter_subset ..
  have asub : A⊆V := fun _ m=>mem_filter.mpr (active _ m)
  have covered : X∪Y⊆V := union_subset (filter_subset ..) (filter_subset ..)
  have child (r : ℕ) (rm : r∈C) : ∃c∈V\A,c∣r+1 := by
    have vm := (mem_sdiff.mp rm).1
    have sm := vsub vm
    have sep := (mem_sdiff.mp rm).2
    have no (h : ∃c∈D.primeFactors,c∣r+1) : False := sep (mem_union_left Y (mem_filter.mpr ⟨vm,h⟩))
    obtain ⟨j,b,odd,fact⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
    change r+1=2^j*b at fact
    have bn : b≠1 := by
      rintro rfl
      exact sep (mem_union_right X (mem_filter.mpr ⟨vm,j,by simpa using fact⟩))
    obtain ⟨c,cp,cb⟩ := Nat.exists_prime_and_dvd bn
    have c2 : c≠2 := by rintro rfl;obtain ⟨i,iv⟩ := odd;omega
    have dv : c∣r+1 := cb.trans (fact ▸ dvd_mul_left b _)
    have dn : D≠0 := by have row := src.row;simp only [mem_insert,mem_singleton] at row;omega
    have cd : ¬c∣D := fun div=>no ⟨c,Nat.mem_primeFactors.mpr ⟨cp,div,dn⟩,dv⟩
    have cm := supported src sm cp c2 cd dv
    obtain ⟨rl,rp⟩ := src.ordinary r sm
    have small := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le cp c2 rp (by omega) dv
    have pos := cp.two_le
    have top : r≤2^L := (mem_filter.mp vm).2
    have cv : c∈V := mem_filter.mpr ⟨cm,by omega⟩
    have nc : c∉A := fun m=>boundary c m r sm top dv
    exact ⟨c,mem_sdiff.mpr ⟨cv,nc⟩,dv⟩
  let f (r : ℕ) := if m:r∈C then (child r m).choose else 0
  have pick (r : ℕ) (m : r∈C) : f r∈V\A ∧ f r∣r+1 := by
    simpa only [f,dif_pos m] using (child r m).choose_spec
  have inject : C.card≤(V\A).card := by
    apply card_le_card_of_injOn f (fun r m=>(pick r m).1)
    intro r rm s sm same
    have v := (pick s sm).2
    rw [←same] at v
    exact unique src (vsub (mem_sdiff.mp (pick r rm).1).1) (vsub (mem_sdiff.mp rm).1)
      (vsub (mem_sdiff.mp sm).1) (pick r rm).2 v
  change (V\(X∪Y)).card≤(V\A).card at inject
  rw [card_sdiff_of_subset covered,card_sdiff_of_subset asub] at inject
  have a := card_le_card asub
  have b := card_le_card covered
  have cost : X.card≤tokens D := (card_le_card (show X⊆paid D S from
    fun r m=>mem_filter.mpr ⟨vsub (mem_filter.mp m).1,(mem_filter.mp m).2⟩)).trans (paid_count src)
  have bound : ∀r∈V,r≤2^L := fun _ m=>(mem_filter.mp m).2
  have root := leaf_count lp (fun r m=>src.ordinary r (vsub m)) bound Y (fun _=>mem_filter)
  have includeRoots : actualExponents V L⊆actualExponents S L := fun h m=>
    mem_filter.mpr ⟨(mem_filter.mp m).1,vsub (mem_filter.mp m).2⟩
  have leaves := root.trans (card_le_card includeRoots)
  have sum := card_union_le X Y
  omega

theorem small_seed_count {p z D v S L} (src : Source p z D v S) (lp : 0<L) :
    ((seed p).primeFactors.filter (fun r=>r≤2^L)).card ≤ tokens D+(actualExponents S L).card := by
  apply frontier_count src lp
  · intro r m
    exact ⟨(terminal src (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
  · intro r m b bm _
    exact (terminal src (mem_filter.mp m).1).2 b bm

theorem index_bound {p z D v S L} (src : Source p z D v S) (lp : 0<L)
    (cap : ∀r∈(seed p).primeFactors,r≤2^L) :
    8*p≤8+L*(tokens D+(actualExponents S L).card) := by
  have num := small_seed_count src lp
  rw [filter_eq_self.mpr cap] at num
  have prod := Nat.prod_primeFactors_of_squarefree (seed_squarefree src)
  have all : (∏r∈(seed p).primeFactors,r)≤∏_∈(seed p).primeFactors,2^L := prod_le_prod' cap
  rw [prod,prod_const,←pow_mul] at all
  have kn := (seed_squarefree src).ne_zero
  have scaled := Nat.mul_le_mul_left 257 all
  have room : 257*(2:ℕ)^(L*(seed p).primeFactors.card)<512*2^(L*(seed p).primeFactors.card) :=
    Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
  have eq := seed_exact (src.prime.odd_of_ne_two (by have := src.large;omega))
  rw [eq] at scaled
  have next := scaled.trans_lt room
  rw [show (512:ℕ)=2^9 by decide,←pow_add] at next
  have sl : 2^(8*p)<(2:ℕ)^(9+L*(seed p).primeFactors.card) := by omega
  have degree := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp sl
  have compare := Nat.mul_le_mul_left L num
  omega

end OMA.Q47SourceHeight

/- A large actual seed divisor, uniform in the three scalar rows. -/
namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity

private theorem token_limit (D : ℕ) : tokens D≤8 := by unfold tokens;split <;> decide

theorem exponent_count (L : ℕ) : (exponents L).card≤L/2-5 := by
  classical
  calc
    _ ≤ (range (L/2-5)).card := by
      apply card_le_card_of_injOn (fun h:ℕ=>h/2-6)
      · intro h m
        obtain ⟨bound,lo,_⟩ := mem_filter.mp m
        have top := mem_range.mp bound
        exact mem_range.mpr (show h/2-6<L/2-5 by omega)
      · intro h hm t tm same
        obtain ⟨_,lh,hp,_⟩ := mem_filter.mp hm
        obtain ⟨_,lt,tp,_⟩ := mem_filter.mp tm
        obtain ⟨j,jv⟩ := hp.odd_of_ne_two (by omega)
        obtain ⟨i,iv⟩ := tp.odd_of_ne_two (by omega)
        change h/2-6=t/2-6 at same
        omega
    _ = _ := card_range _

theorem four_to_34 : (exponents 34).card≤4 := by
  have sub : exponents 34⊆({13,17,19,31}:Finset ℕ) := by
    intro h mem
    obtain ⟨top,lo,hp,mer⟩ := mem_filter.mp mem
    have full : ∀i:Fin 35, 13 ≤ i.val → i.val.Prime → i.val∈({13,17,19,31}:Finset ℕ) ∨
        (47∣2^i.val-1 ∧ 47<2^i.val-1) ∨ (233∣2^i.val-1 ∧ 233<2^i.val-1) := by decide +kernel
    rcases full ⟨h,mem_range.mp top⟩ lo hp with already|⟨dv,lt⟩|⟨dv,lt⟩
    · exact already
    · change 47<2^h-1 at lt
      rcases (Nat.dvd_prime mer).mp dv with bad|bad <;> omega
    · change 233<2^h-1 at lt
      rcases (Nat.dvd_prime mer).mp dv with bad|bad <;> omega
  exact (card_le_card sub).trans (by decide)

theorem large_of_budget {p z D v S L} (src : Source p z D v S) (lp : 0<L)
    (small : 8+L*(tokens D+(exponents L).card)<8*p) :
    ∃r∈S,r.Prime ∧ r∣seed p ∧ 2^L<r ∧ ∀s∈S,¬r∣s+1 := by
  by_contra! missing
  have cap (r : ℕ) (m : r∈(seed p).primeFactors) : r≤2^L := by
    have parts := Nat.mem_primeFactors.mp m
    have on := terminal src m
    by_contra! big
    obtain ⟨s,sm,edge⟩ := missing r on.1 parts.1 parts.2.1 big
    exact on.2 s sm edge
  have act : (actualExponents S L).card≤(exponents L).card := card_le_card (filter_subset ..)
  exact small.not_ge ((index_bound src lp cap).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left L (Nat.add_le_add_left act (tokens D))) 8))

theorem seed_magnitude {p z D v S} (src : Source p z D v S) :
    ∃r∈S,r.Prime ∧ r∣seed p ∧ 32*p∣r-1 ∧ 2^(max 34 (4*p.sqrt-3))<r ∧ ∀s∈S,¬r∣s+1 := by
  let s := p.sqrt
  let L := 4*s-3
  have hi := src.large
  have s7 : 7 ≤ s := (Nat.le_sqrt).mpr (by omega : 7*7≤p)
  have lr : L+3=4*s := by dsimp only [L];omega
  have floor : s*s≤p := Nat.sqrt_le p
  have cost := token_limit D
  have bound : 8+(max 34 L)*(tokens D+(exponents (max 34 L)).card)<8*p := by
    by_cases short:L≤34
    · rw [max_eq_left short]
      have four := four_to_34
      omega
    · rw [max_eq_right (by omega : 34≤L)]
      have ct := exponent_count L
      have used : tokens D+(exponents L).card≤2*s+1 := by omega
      have x := Nat.mul_le_mul_left L used
      have scaled := congrArg (fun n:ℕ=>n*(2*s+1)) lr
      change (L+3)*(2*s+1)=(4*s)*(2*s+1) at scaled
      nlinarith only [x,scaled,floor,s7]
  obtain ⟨r,rm,rp,rd,big,endpt⟩ := large_of_budget src (by omega : 0 < max 34 L) bound
  have lower : 2^34≤(2:ℕ)^(max 34 L) := Nat.pow_le_pow_right (by decide : 0<2) (le_max_left ..)
  have not257 : r≠257 := by omega
  exact ⟨r,rm,rp,rd,(src.order r rp rd).resolve_left not257,big,endpt⟩

end OMA.Q47SourceHeight

/- Distinct actual Mersenne shifts also spend distinct parts of the total
binary valuation. Each unused odd scalar charge saves at most one root. -/
namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity

theorem dyadic_budget {p z D v S} (src : Source p z D v S) :
    z+(∑r∈S,(r+1).factorization 2)=8*p+1 := by
  have kn := (seed_squarefree src).ne_zero
  have row := src.row
  have evenD : ¬2∣D := by
    simp only [mem_insert,mem_singleton] at row
    rcases row with rfl|rfl|rfl <;> decide
  have dn : D≠0 := by rintro rfl;exact evenD (dvd_zero _)
  have no2 : ¬2∣∏r∈S,r := by
    intro d
    obtain ⟨r,m,x⟩ := Nat.prime_two.prime.exists_mem_finset_dvd d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (src.ordinary r m).2).mp x
    have hi := (src.ordinary r m).1
    omega
  have noK : ¬2∣seed p := fun d=>no2 (d.trans (seed_dvd_support src))
  have den : (∏r∈S,r)≠0 := (prod_pos (fun r m=>(src.ordinary r m).2.pos)).ne'
  have num : (∏r∈S,(r+1))≠0 := (prod_pos (fun r _=>Nat.succ_pos r)).ne'
  have f := congrArg Nat.factorization src.balance
  rw [Nat.factorization_mul (a:=seed p*2^z) (mul_ne_zero kn (by positivity)) num,
    Nat.factorization_mul (a:=seed p) kn (by positivity),
    Nat.factorization_mul (a:=2^(8*p+1)*D) (mul_ne_zero (by positivity) dn) den,
    Nat.factorization_mul (a:=2^(8*p+1)) (by positivity) dn,
    Nat.prime_two.factorization_pow,Nat.prime_two.factorization_pow,
    Nat.factorization_prod (g:=fun r:ℕ=>r+1) (fun r _=>Nat.succ_ne_zero r)] at f
  have val := congrArg (fun F:ℕ→₀ℕ=>F 2) f
  simpa [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    Nat.factorization_eq_zero_of_not_dvd evenD,Nat.factorization_eq_zero_of_not_dvd no2,
    Nat.factorization_eq_zero_of_not_dvd noK] using val

private theorem separated {J : Finset ℕ} {L : ℕ} (low : ∀x∈J,L≤x ∧ Odd x) :
    J.card*(J.card+L)≤(∑x∈J,x)+J.card := by
  classical
  refine (Finset.strongInductionOn (p:=fun S : Finset ℕ => ∀n:ℕ,(∀x∈S,n≤x ∧ Odd x) →
    S.card*(S.card+n)≤(∑x∈S,x)+S.card) J ?_) L low
  intro S ih L low
  by_cases ne : S.Nonempty
  · let x := S.min' ne
    have m : x∈S := min'_mem _ _
    have bound := (low x m).1
    have next : ∀y∈S.erase x,L+2≤y ∧ Odd y := by
      intro y my
      obtain ⟨ny,ym⟩ := mem_erase.mp my
      have ylo : x≤y := min'_le S y ym
      have oy := (low y ym).2
      have ox := (low x m).2
      refine ⟨?_,oy⟩
      obtain ⟨u,hu⟩ := ox
      obtain ⟨v,hv⟩ := oy
      omega
    have estimate := ih (S.erase x) (erase_ssubset m) (L+2) next
    have card := card_erase_add_one m
    have sum := sum_erase_add S (fun t:ℕ=>t) m
    rw [←card,←sum]
    calc
      ((S.erase x).card+1)*((S.erase x).card+1+L) =
          (S.erase x).card*((S.erase x).card+(L+2))+(L+1) := by ring
      _ ≤ ((∑y∈S.erase x,y)+(S.erase x).card)+(x+1) :=
        Nat.add_le_add estimate (Nat.succ_le_succ bound)
      _ = _ := by ring
  · have empty := not_nonempty_iff_eq_empty.mp ne
    simp [empty]

theorem actual_cost {p z D v S L} (src : Source p z D v S) :
    (actualExponents S L).card*((actualExponents S L).card+12) ≤ 8*p+1-z := by
  classical
  let J := actualExponents S L
  let M := fun h:ℕ=>2^h-1
  have one (h : ℕ) (m : h∈J) : 13≤h ∧ Odd h ∧ M h∈S := by
    obtain ⟨ex,inside⟩ := mem_filter.mp m
    obtain ⟨_,lo,hp,_⟩ := mem_filter.mp ex
    exact ⟨lo,hp.odd_of_ne_two (by omega),inside⟩
  have inject : Set.InjOn M J := by
    intro h _ t _ same
    have a := Nat.two_pow_pos h
    have b := Nat.two_pow_pos t
    change 2^h-1=2^t-1 at same
    exact Nat.pow_right_injective (by decide : 2≤2) (show 2^h=2^t by omega)
  have sub : J.image M⊆S := by
    intro r rm
    obtain ⟨h,hm,rfl⟩ := mem_image.mp rm
    exact (one h hm).2.2
  have eq : (∑h∈J,h)=(∑r∈J.image M,(r+1).factorization 2) := by
    rw [sum_image (fun h hm t tm z=>inject hm tm z)]
    apply sum_congr rfl
    intro h m
    have pow : M h+1=2^h := by dsimp only [M];have := Nat.two_pow_pos h;omega
    rw [pow,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  have price := separated (L:=13) (J:=J) (fun h m=>⟨(one h m).1,(one h m).2.1⟩)
  have lower : J.card*(J.card+12)≤∑h∈J,h := by nlinarith only [price]
  have bound := sum_le_sum_of_subset_of_nonneg (f:=fun r:ℕ=>(r+1).factorization 2) sub (fun _ _ _=>Nat.zero_le _)
  rw [eq] at lower
  have total := dyadic_budget src
  change J.card*(J.card+12)≤_
  omega

theorem seed_factor_budget {p z D v S} (src : Source p z D v S) :
    let n := (seed p).primeFactors.card - tokens D
    n*(n+12)≤8*p+1-z := by
  let L := 8*p
  have pi := src.large
  have positive : 0<L := by dsimp [L];omega
  have eq := seed_exact (src.prime.odd_of_ne_two (by omega))
  have nz := (seed_squarefree src).ne_zero
  have cap : ∀r∈(seed p).primeFactors,r≤2^L := by
    intro r mem
    have val := (Nat.mem_primeFactors.mp mem).2.1
    have left := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) val
    change r≤2^(8*p)
    omega
  have cnt := small_seed_count src positive
  rw [filter_eq_self.mpr cap] at cnt
  have d : (seed p).primeFactors.card-tokens D≤(actualExponents S L).card := by omega
  exact (Nat.mul_le_mul d (Nat.add_le_add_right d 12)).trans (actual_cost src)

end OMA.Q47SourceHeight

/- Disjoint actual paths from different Fermat-type seed divisors back to
charged vertices or Mersenne primes in the original S. -/
namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity




end OMA.Q47SourceHeight

/- The first physical vertex of H3 is small. The eight paid vertices
and the separated Mersenne roots bound the mass of the entire forest. -/
namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def B (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)
def mass (S : Finset ℕ) : ℚ := ∏r∈S,(1+1/(r:ℚ))

/-- Distinct odd Mersenne exponents force quadrupling of successive root heights. -/
theorem fourth_tail : ∀n:ℕ,∀(S:Finset ℕ)(a:ℕ),S.card=n → 4≤a → (∀p∈S,a≤p) →
    (∀p∈S,∀q∈S,p<q → 4*p+3≤q) → (∏p∈S,B p)≤(3*(a:ℚ)+3)/(3*(a:ℚ)-5) := by
  intro n
  induction n with
  | zero =>
    intro S a sz low _ _
    have four : (4:ℚ)≤a := by exact_mod_cast low
    rw [card_eq_zero.mp sz,prod_empty,le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro S a sz low large gap
    have ne : S.Nonempty := card_pos.mp (by omega)
    let p := S.min' ne
    have pm : p∈S := min'_mem _ _
    have leq : a≤p := large p pm
    have next := ih (S.erase p) (4*p+3) (by rw [card_erase_of_mem pm,sz];rfl) (by omega)
      (fun q m=>gap p pm q (mem_of_mem_erase m) (lt_of_le_of_ne (min'_le S q (mem_of_mem_erase m)) (ne_of_mem_erase m).symm))
      (fun x m y w=>gap x (mem_of_mem_erase m) y (mem_of_mem_erase w))
    have ar : (4:ℚ)≤a := by exact_mod_cast low
    have pq : (a:ℚ)≤p := by exact_mod_cast leq
    have bp : 0≤B p := div_nonneg (by linarith) (by linarith)
    rw [←mul_prod_erase S B pm]
    calc
      _ ≤ B p*((3*((4*p+3:ℕ):ℚ)+3)/(3*((4*p+3:ℕ):ℚ)-5)) := mul_le_mul_of_nonneg_left next bp
      _ ≤ (3*(p:ℚ)+3)/(3*(p:ℚ)-5) := by
        unfold B
        push_cast
        rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private theorem pure_exp {r : ℕ} (high : 127<r) (rp : r.Prime) {h : ℕ} (eq : r+1=2^h) :
    13≤h ∧ Odd h := by
  have eight : 8≤h := by
    by_contra! less
    have u := Nat.pow_le_pow_right (by decide : 0<2) (show h≤7 by omega)
    omega
  have mp : (2^h-1).Prime := by rw [←eq,Nat.add_sub_cancel];exact rp
  have hp := (Nat.prime_of_pow_sub_one_prime (by omega : h≠1) mp).2
  have floor : 13≤h := by
    by_contra! bad
    have check : ∀ i : Fin 13, 8 ≤ i.val → i.val.Prime → ¬(2^i.val-1).Prime := by decide +kernel
    exact check ⟨h,bad⟩ eight hp mp
  exact ⟨floor,hp.odd_of_ne_two (by omega)⟩

private theorem forest_mass {p z D v S} (src : Source p z D v S) (large : ∀r∈S,2700≤r) :
    mass S≤((2701:ℚ)/2699)^8*((3*8191+3)/(3*8191-5)) := by
  classical
  let g (r : ℕ) := if m:∃c∈S,c∣r+1 then m.choose else 0
  let R := S.filter fun r=>g r∉S
  let X := R.filter fun r=>r∈paid D S
  let Y := R\X
  have nozero : 0∉S := fun m=>by have := (src.ordinary 0 m).1;omega
  have edge {r : ℕ} (gm : g r∈S) : g r∣r+1 := by
    by_cases witness : ∃c∈S,c∣r+1
    · simpa only [g,dif_pos witness] using witness.choose_spec.2
    · exact (nozero (by simpa only [g,dif_neg witness] using gm)).elim
  have cs (r : ℕ) (rm : r∈S) (cm : g r∈S) : 2*g r≤r+1 := by
    obtain ⟨hc,cp⟩ := src.ordinary _ cm
    obtain ⟨hr,rp⟩ := src.ordinary _ rm
    exact two_mul_le cp (by omega) rp (by omega) (edge cm)
  have cap : mass S≤∏r∈R,B r := by
    apply path_bound g B S.card S rfl (fun r m=>(src.ordinary r m).2.pos)
    · intro r m v
      have := cs r m v
      have := (src.ordinary _ v).1
      omega
    · intro x xm y ym vm same
      have ym' : g y∈S := same ▸ vm
      exact unique src vm xm ym (edge vm) (same ▸ edge ym')
    · intro r m
      exact one_add_le_B (src.ordinary r m).2.two_le
    · intro r m v
      exact B_step (src.ordinary _ v).2.two_le (cs r m v)
  have xsub : X⊆R := filter_subset ..
  have rs : R⊆S := filter_subset ..
  have ys : Y⊆R := sdiff_subset
  have pure (r : ℕ) (rm : r∈Y) : ∃h:ℕ,r+1=2^h := by
    have rr := ys rm
    have sm := rs rr
    obtain ⟨h,b,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
    change r+1=2^h*b at shape
    by_cases one:b=1
    · exact ⟨h,by simpa only [one,mul_one] using shape⟩
    obtain ⟨c,cp,cd⟩ := Nat.exists_prime_and_dvd one
    have c2 : c≠2 := by rintro rfl;obtain ⟨u,eq⟩ := odd;omega
    have dv : c∣r+1 := cd.trans (shape ▸ dvd_mul_left b _)
    have uncharged : ¬c∣D := by
      intro paidHere
      have dn : D≠0 := by have row := src.row;simp only [mem_insert,mem_singleton] at row;omega
      exact (mem_sdiff.mp rm).2 (mem_filter.mpr ⟨rr,mem_filter.mpr ⟨sm,c,Nat.mem_primeFactors.mpr ⟨cp,paidHere,dn⟩,dv⟩⟩)
    have cm := supported src sm cp c2 uncharged dv
    have yes : ∃c∈S,c∣r+1 := ⟨c,cm,dv⟩
    have gm : g r∈S := by simpa only [g,dif_pos yes] using yes.choose_spec.1
    exact ((mem_filter.mp rr).2 gm).elim
  have start (r : ℕ) (rm : r∈Y) : 8191≤r := by
    obtain ⟨h,eq⟩ := pure r rm
    have a := src.ordinary r (rs (ys rm))
    have floor := (pure_exp a.1 a.2 eq).1
    have low := Nat.pow_le_pow_right (by decide : 0<2) floor
    omega
  have gap (r : ℕ) (rm : r∈Y) (q : ℕ) (qm : q∈Y) (less : r<q) : 4*r+3≤q := by
    obtain ⟨i,fe⟩ := pure r rm
    obtain ⟨j,se⟩ := pure q qm
    have ip := src.ordinary r (rs (ys rm))
    have jp := src.ordinary q (rs (ys qm))
    have ij : i<j := by
      by_contra! ha
      have le := Nat.pow_le_pow_right (by decide : 0<2) ha
      omega
    obtain ⟨u,ue⟩ := (pure_exp ip.1 ip.2 fe).2
    obtain ⟨v,ve⟩ := (pure_exp jp.1 jp.2 se).2
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show i+2≤j by omega)
    rw [pow_add,show (2:ℕ)^2=4 by decide,←fe,←se] at le
    omega
  have pureCap := fourth_tail Y.card Y 8191 rfl (by decide) start gap
  have paidCap : (∏r∈X,B r) ≤ ((2701:ℚ)/2699)^8 := by
    have ub (r : ℕ) (m : r∈X) : B r≤(2701:ℚ)/2699 := by
      convert B_anti (by decide : 2≤2700) (large r (rs (xsub m))) using 1 <;> norm_num [B]
    have good (r : ℕ) (m : r∈X) : 0≤B r := by
      have floor := large r (rs (xsub m))
      have pos : (2700:ℚ)≤r := by exact_mod_cast floor
      exact div_nonneg (by linarith) (by linarith)
    have pp := Finset.prod_le_prod good ub
    rw [prod_const] at pp
    have num : X.card≤tokens D := (card_le_card (show X⊆paid D S from fun _ m=>(mem_filter.mp m).2)).trans (paid_count src)
    have tk : tokens D≤8 := by unfold tokens;split <;> decide
    exact pp.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2701/2699) (num.trans tk))
  have nonneg : 0≤∏r∈X,B r := by
    apply prod_nonneg
    intro r m
    have hl := large r (rs (xsub m))
    have hr : (2700:ℚ)≤r := by exact_mod_cast hl
    exact div_nonneg (by linarith) (by linarith)
  have parts := mul_le_mul pureCap paidCap nonneg (by norm_num)
  rw [←prod_sdiff xsub] at cap
  change mass S≤(∏r∈Y,B r)*(∏r∈X,B r) at cap
  rw [mul_comm (((2701:ℚ)/2699)^8)]
  exact cap.trans parts

private theorem mass_lower {p S} (src : Source p 40 2152976517 4 S) : (10064:ℚ)/10000 < mass S := by
  have den : 0<∏r∈S,(r:ℚ) := prod_pos (fun r m=>by exact_mod_cast (src.ordinary r m).2.pos)
  have combine : mass S*(∏r∈S,(r:ℚ))=∏r∈S,((r:ℚ)+1) := by
    rw [mass,←prod_mul_distrib]
    apply prod_congr rfl
    intro r m
    have pos : (0:ℚ)<r := by exact_mod_cast (src.ordinary r m).2.pos
    field_simp
  have rat : (seed p:ℚ)*2^40*(∏r∈S,((r:ℚ)+1))=(2:ℚ)^(8*p+1)*2152976517*(∏r∈S,(r:ℚ)) := by
    have val := congrArg (fun n:ℕ=>(n:ℚ)) src.balance
    push_cast at val
    exact val
  have scaled : (seed p:ℚ)*2^40*mass S=(2:ℚ)^(8*p+1)*2152976517 := by
    apply mul_right_cancel₀ den.ne'
    rw [mul_assoc,combine]
    exact rat
  have pp := src.large
  have exactSeed : (257:ℚ)*(seed p:ℚ)=(2:ℚ)^(8*p)+1 := by exact_mod_cast seed_exact (src.prime.odd_of_ne_two (by omega))
  let T : ℚ := 2^(8*p)
  have eq : (T+1)*2^40*mass S=257*T*(2*2152976517) := by
    calc
      _ = 257*((seed p:ℚ)*2^40*mass S) := by dsimp only [T];rw [←exactSeed];ring
      _ = _ := by rw [scaled,pow_succ];dsimp only [T];ring
  have tl : 16384≤T := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 14≤8*p by omega)
  by_contra! short
  have up := mul_le_mul_of_nonneg_left short (show 0≤(T+1)*2^40 by positivity)
  rw [eq] at up
  nlinarith only [up,tl]

/-- Every odd prime factor of the first shift must come from the fixed scalar. -/
theorem first_smooth {p z D v S m} (src : Source p z D v S) (mm : m∈S) (first : ∀r∈S,m≤r) :
    ∃h b:ℕ,Odd b ∧ b∣D ∧ m+1=2^h*b := by
  obtain ⟨h,b,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero m)
  change m+1=2^h*b at shape
  have dvs : b∣m+1 := shape ▸ dvd_mul_left b _
  have all := (dvs.trans (dvd_prod_of_mem (fun r:ℕ=>r+1) mm)).mul_left (seed p*2^z)
  rw [src.balance,mul_comm (2^(8*p+1)*D)] at all
  have native : b.Coprime (∏r∈S,r) := by
    apply Nat.coprime_of_dvd
    intro c cp cb cd
    obtain ⟨s,sm,dv⟩ := cp.prime.exists_mem_finset_dvd cd
    have ce := (Nat.prime_dvd_prime_iff_eq cp (src.ordinary s sm).2).mp dv
    subst c
    have lower := first s sm
    have sh := (src.ordinary s sm).1
    have mh := (src.ordinary m mm).1
    have two := two_mul_le (src.ordinary s sm).2 (by omega) (src.ordinary m mm).2 (by omega) (cb.trans dvs)
    omega
  have s := native.dvd_of_dvd_mul_left all
  have binary := (Nat.coprime_two_right.mpr odd).pow_right (8*p+1)
  exact ⟨h,b,odd,binary.dvd_of_dvd_mul_left s,shape⟩

def candidates : Finset ℕ := {191,281,383,431,487,563,647,751,761,863,1097,1151,1523,1951,2591}

private def pass (n : ℕ) : Bool :=
  decide (n≤127) || !decide (n+1∣2^12*2152976517) || !decide n.Prime || decide (n∈candidates)

private def checkPage (base : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => checkPage base n && pass (base+n)

private theorem page_at {base n i : ℕ} (ok : checkPage base n=true) (lower : base ≤ i)
    (upper : i < base+n) : pass i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have pair := Bool.and_eq_true_iff.mp ok
    by_cases endpt : i=base+n
    · exact endpt ▸ pair.2
    · exact ih pair.1 (by omega)

set_option maxRecDepth 10000 in
private theorem tables : ∀t:Fin 27,checkPage (t.val*100) 100=true := by
  intro t
  fin_cases t <;> decide +kernel

private theorem small_table : ∀i:Fin 2700,127 < i.val → i.val.Prime →
    i.val+1∣2^12*2152976517 → i.val∈candidates := by
  intro i low pr dv
  have below : i.val<2700 := i.isLt
  have ok := tables ⟨i.val/100,by omega⟩
  have atI := page_at ok (i:=i.val) (by dsimp;omega) (by dsimp;omega)
  norm_num only [Nat.reducePow,Nat.reduceMul] at dv
  simpa [pass,show ¬i.val≤127 by omega,pr,dv] using atI

/-- The smallest actual prime in H3 belongs to this fifteen-element set. -/
theorem first_minimum {p S} (src : Source p 40 2152976517 4 S) :
    ∃m∈S,m∈candidates ∧ ∀r∈S,m≤r := by
  have some : ∃r∈S,r<2700 := by
    by_contra! high
    have cap := forest_mass src high
    have low := mass_lower src
    have clash : ((2701:ℚ)/2699)^8*((3*8191+3)/(3*8191-5)) < 10064/10000 := by norm_num
    linarith
  obtain ⟨r,rm,rl⟩ := some
  let m := S.min' ⟨r,rm⟩
  have mm : m∈S := min'_mem .. 
  have first (q : ℕ) (qm : q∈S) : m≤q := min'_le S q qm
  obtain ⟨h,b,odd,bd,shape⟩ := first_smooth src mm first
  have tiny := (first r rm).trans_lt rl
  have bp := odd.pos
  have ml := Nat.mul_le_mul_left (2^h) (show 1≤b from bp)
  have exponent : h≤12 := by
    by_contra! big
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (show 13≤h by omega)
    omega
  have div : m+1∣2^12*2152976517 := by rw [shape];exact Nat.mul_dvd_mul (pow_dvd_pow 2 exponent) bd
  have valid := src.ordinary m mm
  exact ⟨m,mm,small_table ⟨m,tiny⟩ valid.1 valid.2 div,first⟩

end OMA.Q47SourceHeight

/- Prime-counting estimates for the size of actual terminal primes in all three Q47 rows. -/
namespace OMA.Q47SourceHeight
open Finset Filter Q47TerminalParity




end OMA.Q47SourceHeight

namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity

/-- The large terminal, binary budget and exact first-minimum alternatives
hold directly for the hypotheses of the registered 61,73,127 case. -/
theorem original_h3 {p : ℕ} {S : Finset ℕ}
    (prime : p.Prime) (large : 53≤p)
    (order : ∀t : ℕ, t.Prime → t∣(2^(8*p)+1)/257 → t=257 ∨ 32*p∣t-1)
    (pr : ∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ))
    (balance : ((2^(8*p)+1)/257)*2^40*(∏r∈S,(r+1)) =
      2^(8*p+1)*2152976517*(∏r∈S,r))
    (_shift : ∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1)
    (budget : (∑r∈S,(r+1).factorization 3)=4)
    (_supplier : ∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,15493,18287,18541}:Finset ℕ))) :
    let K := (2^(8*p)+1)/257
    let n := K.primeFactors.card-8
    (∃r∈S,r.Prime ∧ r∣K ∧ 32*p∣r-1 ∧ 2^(max 34 (4*p.sqrt-3))<r ∧ ∀s∈S,¬r∣s+1) ∧
      n*(n+12)≤8*p-39 ∧
      (∃m∈S,m∈({191,281,383,431,487,563,647,751,761,863,1097,1151,1523,1951,2591}:Finset ℕ)
        ∧ ∀r∈S,m≤r) := by
  let src : Source p 40 2152976517 4 S :=
    ⟨prime,large,(by decide),order,fun r m=>⟨(pr r m).1,(pr r m).2.1⟩,balance,budget⟩
  refine ⟨seed_magnitude src,?_,first_minimum src⟩
  have limit := seed_factor_budget src
  have cost : tokens 2152976517=8 := by decide
  simpa only [cost,show 8*p+1-40=8*p-39 by omega,seed] using limit

end OMA.Q47SourceHeight

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro p S
  dsimp only
  rintro ⟨prime,floor,order,pr,bal,free,cost,supplier⟩
  obtain ⟨m,mem,catalog,low⟩ := (OMA.Q47SourceHeight.original_h3 prime floor order pr bal free cost supplier).2.2
  have ne : m≠487 := by
    rintro rfl
    exact OMA.FortySevenMin487.h3 p S prime floor pr bal free cost ⟨mem,low⟩
  have erase : ({191,281,383,431,487,563,647,751,761,863,1097,1151,1523,1951,2591}:Finset ℕ).erase 487=({191,281,383,431,563,647,751,761,863,1097,1151,1523,1951,2591}:Finset ℕ) := by decide
  exact ⟨m,mem,erase ▸ Finset.mem_erase.mpr ⟨ne,catalog⟩,low⟩
