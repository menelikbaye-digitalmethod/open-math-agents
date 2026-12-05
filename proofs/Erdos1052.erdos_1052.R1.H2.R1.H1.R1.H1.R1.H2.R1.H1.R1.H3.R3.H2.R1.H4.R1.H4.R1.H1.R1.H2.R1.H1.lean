import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-!
# No successor absorbs the entire ternary valuation

Credit: @TerryFYL. The exact balance forces the abundance of the residual
set to exceed 209/200. If 81 divides q+1, the valuation budget is exhausted
at q. After removing q, every remaining successor is coprime to 3; cancelling
243 in the balance leaves a fixed odd resource times q. A single rational
weight certificate bounds both the residual product and the extra factor at q.
The method of multiplicative weights and the large Mersenne tail follows
PR #80115 and its imported geometric bound. The new weight table, local
restrictions, valuation argument, and exceptional-prime estimate are specific
to this step. The kernel checks the finite inequalities.
-/

open Finset
open scoped BigOperators
namespace Successor81

def weight (table : ℕ → Option ℕ) (p : ℕ) : ℚ :=
  if p ≤ 2 then 1
  else if 10000 < p then (p : ℚ) / (p - 1)
  else max (10001 / 10000) (match table p with
    | some k => 1 + (k : ℚ) / 1000000000
    | none => 2 * (p : ℚ) / (p - 1))

def value (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

theorem weight_ge (t : ℕ → Option ℕ) (p : ℕ) : 1 ≤ weight t p := by
  unfold weight
  split_ifs with h h'
  · rfl
  · have hp : (2 : ℚ) < p := by exact_mod_cast (show 2 < p by omega)
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  · exact le_trans (by norm_num : (1:ℚ) ≤ 10001/10000) (le_max_left _ _)

theorem value_ge {w : ℕ → ℚ} (hw : ∀ p, 1 ≤ w p) (n : ℕ) : 1 ≤ value w n := by
  unfold value
  generalize n.primeFactorsList = L
  induction L with
  | nil => simp
  | cons p L h =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hw p) h

theorem value_mul (w : ℕ → ℚ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    value w (a*b) = value w a * value w b := by
  unfold value
  rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq, List.map_append, List.prod_append]

theorem value_prime (w : ℕ → ℚ) {q : ℕ} (hq : q.Prime) : value w q = w q := by
  simp [value, Nat.primeFactorsList_prime hq]

theorem value_dvd {w : ℕ → ℚ} (hw : ∀ p, 1 ≤ w p) {a b : ℕ}
    (hb : b ≠ 0) (h : a ∣ b) : value w a ≤ value w b := by
  obtain ⟨c, rfl⟩ := h
  rw [value_mul w (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  exact le_mul_of_one_le_right (by linarith [value_ge hw a]) (value_ge hw c)

theorem value_prod (w : ℕ → ℚ) (T : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p ∈ T, f p ≠ 0) :
    value w (∏ p ∈ T, f p) = ∏ p ∈ T, value w (f p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [value]
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, value_mul]
    · rw [ih (fun q hq => hf q (mem_insert_of_mem hq))]
    · exact hf p (mem_insert_self p T)
    · exact Finset.prod_ne_zero_iff.mpr (fun q hq => hf q (mem_insert_of_mem hq))

theorem value_two_pow (t : ℕ → Option ℕ) (k : ℕ) : value (weight t) (2^k) = 1 := by
  induction k with
  | zero => simp [value]
  | succ k h => rw [pow_succ, value_mul _ (by positivity) (by decide), h,
      value_prime _ Nat.prime_two]; norm_num [weight]

theorem large_factor (t : ℕ → Option ℕ) {p q : ℕ} (hp : 20000 < p)
    (hq : q.Prime) (ho : q ≠ 2) (hd : q ∣ p+1) (hpOdd : Odd p) :
    ((p:ℚ)+1)/(p-1) ≤ value (weight t) (p+1) := by
  have hq2 : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm ho)
  have hc : 2*q ≤ p+1 := by
    have h2 : 2 ∣ p+1 := by obtain ⟨k,h⟩ := hpOdd; exact ⟨k+1,by omega⟩
    have co : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm ho)
    exact Nat.le_of_dvd (by omega) (co.mul_dvd_of_dvd_of_dvd h2 hd)
  have hpR : (20001:ℚ) ≤ p := by exact_mod_cast (show 20001 ≤ p by omega)
  have hqR : (2:ℚ) < q := by exact_mod_cast hq2
  have hcR : 2*(q:ℚ) ≤ p+1 := by exact_mod_cast hc
  have hdiv := value_dvd (weight_ge t) (by omega : p+1 ≠ 0) hd
  rw [value_prime _ hq] at hdiv
  apply le_trans _ hdiv
  unfold weight
  rw [if_neg (by omega : ¬q≤2)]
  split_ifs with h
  · apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  · apply le_trans _ (le_max_left _ _)
    apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
    linarith

def fee (fs : List (ℕ × ℕ)) (p : ℕ) : ℚ :=
  1 + (((fs.lookup p).getD 0 : ℕ) : ℚ) / 10000000

def feeMass (fs : List (ℕ × ℕ)) : ℚ :=
  ∏ p ∈ (fs.map Prod.fst).toFinset, fee fs p

theorem fee_ge (fs : List (ℕ × ℕ)) (p : ℕ) : 1 ≤ fee fs p := by
  unfold fee
  exact le_add_of_nonneg_right (by positivity)

theorem fee_prod (fs : List (ℕ × ℕ)) (T : Finset ℕ) :
    ∏ p ∈ T, fee fs p ≤ feeMass fs := by
  classical
  let U := (fs.map Prod.fst).toFinset
  have h : ∏ p ∈ T ∩ U, fee fs p = ∏ p ∈ T, fee fs p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hn
    have hu : p ∉ U := fun he => hn (mem_inter.mpr ⟨hp,he⟩)
    have hnone : fs.lookup p = none := List.lookup_eq_none_iff.mpr (by
      intro v hv
      have hne : p ≠ v.1 := fun he => hu (by
        apply List.mem_toFinset.mpr
        exact List.mem_map.mpr ⟨v,hv,he.symm⟩)
      simpa using hne)
    simp [fee, hnone]
  rw [← h]
  apply Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
  · intro p _; exact le_trans zero_le_one (fee_ge fs p)
  · intro p _ _; exact fee_ge fs p

def localTest (t : ℕ → Option ℕ) (fs : List (ℕ × ℕ)) (deny : ℕ → Bool) (p : ℕ) : Prop :=
  p.Prime → deny p = false → ((p:ℚ)+1)/p * weight t p ≤ fee fs p * value (weight t) (p+1)

instance (t : ℕ → Option ℕ) (fs : List (ℕ × ℕ)) (deny : ℕ → Bool) (p : ℕ) :
    Decidable (localTest t fs deny p) := by unfold localTest; infer_instance

theorem abundance_bound {T : Finset ℕ} {C b : ℕ} (hC : 0 < C)
    (t : ℕ → Option ℕ) (fs : List (ℕ × ℕ)) (deny : ℕ → Bool)
    (localOK : ∀ p ≤ 20000, localTest t fs deny p)
    (hp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ deny p = false)
    (hd : (∏ p ∈ T, (p+1)) ∣ 2^b*C*(∏ p ∈ T,p)) :
    (∏ p ∈ T, (((p:ℚ)+1)/p)) ≤ feeMass fs * value (weight t) C * (20001/19997) := by
  classical
  let L := T.filter (fun p => 20000 < p ∧ ∃ k : ℕ, p+1 = 2^k)
  let tail := fun p : ℕ => if p ∈ L then ((p:ℚ)+1)/(p-1) else 1
  have inL {p : ℕ} (h : p ∈ L) := (Finset.mem_filter.mp h).2
  have hT : ∏ p ∈ T, tail p ≤ (20001/19997 : ℚ) := by
    have hEq : ∏ p ∈ L, tail p = ∏ p ∈ T, tail p :=
      Finset.prod_subset (Finset.filter_subset _ _) (fun p _ hn => by simp [tail,hn])
    rw [← hEq]
    calc
      _ = ∏ p ∈ L, (((p:ℚ)+1)/(p-1)) := Finset.prod_congr rfl (fun p h => by simp [tail,h])
      _ ≤ _ := by
        rw [show (20001/19997 : ℚ) = ((↑(20000:ℕ):ℚ)+1)/((↑(20000:ℕ):ℚ)-3) by norm_num]
        apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.tail_bound L.card L 20000 rfl (by decide)
        · intro p h; exact (inL h).1.le
        · intro p h q h' hpq
          obtain ⟨k,hk⟩ := (inL h).2
          obtain ⟨l,hl⟩ := (inL h').2
          have hkl : k < l := by
            by_contra! hbad
            have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
            omega
          have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ l by omega)
          rw [pow_succ] at hpow
          omega
  have point (p : ℕ) (h : p ∈ T) :
      (((p:ℚ)+1)/p) * weight t p ≤ (fee fs p * value (weight t) (p+1)) * tail p := by
    obtain ⟨hpr,h2,hallow⟩ := hp p h
    by_cases hsmall : p ≤ 20000
    · have hn : p ∉ L := fun h => (not_lt.mpr hsmall) (inL h).1
      simpa [tail,hn] using localOK p hsmall hpr hallow
    have hbig : 20000 < p := by omega
    have pos : (20000:ℚ) < p := by exact_mod_cast hbig
    have eq : (((p:ℚ)+1)/p) * weight t p = ((p:ℚ)+1)/(p-1) := by
      simp only [weight, if_neg (by omega : ¬p≤2), if_pos (by omega : 10000<p)]
      field_simp
    rw [eq]
    by_cases hm : p ∈ L
    · have hu := one_le_mul_of_one_le_of_one_le (fee_ge fs p) (value_ge (weight_ge t) (p+1))
      simpa [tail,hm] using le_mul_of_one_le_left (show 0 ≤ ((p:ℚ)+1)/(p-1) from
        div_nonneg (by linarith) (by linarith)) hu
    · have hfactor : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ p+1 := by
        by_contra! hnone
        exact hm (Finset.mem_filter.mpr ⟨h,hbig,
          OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime hnone⟩)
      obtain ⟨q,hq,ho,hqd⟩ := hfactor
      simp only [tail,if_neg hm,mul_one]
      exact (large_factor t hbig hq ho hqd (hpr.odd_of_ne_two h2)).trans
        (le_mul_of_one_le_left (by linarith [value_ge (weight_ge t) (p+1)]) (fee_ge fs p))
  have pp : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p h => (hp p h).1.pos)
  have sn : 0 < ∏ p ∈ T, (p+1) := Finset.prod_pos (by intros; omega)
  have vd := value_dvd (weight_ge t) (by positivity : 2^b*C*(∏ p ∈ T,p) ≠ 0) hd
  rw [value_mul _ (by positivity) pp.ne', value_mul _ (by positivity) hC.ne',
    value_two_pow, one_mul, value_prod, value_prod] at vd
  case hf => exact fun p h => (hp p h).1.ne_zero
  case hf => exact fun p _ => Nat.succ_ne_zero p
  have pw : (∏ p ∈ T, value (weight t) p) = ∏ p ∈ T, weight t p :=
    Finset.prod_congr rfl (fun p h => value_prime _ (hp p h).1)
  rw [pw] at vd
  have nonnegfee : 0 ≤ ∏ p ∈ T, fee fs p := Finset.prod_nonneg (fun p _ => (zero_le_one.trans (fee_ge _ _)))
  have nnval : 0 ≤ ∏ p ∈ T, value (weight t) (p+1) :=
    Finset.prod_nonneg (fun p _ => zero_le_one.trans (value_ge (weight_ge t) (p+1)))
  have cancelPos : 0 < ∏ p ∈ T, weight t p :=
    Finset.prod_pos (fun p _ => zero_lt_one.trans_le (weight_ge t p))
  have allprod := Finset.prod_le_prod (s:=T) (fun p h => show 0 ≤ (((p:ℚ)+1)/p)*weight t p from
    mul_nonneg (by positivity) (zero_le_one.trans (weight_ge t p))) point
  simp only [Finset.prod_mul_distrib] at allprod
  apply le_of_mul_le_mul_right _ cancelPos
  calc
    _ ≤ _ := allprod
    _ ≤ ((feeMass fs)*(value (weight t) C*(∏ p ∈ T, weight t p)))*(20001/19997) :=
      mul_le_mul (mul_le_mul (fee_prod fs T) vd nnval (nonnegfee.trans (fee_prod fs T)))
        hT (Finset.prod_nonneg (fun p _ => by
          dsimp [tail]; split_ifs with h
          · have hb : (20000:ℚ) < p := by exact_mod_cast (inL h).1
            exact div_nonneg (by linarith) (by linarith)
          · norm_num)) (by positivity [nonnegfee.trans (fee_prod fs T), value_ge (weight_ge t) C])
    _ = _ := by ring


def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139]

def pick (n : ℕ) : List ℕ → Option ℕ
  | [] => none
  | q :: qs => if n % q == 0 then some q else pick n qs

theorem pick_some {n q : ℕ} (qs : List ℕ) (h : pick n qs = some q) : q ∈ qs ∧ q ∣ n := by
  induction qs with
  | nil => simp [pick] at h
  | cons p ps ih =>
    simp only [pick] at h
    split at h
    · rename_i h
      simp_all [Nat.dvd_iff_mod_eq_zero]
    · obtain ⟨hm,hd⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm,hd⟩

theorem pick_none {n : ℕ} (qs : List ℕ) (h : pick n qs = none) : ∀ q ∈ qs, ¬ q ∣ n := by
  induction qs with
  | nil => simp
  | cons p ps ih =>
    simp only [pick] at h
    split at h
    · contradiction
    · rename_i hp
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hr
      · simpa [Nat.dvd_iff_mod_eq_zero] using hp
      · exact ih h q hr

theorem all_small_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by decide +kernel
theorem cover_small_prime : ∀ i : Fin 142, i.val.Prime → i.val ∈ smallPrimes := by decide +kernel

def fastValue (w : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k+1, n => if n < 2 then 1 else
      match pick n smallPrimes with
      | some q => w q * fastValue w k (n/q)
      | none => w n

theorem fastValue_le {w : ℕ → ℚ} (hw : ∀ q, 1 ≤ w q) (k n : ℕ) (hn : 0<n) (hb : n≤20001) :
    fastValue w k n ≤ value w n := by
  induction k generalizing n with
  | zero => exact value_ge hw n
  | succ k ih =>
    simp only [fastValue]
    split
    · exact value_ge hw n
    · rename_i h
      split
      next q he =>
        obtain ⟨hm,hd⟩ := pick_some _ he
        have hp := all_small_prime q hm
        have eq := Nat.mul_div_cancel' hd
        have pos : 0 < n/q := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
        calc
          _ ≤ w q * value w (n/q) := mul_le_mul_of_nonneg_left (ih _ pos ((Nat.div_le_self _ _).trans hb))
            (zero_le_one.trans (hw q))
          _ = value w (q*(n/q)) := by rw [value_mul _ hp.ne_zero pos.ne',value_prime _ hp]
          _ = _ := congrArg (value w) eq
      next he =>
        have hp : n.Prime := by
          by_contra hn'
          have hsq := Nat.minFac_sq_le_self hn hn'
          have lt : n.minFac < 142 := by
            by_contra! hh
            have := Nat.pow_le_pow_left hh 2
            omega
          exact pick_none _ he n.minFac (cover_small_prime ⟨_,lt⟩ (Nat.minFac_prime (by omega))) (Nat.minFac_dvd _)
        rw [value_prime _ hp]

def possiblePrime (p : ℕ) : Bool :=
  2 ≤ p && smallPrimes.all (fun q => p == q || p % q != 0)

theorem possible_of_prime {p : ℕ} (hp : p.Prime) : possiblePrime p = true := by
  simp only [possiblePrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  refine ⟨hp.two_le,?_⟩
  intro q hq
  by_cases h : p=q
  · exact Or.inl h
  · right
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (all_small_prime q hq) hp).mp (Nat.dvd_of_mod_eq_zero h0)
    exact h this.symm

def rawWeight (t : ℕ → Option ℕ) (p : ℕ) : ℕ × ℕ :=
  if p ≤ 2 then (1,1)
  else if 10000 < p then (p,p-1)
  else match t p with
    | none => (2*p,p-1)
    | some k => (1000000000 + max 100000 k,1000000000)

def ratOf (u : ℕ × ℕ) : ℚ := (u.1:ℚ)/u.2

theorem rawWeight_ok (t : ℕ → Option ℕ) (p : ℕ) :
    0 < (rawWeight t p).2 ∧ ratOf (rawWeight t p) = weight t p := by
  unfold rawWeight weight ratOf
  split_ifs with h s
  · norm_num
  · have hn : 1 ≤ p := by omega
    simp [Nat.cast_sub hn]
    omega
  · have hreal : (2:ℚ) < p := by exact_mod_cast (show 2 < p by omega)
    have hn : 1 ≤ p := by omega
    cases e : t p with
    | none =>
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hn,Nat.cast_one]
      refine ⟨by omega,?_⟩
      symm
      apply max_eq_right
      apply (div_le_div_iff₀ (by norm_num) (by linarith)).mpr
      linarith
    | some k =>
      change 0 < (1000000000:ℕ) ∧ (((1000000000 + max 100000 k : ℕ):ℚ) / 1000000000) = max (10001/10000) (1+(k:ℚ)/1000000000)
      refine ⟨by decide,?_⟩
      by_cases hk : 100000 ≤ k
      · have hr : (100000:ℚ) ≤ k := by exact_mod_cast hk
        rw [max_eq_right hk, max_eq_right (show (10001/10000:ℚ) ≤ 1+k/1000000000 by linarith)]
        push_cast
        ring
      · have hr : (k:ℚ) ≤ 100000 := by exact_mod_cast (show k ≤ 100000 by omega)
        rw [max_eq_left (by omega : k≤100000),max_eq_left (show 1+(k:ℚ)/1000000000 ≤ 10001/10000 by linarith)]
        norm_num

def rawValue (t : ℕ → Option ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,1)
  | k+1, n => if n < 2 then (1,1) else
      match pick n smallPrimes with
      | some q =>
        let x := rawWeight t q
        let y := rawValue t k (n/q)
        (x.1*y.1,x.2*y.2)
      | none => rawWeight t n

theorem rawValue_ok (t : ℕ → Option ℕ) (k n : ℕ) :
    0 < (rawValue t k n).2 ∧ ratOf (rawValue t k n) = fastValue (weight t) k n := by
  induction k generalizing n with
  | zero => norm_num [rawValue,fastValue,ratOf]
  | succ k ih =>
    simp only [rawValue, fastValue]
    split_ifs
    · norm_num [ratOf]
    · cases h : pick n smallPrimes with
      | none => exact rawWeight_ok t n
      | some q =>
        obtain ⟨pos,eq⟩ := rawWeight_ok t q
        obtain ⟨pos',eq'⟩ := ih (n/q)
        refine ⟨Nat.mul_pos pos pos',?_⟩
        change ratOf ((rawWeight t q).1*(rawValue t k (n/q)).1,(rawWeight t q).2*(rawValue t k (n/q)).2) = weight t q * fastValue (weight t) k (n/q)
        rw [←eq,←eq']
        simp [ratOf, Nat.cast_mul, div_mul_div_comm]

def numericCheck (t : ℕ → Option ℕ) (fs : List (ℕ × ℕ)) (deny : ℕ → Bool) (p : ℕ) : Bool :=
  !possiblePrime p || deny p ||
    let x := rawWeight t p
    let y := rawValue t 16 (p+1)
    let f := (fs.lookup p).getD 0
    Nat.ble ((p+1)*x.1*10000000*y.2) (p*x.2*(10000000+f)*y.1)

theorem numeric_sound {t fs deny p} (hp : p≤20000) (h : numericCheck t fs deny p = true) :
    localTest t fs deny p := by
  intro pr allow
  have hb : (p+1)*(rawWeight t p).1*10000000*(rawValue t 16 (p+1)).2 ≤
      p*(rawWeight t p).2*(10000000+(fs.lookup p).getD 0)*(rawValue t 16 (p+1)).1 := by
    simpa [numericCheck, possible_of_prime pr,allow,Nat.ble_eq] using h
  obtain ⟨wp,eq⟩ := rawWeight_ok t p
  obtain ⟨vp,eq'⟩ := rawValue_ok t 16 (p+1)
  have wp' : (0:ℚ) < (rawWeight t p).2 := by exact_mod_cast wp
  have vp' : (0:ℚ) < (rawValue t 16 (p+1)).2 := by exact_mod_cast vp
  have pp : (0:ℚ) < p := by exact_mod_cast pr.pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (fastValue_le (weight_ge t) 16 (p+1) (by omega) (by omega))
    (zero_le_one.trans (fee_ge _ _)))
  rw [←eq,←eq']
  simp only [ratOf, fee]
  field_simp
  exact_mod_cast hb


def table : ℕ → Option ℕ
  | 31 => some 17044726
  | 37 => some 13908509
  | 47 => some 1431691
  | 61 => some 640779
  | 73 => some 207043
  | 127 => some 100000
  | 257 => some 100000
  | 487 => some 100000
  | 647 => some 100000
  | 751 => some 100000
  | 991 => some 226164
  | 1951 => some 128156
  | 2267 => some 220604
  | 2293 => some 100000
  | 2591 => some 100000
  | 2753 => some 100000
  | 3967 => some 226068
  | 4211 => some 118751
  | 4513 => some 100000
  | 5021 => some 100000
  | 5507 => some 100000
  | 5827 => some 100000
  | 6007 => some 100000
  | 7127 => some 100000
  | 7451 => some 100000
  | 7687 => some 130107
  | 7873 => some 100000
  | 7927 => some 100000
  | 7933 => some 100000
  | 7937 => some 100000
  | 8191 => some 100000
  | 8423 => some 100000
  | 9067 => some 110302
  | 9343 => some 100000
  | 9397 => some 106428
  | _ => none

def fees : List (ℕ × ℕ) := [(61,1), (73,1), (127,79749), (487,15119), (751,1), (1951,1), (6007,1665), (7933,1), (8191,2221), (9067,1), (15583,284), (16381,221), (18133,1), (18793,1)]

def excluded (p : ℕ) : Bool := decide (p ≤ 47 ∨ p ∈ ({67,83,257,331,661}:Finset ℕ) ∨
  5 ∣ p+1 ∨ 19 ∣ p+1 ∨ 257 ∣ p+1)

def deny (p : ℕ) : Bool := excluded p || ((p+1)%3 == 0)

def stepOK (p : ℕ) := numericCheck table fees deny p

def scan (i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (if 6*(i+k)+1 ≤ 20000 then stepOK (6*(i+k)+1) else true) && scan i k

theorem scan_ok {i k : ℕ} (h : scan i k = true) :
    ∀ j < k, 6*(i+j)+1 ≤ 20000 → stepOK (6*(i+j)+1) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [scan,Bool.and_eq_true] at h
    intro j hj hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt|rfl
    · exact ih h.2 j hlt hb
    · simpa [hb] using h.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan0 : scan 0 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan1 : scan 250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan2 : scan 500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan3 : scan 750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan4 : scan 1000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan5 : scan 1250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan6 : scan 1500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan7 : scan 1750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan8 : scan 2000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan9 : scan 2250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan10 : scan 2500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan11 : scan 2750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan12 : scan 3000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan13 : scan 3250 250 = true := by decide +kernel


theorem localProof (p : ℕ) (hb : p ≤ 20000) : localTest table fees deny p := by
  intro hp allow
  have hden : excluded p = false ∧ (p+1)%3 ≠ 0 := by simpa [deny] using allow
  have hlarge : 47 < p := by
    have := hden.1
    simp only [excluded,decide_eq_false_iff_not,not_or] at this
    omega
  have h2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p%3 ≠ 0 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have rem3 : p%6%3 = p%3 := Nat.mod_mod_of_dvd _ (by decide)
  have rem2 : p%6%2 = p%2 := Nat.mod_mod_of_dvd _ (by decide)
  have nxt : (p+1)%3=(p%6+1)%3 := by omega
  have m6 : p%6=1 := by
    have hh : p%6<6 := Nat.mod_lt _ (by decide)
    have hn := hden.2
    interval_cases z : p%6 <;> omega
  have eq : 6*(p/6)+1 = p := by omega
  have blocks : ∀ b : Fin 14, scan (b.val*250) 250 = true := by
    intro b
    fin_cases b
    · exact scan0
    · exact scan1
    · exact scan2
    · exact scan3
    · exact scan4
    · exact scan5
    · exact scan6
    · exact scan7
    · exact scan8
    · exact scan9
    · exact scan10
    · exact scan11
    · exact scan12
    · exact scan13

  let v := p/6
  have bv : v/250<14 := by dsimp [v]; omega
  have he : v/250*250+v%250 = v := Nat.div_add_mod' v 250
  have he' : 6*(v/250*250+v%250)+1 = p := by rwa [he]
  have h := scan_ok (blocks ⟨_,bv⟩) (v%250) (by omega) (show 6*(v/250*250+v%250)+1 ≤ 20000 by omega)
  rw [he'] at h
  exact numeric_sound hb h hp allow

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exceptionalSmall : ∀ j : Fin 124,
    let q := 81*(j.val+1)-1
    q ≤ 10000 → possiblePrime q = true → excluded q = false → ¬243∣q+1 →
      (((q:ℚ)+1)/q)*weight table q ≤ 100165/100000 := by decide +kernel

theorem exceptionalBound {q : ℕ} (pr : q.Prime) (ok : excluded q = false)
    (hd : 81∣q+1) (nd : ¬243∣q+1) :
    (((q:ℚ)+1)/q)*weight table q ≤ 100165/100000 := by
  by_cases small : q≤10000
  · obtain ⟨v,hv⟩ := hd
    have idx : v-1<124 := by omega
    have eq : 81*((v-1)+1)-1=q := by omega
    have h := exceptionalSmall ⟨v-1,idx⟩
    dsimp only at h
    rw [eq] at h
    exact h small (possible_of_prime pr) ok nd
  · have hq : (10000:ℚ)<q := by exact_mod_cast (show 10000<q by omega)
    simp only [weight,if_neg (show ¬q≤2 by omega),if_pos (show 10000<q by omega)]
    have hx : (((q:ℚ)+1)/q)*(q/(q-1)) = (q+1)/(q-1) := by field_simp
    rw [hx]
    apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
    linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundProof : (100165/100000 : ℚ) * (feeMass fees *
    value (weight table) (257*37*31*47) * (20001/19997)) ≤ 209/200 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem claim (a : ℕ) (S : Finset ℕ) (ha : 262 ≤ a)
    (hp : ∀ p ∈ S, 47 < p ∧ p.Prime ∧ p ≠ 2 ∧
      p ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (E : (2^a+1)*2^27*(47+1)*(∏ p∈S, (p+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ p∈S,p))
    (free : ∀ p∈S, ¬5∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1)
    (budget : (∑ p∈S,(p+1).factorization 3)+(47+1 : ℕ).factorization 3=5) :
    ∀ q ∈ S, ¬ 81 ∣ q+1 := by
  classical
  intro q hq h81
  let T := S.erase q
  let C : ℕ := 257*37*31*47
  have posq : 0<q := (hp q hq).2.1.pos
  have clean {r : ℕ} (hr : r ∈ S) : excluded r = false := by
    have h := hp r hr
    obtain ⟨h5,h19,h257⟩ := free r hr
    simp only [excluded, decide_eq_false_iff_not]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h ⊢
    omega
  have sum4 : (∑ r∈S,(r+1).factorization 3) = 4 := by
    rw [show (47+1 : ℕ).factorization 3 = 1 by decide +kernel] at budget
    omega
  have four : 4 ≤ (q+1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp h81
  have sum_eq : (q+1).factorization 3 + (∑ r∈T,(r+1).factorization 3) = 4 := by
    rw [←sum4]
    exact Finset.add_sum_erase S (fun p : ℕ => (p+1).factorization 3) hq
  have val4 : (q+1).factorization 3 = 4 := by omega
  have zero : (∑ r∈T,(r+1).factorization 3) = 0 := by omega
  have valid (r : ℕ) (hr : r∈T) : r.Prime ∧ r ≠ 2 ∧ deny r = false := by
    have hS := Finset.mem_of_mem_erase hr
    have small := Finset.single_le_sum (f:=fun r : ℕ => (r+1).factorization 3)
      (s:=T) (fun _ _ => Nat.zero_le _) hr
    have n3 : ¬ 3 ∣ r+1 := by
      intro h
      have hpos := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp
        (show 3^1 ∣ r+1 by simpa using h)
      change 1 ≤ (r+1).factorization 3 at hpos
      have hzero : (r+1).factorization 3 = 0 := Nat.eq_zero_of_le_zero (zero ▸ small)
      omega
    refine ⟨(hp r hS).2.1,(hp r hS).2.2.1,?_⟩
    simpa [deny,clean hS,Nat.dvd_iff_mod_eq_zero] using n3
  have un : (∏ p∈S,(p+1)) = (q+1)*(∏ p∈T,(p+1)) :=
    (Finset.mul_prod_erase S (fun p => p+1) hq).symm
  have vn : (∏ p∈S,p) = q*(∏ p∈T,p) :=
    (Finset.mul_prod_erase S id hq).symm
  have hd : (∏ p∈T,(p+1)) ∣ 2^(a+1)*(C*q)*(∏ p∈T,p) := by
    obtain ⟨k,hk⟩ := h81
    use (2^a+1)*2^27*16*k
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 243)
    rw [un,vn,hk] at E
    dsimp [C]
    nlinarith only [E]
  have upper := abundance_bound (C:=C*q) (by dsimp [C]; positivity)
    table fees deny localProof valid hd
  rw [value_mul _ (by decide : C ≠ 0) posq.ne',value_prime _ (hp q hq).2.1] at upper
  have n243 : ¬ 243 ∣ q+1 := by
    intro h
    have := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp
      (show 3^5 ∣ q+1 from h)
    change 5 ≤ (q+1).factorization 3 at this
    omega
  have exc := exceptionalBound (hp q hq).2.1 (clean hq) h81 n243
  let F := fun p : ℕ => ((p:ℚ)+1)/p
  have hwhole : ∏ p∈S,F p ≤ 209/200 := by
    rw [←Finset.mul_prod_erase S F hq]
    have fq : 0 ≤ F q := by dsimp [F]; positivity
    have mult := mul_le_mul_of_nonneg_left upper fq
    calc
      _ ≤ F q * (feeMass fees * (value (weight table) C * weight table q) * (20001/19997)) := mult
      _ = (F q * weight table q) * (feeMass fees * value (weight table) C * (20001/19997)) := by ring
      _ ≤ (100165/100000 : ℚ) * (feeMass fees * value (weight table) C * (20001/19997)) := by
        apply mul_le_mul_of_nonneg_right exc
        have hv := value_ge (weight_ge table) C
        have hf : 0 ≤ feeMass fees := Finset.prod_nonneg (fun p _ => zero_le_one.trans (fee_ge fees p))
        positivity
      _ ≤ _ := boundProof
  have prodpos : 0 < ∏ p∈S,p := Finset.prod_pos (fun p h => (hp p h).2.1.pos)
  have hA : 1048576 ≤ (2:ℕ)^a := calc
    _ = 2^20 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have er : (((2:ℕ)^a:ℕ):ℚ)+1 > 0 := by positivity
  have ratE : ((((2:ℕ)^a:ℕ):ℚ)+1) * 134217728 * 48 * ((∏ p∈S,(p+1):ℕ):ℚ) =
      2*((2^a:ℕ):ℚ) * (3^5*257*37*31*47) * ((∏ p∈S,p:ℕ):ℚ) := by
    rw [pow_succ (2:ℕ) a, mul_comm (2^a) 2] at E
    exact_mod_cast E
  have nt : ((∏ p∈S,(p+1):ℕ):ℚ) ≤ (209/200:ℚ)*((∏ p∈S,p:ℕ):ℚ) := by
    dsimp [F] at hwhole
    rw [Finset.prod_div_distrib] at hwhole
    have hD : (0:ℚ) < ((∏ p∈S,p:ℕ):ℚ) := by exact_mod_cast prodpos
    apply (div_le_iff₀ hD).mp
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] using hwhole
  have hAr : (1048576:ℚ) ≤ ((2^a:ℕ):ℚ) := by exact_mod_cast hA
  have hD : (0:ℚ) < ((∏ p∈S,p:ℕ):ℚ) := by exact_mod_cast prodpos
  have hmul := mul_le_mul_of_nonneg_left nt
    (show 0 ≤ ((((2:ℕ)^a:ℕ):ℚ)+1)*134217728*48 from by positivity)
  have diff : 0 < ((2^a:ℕ):ℚ)* (2*(3^5*257*37*31*47)) -
                    ((((2^a:ℕ):ℚ)+1)*134217728*48)*(209/200) := by linarith
  nlinarith only [ratE,hmul,mul_pos diff hD]

end Successor81

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := Successor81.claim
