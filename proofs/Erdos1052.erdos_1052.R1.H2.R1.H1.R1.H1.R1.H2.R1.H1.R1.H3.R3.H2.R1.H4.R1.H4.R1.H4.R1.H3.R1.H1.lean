import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! The interval gap for the two smallest suppliers of 127 in the branch with least prime 281. -/

namespace OMA.Erdos1052Interval
open Finset

private def window : ℕ := 2 ^ 424
private def numerator : ℕ := 257 * 8631514233
private def denominator : ℕ := 2 ^ 41

/-- Modular squaring as in the Lucas certificates of the sibling proof
`H4.R1.H4.R1.H2.R1.H1` under the same prefix through `H3.R3.H2.R1`. -/
private def modPower (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m else
      let t := modPower m a fuel (e / 2)
      (t * t * a ^ (e % 2)) % m

private theorem modPower_correct (m a fuel e : ℕ) (he : e < 2 ^ fuel) :
    modPower m a fuel e = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [modPower, this]
  | succ fuel ih =>
    by_cases hz : e = 0
    · simp [modPower, hz]
    have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
    rw [modPower, if_neg hz, ih _ hhalf]
    have h₁ : a ^ (e / 2) % m * (a ^ (e / 2) % m) ≡
        a ^ (e / 2) * a ^ (e / 2) [MOD m] :=
      (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
    have h₂ := h₁.mul (Nat.ModEq.refl (a ^ (e % 2)))
    rw [← pow_add, ← pow_add, show e / 2 + e / 2 + e % 2 = e by omega] at h₂
    exact h₂

private def primeTest (r : ℕ) : Bool :=
  modPower r 2 32 (r - 1) == 1 &&
  modPower r 3 32 (r - 1) == 1

private theorem primeTest_of_prime {r : ℕ} (hr : r.Prime) (hlarge : 3 < r) (hcap : r < 2 ^ 32) :
    primeTest r = true := by
  have fermat (a : ℕ) (ha : a.Prime) (hal : a < r) :
      modPower r a 32 (r - 1) = 1 := by
    rw [modPower_correct _ _ _ _ (lt_of_le_of_lt (Nat.sub_le ..) hcap)]
    have he := Nat.ModEq.pow_card_sub_one_eq_one hr (Nat.coprime_primes ha hr |>.mpr hal.ne)
    change a ^ (r - 1) % r = 1 % r at he
    rwa [Nat.mod_eq_of_lt hr.one_lt] at he
  simp [primeTest, fermat 2 Nat.prime_two (by omega), fermat 3 Nat.prime_three hlarge]

/-- Bounded subset products and successive doublings use the enumeration
from the sibling proof `H4.R1.H4.R1.H4.R1.H1` under `H3.R3.H2.R1`. -/
private def subproducts (hi : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: cs =>
    let rest := subproducts hi cs
    rest ++ (rest.map (c * ·)).filter (fun d => decide (d ≤ hi))

private theorem mem_subproducts (hi : ℕ) {used slots : List ℕ} (h : List.Sublist used slots)
    (hpos : ∀ c ∈ slots, 0 < c) (hle : used.prod ≤ hi) :
    used.prod ∈ subproducts hi slots := by
  induction h with
  | slnil => simp [subproducts]
  | cons c _ ih =>
    exact List.mem_append.mpr (Or.inl (ih (fun d hd => hpos d (by simp [hd])) hle))
  | @cons_cons xs ys c _ ih =>
    have hc := hpos c (by simp)
    have htail := Nat.le_mul_of_pos_left xs.prod hc
    rw [List.prod_cons] at hle ⊢
    apply List.mem_append.mpr
    right
    exact List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨_, ih (fun d hd => hpos d (by simp [hd])) (htail.trans hle), rfl⟩,
        decide_eq_true_eq.mpr hle⟩

private def doublings (hi : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, z =>
    if z ≤ hi then (z - 1) :: doublings hi fuel (2 * z) else []

private theorem mem_doublings (hi fuel z e : ℕ) (he : e < fuel) (hz : z * 2 ^ e ≤ hi) :
    z * 2 ^ e - 1 ∈ doublings hi fuel z := by
  induction fuel generalizing z e with
  | zero => omega
  | succ fuel ih =>
    have hz' : z ≤ hi := (Nat.le_mul_of_pos_right _ (by positivity)).trans hz
    rw [doublings, if_pos hz']
    cases e with
    | zero => simp
    | succ e =>
      rw [pow_succ, show z * (2 ^ e * 2) = 2 * z * 2 ^ e by ring] at hz ⊢
      exact List.mem_cons_of_mem _ (ih _ _ (by omega) hz)

private def candidates (slots : List ℕ) (lo hi : ℕ) : List ℕ :=
  ((subproducts ((hi + 1) / 2) slots).flatMap
    (fun d => doublings (hi + 1) 32 (2 * d))).filter
    (fun r => decide (lo < r) && (r % 3 == 1) && primeTest r)

private theorem mem_candidates {slots : List ℕ} {lo hi r k : ℕ}
    (used : List ℕ) (hsub : List.Sublist used slots)
    (hpos : ∀ c ∈ slots, 0 < c) (hd : 0 < used.prod)
    (hk : 0 < k) (hlo : lo < r) (hhi : r ≤ hi) (hcap : hi < 2 ^ 32)
    (hlarge : 3 < r) (hprime : r.Prime) (hmod : r % 3 = 1)
    (hform : r + 1 = 2 ^ k * used.prod) : r ∈ candidates slots lo hi := by
  have hp : 2 ^ k ≤ hi + 1 := calc
    2 ^ k ≤ 2 ^ k * used.prod := Nat.le_mul_of_pos_right _ hd
    _ = r + 1 := hform.symm
    _ ≤ hi + 1 := Nat.succ_le_succ hhi
  have hkmax : k ≤ 32 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact hp.trans (Nat.succ_le_of_lt hcap)
  have heq : r + 1 = (2 * used.prod) * 2 ^ (k - 1) := by
    rw [hform, show k = k - 1 + 1 by omega, pow_succ]
    have h : k - 1 + 1 - 1 = k - 1 := by omega
    rw [h]
    ring
  have hdiv : used.prod ≤ (hi + 1) / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    calc
      used.prod * 2 = 2 * used.prod := by ring
      _ ≤ (2 * used.prod) * 2 ^ (k - 1) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = r + 1 := heq.symm
      _ ≤ hi + 1 := Nat.succ_le_succ hhi
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨used.prod, mem_subproducts _ hsub hpos hdiv, ?_⟩, ?_⟩
  · have h := mem_doublings (hi + 1) 32 (2 * used.prod) (k - 1) (by omega)
      (heq ▸ Nat.succ_le_succ hhi)
    simpa [← heq] using h
  · simp [hlo, hmod, primeTest_of_prime hprime hlarge (hhi.trans_lt hcap)]

private def nextSlots (slots : List ℕ) (r : ℕ) : List ℕ :=
  r :: slots.filter (fun c => (r + 1) % c != 0)

private def search (slots : List ℕ) (lo n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n ≤ d then true
    else
      let a := d * (window + 1)
      let b := n * window
      if a < b then
        let hi := b * (2 * slots.length + 4) / (b - a) + 1
        if hi < 2 ^ 32 then
          (candidates slots lo hi).all fun r =>
            search (nextSlots slots r) r (n * r) (d * (r + 1)) fuel
        else false
      else false

private def initialSlots (q : ℕ) : List ℕ := [31, 71, 73, 281, q]
private def initialNumerator (q : ℕ) : ℕ := numerator * 281 * q
private def initialDenominator (q : ℕ) : ℕ := denominator * 282 * (q + 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem search761 :
    search (initialSlots 761) 281 (initialNumerator 761) (initialDenominator 761) 20 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem search1523 :
    search (initialSlots 1523) 281 (initialNumerator 1523) (initialDenominator 1523) 20 = true := by
  decide +kernel

/-- The available odd factors are the pool and the remaining primes.
Every available prime occurs at most once in the remaining successors. -/
private structure Valid (T R : Finset ℕ) : Prop where
  primes : ∀ c ∈ T ∪ R, c.Prime ∧ 31 ≤ c
  disjoint : Disjoint T R
  closed : ∀ r ∈ R, ∀ {c : ℕ}, c.Prime → c ∣ r + 1 → c = 2 ∨ c ∈ T ∪ R
  single : ∀ c ∈ T ∪ R, ¬ c ^ 2 ∣ ∏ r ∈ R, (r + 1)

private theorem evenShift {r : ℕ} (p : r.Prime) (hr : 31 ≤ r) : 2 ∣ r + 1 := by
  obtain ⟨k, hk⟩ := p.odd_of_ne_two (by omega)
  exact ⟨k + 1, by omega⟩

private theorem factor_bound {c r : ℕ} (hc : c.Prime ∧ 31 ≤ c)
    (hr : r.Prime ∧ 31 ≤ r) (h : c ∣ r + 1) : 2 * c ≤ r + 1 := by
  have cop := (Nat.coprime_primes Nat.prime_two hc.1).mpr (by omega : 2 ≠ c)
  exact Nat.le_of_dvd (Nat.succ_pos r) (cop.mul_dvd_of_dvd_of_dvd (evenShift hr.1 hr.2) h)

private theorem uniqueSupplier {R : Finset ℕ} {c x y : ℕ}
    (hc : ¬ c ^ 2 ∣ ∏ r ∈ R, (r + 1)) (hx : x ∈ R) (hy : y ∈ R)
    (dx : c ∣ x + 1) (dy : c ∣ y + 1) : x = y := by
  by_contra hne
  have hye := mem_erase.mpr ⟨Ne.symm hne, hy⟩
  apply hc
  rw [pow_two, ← mul_prod_erase R (fun r => r + 1) hx]
  exact mul_dvd_mul dx (dy.trans (dvd_prod_of_mem (fun r => r + 1) hye))

private theorem successorForm {T R : Finset ℕ} (v : Valid T R) {r : ℕ} (hr : r ∈ R)
    (U : Finset ℕ) (hU : ∀ c, c ∈ U ↔ c ∈ T ∪ R ∧ c ∣ r + 1) :
    ∃ k : ℕ, 0 < k ∧ r + 1 = 2 ^ k * ∏ c ∈ U, c := by
  have hr0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
  have hrp := v.primes r (mem_union_right T hr)
  have he := evenShift hrp.1 hrp.2
  have h2u : 2 ∉ U := fun hm => by have := (v.primes 2 ((hU 2).mp hm).1).2; omega
  have hf : (r + 1).primeFactors = insert 2 U := by
    ext c
    simp only [Nat.mem_primeFactors_of_ne_zero hr0, mem_insert, hU]
    constructor
    · intro ⟨p, d⟩
      exact (v.closed r hr p d).imp_right (fun hc => ⟨hc, d⟩)
    · rintro (rfl | ⟨hc, d⟩)
      · exact ⟨Nat.prime_two, he⟩
      · exact ⟨(v.primes c hc).1, d⟩
  have hval (c : ℕ) (hc : c ∈ U) : (r + 1).factorization c = 1 := by
    obtain ⟨hcm, hd⟩ := (hU c).mp hc
    have cp := (v.primes c hcm).1
    have hpos := (cp.dvd_iff_one_le_factorization hr0).mp hd
    have hlt : ¬ 2 ≤ (r + 1).factorization c := fun h =>
      v.single c hcm (((cp.pow_dvd_iff_le_factorization hr0).mpr h).trans
        (dvd_prod_of_mem (fun r => r + 1) hr))
    omega
  refine ⟨(r + 1).factorization 2, (Nat.prime_two.dvd_iff_one_le_factorization hr0).mp he, ?_⟩
  calc
    r + 1 = ∏ c ∈ (r + 1).primeFactors, c ^ (r + 1).factorization c :=
      Nat.prod_primeFactors_pow_factorization hr0
    _ = _ := by
      rw [hf, prod_insert h2u]
      congr 1
      exact prod_congr rfl fun c hc => by rw [hval c hc, pow_one]

private theorem modThree {T R : Finset ℕ} (v : Valid T R) {r : ℕ} (hr : r ∈ R) :
    r % 3 = 1 := by
  have h := v.primes r (mem_union_right T hr)
  have h₁ : ¬ 3 ∣ r := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h.1).mp d
    omega
  have h₂ : ¬ 3 ∣ r + 1 := fun d => by
    rcases v.closed r hr Nat.prime_three d with he | hm
    · omega
    · have := (v.primes 3 hm).2
      omega
  rw [Nat.dvd_iff_mod_eq_zero] at h₁ h₂
  omega

private def nextPool (T : Finset ℕ) (r : ℕ) : Finset ℕ :=
  insert r (T.filter fun c => ¬ c ∣ r + 1)

private theorem nextSlots_toFinset (slots : List ℕ) (r : ℕ) :
    (nextSlots slots r).toFinset = nextPool slots.toFinset r := by
  ext c
  simp [nextSlots, nextPool, Nat.dvd_iff_mod_eq_zero]

private theorem Valid.erase {T R : Finset ℕ} (v : Valid T R) {r : ℕ} (hr : r ∈ R) :
    Valid (nextPool T r) (R.erase r) := by
  have hsub : nextPool T r ∪ R.erase r ⊆ T ∪ R := by
    intro c hc
    rcases mem_union.mp hc with hc | hc
    · simp only [nextPool, mem_insert, mem_filter] at hc
      rcases hc with rfl | ⟨hm, _⟩
      · exact mem_union_right T hr
      · exact mem_union_left R hm
    · exact mem_union_right T (mem_of_mem_erase hc)
  refine ⟨fun c hc => v.primes c (hsub hc), ?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro c hc hcr
    simp only [nextPool, mem_insert, mem_filter] at hc
    rcases hc with rfl | ⟨hm, _⟩
    · exact (mem_erase.mp hcr).1 rfl
    · exact disjoint_left.mp v.disjoint hm (mem_of_mem_erase hcr)
  · intro s hs c cp hd
    have hsR := mem_of_mem_erase hs
    rcases v.closed s hsR cp hd with he | hc
    · exact Or.inl he
    right
    rcases mem_union.mp hc with hm | hm
    · apply mem_union_left
      refine mem_insert_of_mem (mem_filter.mpr ⟨hm, ?_⟩)
      intro hcdiv
      exact (mem_erase.mp hs).1 (uniqueSupplier (v.single c hc) hsR hr hd hcdiv)
    · by_cases eq : c = r
      · exact mem_union_left _ (mem_insert.mpr (Or.inl eq))
      · exact mem_union_right _ (mem_erase.mpr ⟨eq, hm⟩)
  · intro c hc hd
    exact v.single c (hsub hc)
      (hd.trans (prod_dvd_prod_of_subset _ _ (fun s => s + 1) (erase_subset _ _)))

private theorem minForm {slots : List ℕ} {R : Finset ℕ} {r : ℕ}
    (v : Valid slots.toFinset R) (hnodup : slots.Nodup) (hr : r ∈ R)
    (hmin : ∀ s ∈ R, r ≤ s) :
    ∃ used : List ℕ, List.Sublist used slots ∧ 0 < used.prod ∧
      ∃ k : ℕ, 0 < k ∧ r + 1 = 2 ^ k * used.prod := by
  let pred := fun c : ℕ => (r + 1) % c == 0
  let used := slots.filter pred
  have hU (c : ℕ) : c ∈ used.toFinset ↔ c ∈ slots.toFinset ∪ R ∧ c ∣ r + 1 := by
    simp only [List.mem_toFinset, used, List.mem_filter, pred, beq_iff_eq,
      ← Nat.dvd_iff_mod_eq_zero, mem_union]
    constructor
    · exact fun ⟨hc, hd⟩ => ⟨Or.inl hc, hd⟩
    · rintro ⟨hc | hc, hd⟩
      · exact ⟨hc, hd⟩
      · have hb := factor_bound (v.primes c (mem_union_right _ hc))
          (v.primes r (mem_union_right _ hr)) hd
        have := hmin c hc
        have := (v.primes r (mem_union_right _ hr)).2
        omega
  have hp : ∏ c ∈ used.toFinset, c = used.prod := by
    simpa only [id_eq, List.map_id] using List.prod_toFinset id (hnodup.filter pred)
  have hpos : 0 < ∏ c ∈ used.toFinset, c :=
    prod_pos fun c hc => (v.primes c ((hU c).mp hc).1).1.pos
  obtain ⟨k, hk, hform⟩ := successorForm v hr used.toFinset hU
  rw [hp] at hpos hform
  exact ⟨used, List.filter_sublist, hpos, k, hk, hform⟩

set_option maxHeartbeats 1000000 in
private theorem dyadic_sum (R : Finset ℕ) (x : ℚ) (hx : 0 < x)
    (hlow : ∀ r ∈ R, x ≤ (r : ℚ) - 1)
    (hpow : ∀ r ∈ R, ∃ k : ℕ, r + 1 = 2 ^ k) :
    ∑ r ∈ R, 2 / ((r : ℚ) - 1) ≤ 4 / x := by
  induction R using Finset.induction_on_min generalizing x with
  | empty => simp only [sum_empty]; positivity
  | insert p R hlt ih =>
    have hnp : p ∉ R := fun hp => (hlt p hp).false
    have hp := hlow p (mem_insert_self _ _)
    have hpq : 0 < (p : ℚ) - 1 := hx.trans_le hp
    obtain ⟨j, hj⟩ := hpow p (mem_insert_self _ _)
    have hrest : ∀ r ∈ R, 2 * ((p : ℚ) - 1) ≤ (r : ℚ) - 1 := by
      intro r hr
      obtain ⟨k, hk⟩ := hpow r (mem_insert_of_mem hr)
      have hjk : j < k := by
        by_contra h
        have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h)
        rw [← hj, ← hk] at hle
        exact (hlt r hr).not_ge (Nat.le_of_succ_le_succ hle)
      have hd : 2 * (p + 1) ≤ r + 1 := by
        rw [hj, hk, mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right (by decide) hjk
      have hdq : 2 * ((p : ℚ) + 1) ≤ (r : ℚ) + 1 := by exact_mod_cast hd
      linarith
    have ht := ih (2 * ((p : ℚ) - 1)) (by positivity) hrest
      (fun r hr => hpow r (mem_insert_of_mem hr))
    rw [sum_insert hnp]
    calc
      _ ≤ 2 / ((p : ℚ) - 1) + 4 / (2 * ((p : ℚ) - 1)) := add_le_add_right ht _
      _ = 4 / ((p : ℚ) - 1) := by
        rw [← div_div, show (4 : ℚ) / 2 = 2 by norm_num, ← add_div]
        norm_num
      _ ≤ 4 / x := (div_le_div_iff_of_pos_left (by norm_num) hpq hx).mpr hp

/-- Charge each successor with an odd predecessor to one such predecessor.
The charges at the remaining primes cancel their contributions to the potential. -/
private theorem reciprocal_sum {T R : Finset ℕ} (v : Valid T R) {m : ℕ} (hm : 1 < m)
    (hmin : ∀ r ∈ R, m ≤ r) :
    ∑ r ∈ R, 1 / (r : ℚ) ≤ (↑(2 * T.card + 4 : ℕ) : ℚ) / ((m : ℚ) - 1) := by
  classical
  let roots := R.filter fun r => ¬ ∃ c ∈ T ∪ R, c ∣ r + 1
  let branches := R \ roots
  let x : ℚ := (m : ℚ) - 1
  have hx : 0 < x := by
    have : (1 : ℚ) < m := by exact_mod_cast hm
    linarith [show x = (m : ℚ) - 1 from rfl]
  have hl (r : ℕ) (hr : r ∈ R) : x ≤ (r : ℚ) - 1 := by
    have : (m : ℚ) ≤ r := by exact_mod_cast hmin r hr
    exact sub_le_sub_right this 1
  have hroot : roots ⊆ R := filter_subset _ _
  have exists_owner (r : ℕ) (hr : r ∈ branches) : ∃ c ∈ T ∪ R, c ∣ r + 1 := by
    by_contra h
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hr
    exact hn (mem_filter.mpr ⟨hm, h⟩)
  let owner (r : ℕ) := if hr : r ∈ branches then (exists_owner r hr).choose else 0
  have owns (r : ℕ) (hr : r ∈ branches) : owner r ∈ T ∪ R ∧ owner r ∣ r + 1 := by
    simp only [owner, dif_pos hr]
    exact (exists_owner r hr).choose_spec
  have inj : Set.InjOn owner (↑branches : Set ℕ) := by
    intro r hr s hs he
    have hor := owns r hr
    have hos := owns s hs
    rw [← he] at hos
    exact uniqueSupplier (v.single _ hor.1) (mem_sdiff.mp hr).1 (mem_sdiff.mp hs).1 hor.2 hos.2
  let cost (r : ℕ) : ℚ := 1 / (r : ℚ) + 1 / ((r : ℚ) - 1)
  let credit (c : ℕ) : ℚ := if c ∈ R then 1 / ((c : ℚ) - 1) else 2 / x
  have cost_le (r : ℕ) (hr : r ∈ R) : cost r ≤ 2 / ((r : ℚ) - 1) := by
    have hpos := hx.trans_le (hl r hr)
    have h := one_div_le_one_div_of_le hpos (show (r : ℚ) - 1 ≤ r by linarith)
    dsimp [cost]
    rw [show (2 : ℚ) = 1 + 1 by norm_num, add_div]
    exact add_le_add_left h _
  have branch_cost : ∑ r ∈ branches, cost r ≤ ∑ c ∈ T ∪ R, credit c := by
    calc
      _ ≤ ∑ r ∈ branches, credit (owner r) := by
        apply sum_le_sum
        intro r hr
        have hrR := (mem_sdiff.mp hr).1
        apply (cost_le r hrR).trans
        by_cases hc : owner r ∈ R
        · have ho := owns r hr
          have hd := factor_bound (v.primes _ ho.1) (v.primes _ (mem_union_right T hrR)) ho.2
          have hdq : 2 * (owner r : ℚ) ≤ (r : ℚ) + 1 := by exact_mod_cast hd
          simp only [credit, if_pos hc]
          apply (div_le_div_iff₀ (hx.trans_le (hl r hrR)) (hx.trans_le (hl _ hc))).mpr
          linarith
        · simp only [credit, if_neg hc]
          exact (div_le_div_iff_of_pos_left (by norm_num) (hx.trans_le (hl r hrR)) hx).mpr
            (hl r hrR)
      _ = ∑ c ∈ branches.image owner, credit c := (sum_image inj).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro c hc
          obtain ⟨r, hr, rfl⟩ := mem_image.mp hc
          exact (owns r hr).1
        · intro c _ _
          by_cases hc : c ∈ R
          · simp only [credit, if_pos hc]
            exact div_nonneg (by norm_num) (hx.trans_le (hl c hc)).le
          · simp only [credit, if_neg hc]
            positivity
  have root_cost : ∑ r ∈ roots, cost r ≤ 4 / x := by
    refine (sum_le_sum fun r hr => cost_le r (hroot hr)).trans
      (dyadic_sum roots x hx (fun r hr => hl r (hroot hr)) ?_)
    intro r hr
    have h := (mem_filter.mp hr).2
    have he (c : ℕ) : c ∈ (∅ : Finset ℕ) ↔ c ∈ T ∪ R ∧ c ∣ r + 1 := by
      simp only [notMem_empty, false_iff]
      exact fun ⟨hc, hd⟩ => h ⟨c, hc, hd⟩
    obtain ⟨k, _, hk⟩ := successorForm v (hroot hr) ∅ he
    exact ⟨k, by simpa using hk⟩
  have creditT : ∑ c ∈ T, credit c = (T.card : ℚ) * (2 / x) := calc
    _ = ∑ _c ∈ T, (2 / x) := sum_congr rfl fun c hc => by
      simp only [credit, if_neg (disjoint_left.mp v.disjoint hc)]
    _ = _ := by simp [nsmul_eq_mul]
  have creditR : ∑ c ∈ R, credit c = ∑ c ∈ R, 1 / ((c : ℚ) - 1) :=
    sum_congr rfl fun c hc => by simp [credit, hc]
  have bound := add_le_add branch_cost root_cost
  rw [show (∑ r ∈ branches, cost r) + ∑ r ∈ roots, cost r = ∑ r ∈ R, cost r from
      sum_sdiff hroot, sum_union v.disjoint, creditT, creditR] at bound
  simp only [cost, sum_add_distrib] at bound
  have hK : (↑(2 * T.card + 4 : ℕ) : ℚ) / x = (T.card : ℚ) * (2 / x) + 4 / x := by
    push_cast
    ring
  change _ ≤ (↑(2 * T.card + 4 : ℕ) : ℚ) / x
  rw [hK]
  linarith

private def mass (R : Finset ℕ) : ℚ := ∏ r ∈ R, ((r : ℚ) + 1) / r

private theorem one_le_mass {R : Finset ℕ} (h : ∀ r ∈ R, 0 < r) : 1 ≤ mass R := by
  apply Finset.one_le_prod
  intro r hr
  have hp : (0 : ℚ) < r := by exact_mod_cast h r hr
  exact (le_div_iff₀ hp).mpr (by linarith)

private theorem inv_mass_bound {R : Finset ℕ} (h : ∀ r ∈ R, 0 < r) :
    1 - ∑ r ∈ R, 1 / (r : ℚ) ≤ (mass R)⁻¹ := by
  induction R using Finset.induction_on with
  | empty => simp [mass]
  | insert r R hr ih =>
    have hR : ∀ s ∈ R, 0 < s := fun s hs => h s (mem_insert_of_mem hs)
    have hq : (0 : ℚ) < r := by exact_mod_cast h r (mem_insert_self _ _)
    have hm : (mass R)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mass hR)
    have h₁ : (mass R)⁻¹ * (1 / ((r : ℚ) + 1)) ≤ 1 / (r : ℚ) := by
      calc
        _ ≤ 1 * (1 / ((r : ℚ) + 1)) := mul_le_mul_of_nonneg_right hm (by positivity)
        _ ≤ _ := by
          rw [one_mul]
          exact one_div_le_one_div_of_le hq (by linarith)
    rw [sum_insert hr, mass, prod_insert hr]
    rw [mul_inv_rev, inv_div]
    change 1 - (1 / (r : ℚ) + ∑ s ∈ R, 1 / (s : ℚ)) ≤
      (mass R)⁻¹ * ((r : ℚ) / ((r : ℚ) + 1))
    have h₂ : (r : ℚ) / ((r : ℚ) + 1) = 1 - 1 / ((r : ℚ) + 1) := by
      have hp : (r : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [h₂]
    nlinarith only [ih hR, h₁]

private def InWindow (n d : ℕ) (R : Finset ℕ) : Prop :=
  (↑(n * window) : ℚ) ≤ ↑(d * (window + 1)) * mass R ∧
  (d : ℚ) * mass R < n

private theorem mass_erase {R : Finset ℕ} {r : ℕ} (hr : r ∈ R) (hpos : 0 < (r : ℚ)) :
    (r : ℚ) * mass R = ((r : ℚ) + 1) * mass (R.erase r) := by
  have he := mul_prod_erase R (fun s : ℕ => ((s : ℚ) + 1) / s) hr
  change ((r : ℚ) + 1) / r * mass (R.erase r) = mass R at he
  rw [← he, ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
  
private theorem InWindow.erase {n d : ℕ} {R : Finset ℕ} {r : ℕ}
    (h : InWindow n d R) (hr : r ∈ R) (hpos : 0 < r) :
    InWindow (n * r) (d * (r + 1)) (R.erase r) := by
  have hq : (0 : ℚ) < r := by exact_mod_cast hpos
  have he : (r : ℚ) * mass R = ((r : ℚ) + 1) * mass (R.erase r) := mass_erase hr hq
  obtain ⟨hl, hh⟩ := h
  constructor
  · calc
      _ = (r : ℚ) * (↑(n * window) : ℚ) := by push_cast; ring
      _ ≤ (r : ℚ) * (↑(d * (window + 1)) * mass R) := mul_le_mul_of_nonneg_left hl hq.le
      _ = ↑(d * (r + 1) * (window + 1)) * mass (R.erase r) := by
        rw [mul_left_comm, he]
        push_cast
        ring
  · calc
      _ = (d : ℚ) * ((r : ℚ) * mass R) := by rw [he]; push_cast; ring
      _ = (r : ℚ) * ((d : ℚ) * mass R) := by ring
      _ < (r : ℚ) * (n : ℚ) := mul_lt_mul_of_pos_left hh hq
      _ = _ := by push_cast; ring

private theorem least_bound {T R : Finset ℕ} {m a b : ℕ}
    (v : Valid T R) (hm : 1 < m) (hmin : ∀ r ∈ R, m ≤ r)
    (hab : a < b) (h : (b : ℚ) ≤ (a : ℚ) * mass R) :
    m ≤ b * (2 * T.card + 4) / (b - a) + 1 := by
  let k := 2 * T.card + 4
  let x : ℚ := (m : ℚ) - 1
  have hx : 0 < x := by
    have : (1 : ℚ) < m := by exact_mod_cast hm
    dsimp [x]
    linarith
  have hp (r : ℕ) (hr : r ∈ R) : 0 < r := (v.primes r (mem_union_right T hr)).1.pos
  have hmass : 0 < mass R := zero_lt_one.trans_le (one_le_mass hp)
  have tail : 1 - (k : ℚ) / x ≤ (mass R)⁻¹ :=
    (sub_le_sub_left (reciprocal_sum v hm hmin) 1).trans (inv_mass_bound hp)
  have hdiv : (b : ℚ) / mass R ≤ (a : ℚ) := (div_le_iff₀ hmass).mpr h
  have hm' : (b : ℚ) * (1 - (k : ℚ) / x) ≤ (a : ℚ) := by
    calc
      _ ≤ (b : ℚ) * (mass R)⁻¹ := mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg b)
      _ ≤ _ := by simpa only [div_eq_mul_inv] using hdiv
  have hclear : ((b : ℚ) * x - (b : ℚ) * k) / x ≤ (a : ℚ) := by
    calc
      _ = (b : ℚ) * (1 - (k : ℚ) / x) := by field_simp [hx.ne']
      _ ≤ _ := hm'
  have hle : (b : ℚ) * x ≤ (a : ℚ) * x + (b : ℚ) * k :=
    sub_le_iff_le_add.mp ((div_le_iff₀ hx).mp hclear)
  have hxcast : ((m - 1 : ℕ) : ℚ) = x := Nat.cast_sub (by omega)
  rw [← hxcast] at hle
  have hn : b * (m - 1) ≤ a * (m - 1) + b * k := by exact_mod_cast hle
  have hsub : (b - a) * (m - 1) ≤ b * k := by
    rw [Nat.sub_mul]
    omega
  have hquot : m - 1 ≤ b * k / (b - a) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < b - a)).mpr (by rwa [Nat.mul_comm (m - 1)])
  change m ≤ b * k / (b - a) + 1
  omega

private theorem search_sound {slots : List ℕ} {lo n d fuel : ℕ} {R : Finset ℕ}
    (hsearch : search slots lo n d fuel = true)
    (v : Valid slots.toFinset R) (hnodup : slots.Nodup)
    (hlo : ∀ r ∈ R, lo < r) (hwin : InWindow n d R) : False := by
  induction fuel generalizing slots lo n d R with
  | zero => simp [search] at hsearch
  | succ fuel ih =>
    have hp (r : ℕ) (hr : r ∈ R) : 0 < r :=
      (v.primes r (mem_union_right _ hr)).1.pos
    have hlt : d < n := by
      have hh := mul_le_mul_of_nonneg_left (one_le_mass hp) (Nat.cast_nonneg d : (0 : ℚ) ≤ d)
      rw [mul_one] at hh
      exact_mod_cast hh.trans_lt hwin.2
    rw [search, if_neg hlt.not_ge] at hsearch
    let a := d * (window + 1)
    let b := n * window
    let hi := b * (2 * slots.length + 4) / (b - a) + 1
    change (if a < b then
      if hi < 2 ^ 32 then
        (candidates slots lo hi).all (fun r =>
          search (nextSlots slots r) r (n * r) (d * (r + 1)) fuel)
      else false
    else false) = true at hsearch
    by_cases hab : a < b
    · rw [if_pos hab] at hsearch
      by_cases hcap : hi < 2 ^ 32
      · rw [if_pos hcap] at hsearch
        have hne : R.Nonempty := by
          by_contra hn
          have he : R = ∅ := not_nonempty_iff_eq_empty.mp hn
          have h := hwin.1
          rw [he] at h
          have hc : (b : ℚ) ≤ (a : ℚ) := by simpa [mass, a, b] using h
          exact hab.not_ge (by exact_mod_cast hc)
        let r := R.min' hne
        have hr : r ∈ R := min'_mem R hne
        have hmin (s : ℕ) (hs : s ∈ R) : r ≤ s := min'_le R s hs
        have hrp := v.primes r (mem_union_right _ hr)
        have hhi := least_bound v (by omega : 1 < r) hmin hab hwin.1
        rw [List.toFinset_card_of_nodup hnodup] at hhi
        obtain ⟨used, hsub, hpos, k, hk, hform⟩ := minForm v hnodup hr hmin
        have hm : r ∈ candidates slots lo hi :=
          mem_candidates used hsub (fun c hc => (v.primes c (mem_union_left R
            (List.mem_toFinset.mpr hc))).1.pos) hpos hk (hlo r hr) hhi hcap
            (by omega) hrp.1 (modThree v hr) hform
        apply ih (List.all_eq_true.mp hsearch r hm)
        · rw [nextSlots_toFinset]
          exact v.erase hr
        · apply List.nodup_cons.mpr
          refine ⟨?_, hnodup.filter _⟩
          intro h
          exact disjoint_left.mp v.disjoint
            (List.mem_toFinset.mpr (List.mem_filter.mp h).1) hr
        · exact fun s hs => lt_of_le_of_ne (hmin s (mem_of_mem_erase hs))
            (Ne.symm (mem_erase.mp hs).1)
        · exact hwin.erase hr hrp.1.pos
      · simp only [if_neg hcap, Bool.false_eq_true] at hsearch
    · simp only [if_neg hab, Bool.false_eq_true] at hsearch

private theorem original_window {S : Finset ℕ} (hS : ∀ r ∈ S, 0 < r)
    (hlower : numerator * (∏ r ∈ S, r) * window ≤
      denominator * (∏ r ∈ S, (r + 1)) * (window + 1))
    (hupper : denominator * (∏ r ∈ S, (r + 1)) < numerator * (∏ r ∈ S, r)) :
    InWindow numerator denominator S := by
  have he : mass S =
      (↑(∏ r ∈ S, (r + 1) : ℕ) / ↑(∏ r ∈ S, r : ℕ) : ℚ) := by
    simp only [mass, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Finset.prod_div_distrib]
  have hpos : (0 : ℚ) < ↑(∏ r ∈ S, r : ℕ) := by exact_mod_cast prod_pos hS
  constructor
  · rw [he, ← mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    exact_mod_cast (show numerator * window * (∏ r ∈ S, r) ≤
        denominator * (window + 1) * (∏ r ∈ S, (r + 1)) by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hlower)
  · rw [he, ← mul_div_assoc]
    exact (div_lt_iff₀ hpos).mpr (by exact_mod_cast hupper)

private theorem initial_valid {S : Finset ℕ} {q : ℕ}
    (hS : ∀ r ∈ S, r.Prime ∧ 281 ≤ r) (h281 : 281 ∈ S)
    (hclosed : ∀ r ∈ S, ∀ c : ℕ, c.Prime → c ∣ r + 1 →
      c ∈ ({2, 3, 31, 47, 71, 73, 127} : Finset ℕ) ∨ c ∈ S)
    (hsquare : ∀ c ∈ S, ¬ c ^ 2 ∣ ∏ r ∈ S, (r + 1))
    (hspecial : ∀ c ∈ ({31, 47, 71, 73, 127} : Finset ℕ),
      ¬ c ^ 2 ∣ ∏ r ∈ S, (r + 1))
    (hthree : (∑ r ∈ S, (r + 1).factorization 3) = 2)
    (hq : q ∈ S.erase 281) (h127 : 127 ∣ q + 1) (hqcase : q = 761 ∨ q = 1523) :
    Valid (initialSlots q).toFinset ((S.erase 281).erase q) := by
  let R := (S.erase 281).erase q
  let T := (initialSlots q).toFinset
  change Valid T R
  have hqS := mem_of_mem_erase hq
  have sub : R ⊆ S := fun _ h => mem_of_mem_erase (mem_of_mem_erase h)
  have no281 : 281 ∉ R := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
  have noq : q ∉ R := notMem_erase _ _
  have small (r : ℕ) (hr : r ∈ R) : 281 ≤ r := (hS r (sub hr)).2
  have h47 : 47 ∣ (281 : ℕ) + 1 := by decide
  have h281val : (281 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
  have hqval : (q + 1).factorization 3 = 1 := by
    rcases hqcase with rfl | rfl <;> decide +kernel
  have e₁ := Finset.sum_erase_add S (fun r => (r + 1).factorization 3) h281
  have e₂ := Finset.sum_erase_add (S.erase 281) (fun r => (r + 1).factorization 3) hq
  change (∑ r ∈ R, (r + 1).factorization 3) + (q + 1).factorization 3 =
    ∑ r ∈ S.erase 281, (r + 1).factorization 3 at e₂
  have hzero : (∑ r ∈ R, (r + 1).factorization 3) = 0 := by omega
  have no3 (r : ℕ) (hr : r ∈ R) : ¬ 3 ∣ r + 1 := by
    intro hd
    have hg : 1 ≤ (r + 1).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization (Nat.succ_ne_zero r)).mp hd
    have hf : (r + 1).factorization 3 ≤ ∑ s ∈ R, (s + 1).factorization 3 :=
      single_le_sum (f := fun s : ℕ => (s + 1).factorization 3)
        (fun s _ => Nat.zero_le _) hr
    rw [hzero] at hf
    exact (by decide : ¬(1 : ℕ) ≤ 0) (hg.trans hf)
  have td (c : ℕ) : c ∈ T ↔ c = 31 ∨ c = 71 ∨ c = 73 ∨ c = 281 ∨ c = q := by
    simp [T, initialSlots]
  have liftSq (c : ℕ) (hc : ¬ c ^ 2 ∣ ∏ r ∈ S, (r + 1)) :
      ¬ c ^ 2 ∣ ∏ r ∈ R, (r + 1) :=
    fun h => hc (h.trans (prod_dvd_prod_of_subset R S (fun r => r + 1) sub))
  have in_31 : 31 ∈ T ∪ R := mem_union_left _ ((td 31).mpr (by simp))
  have in_71 : 71 ∈ T ∪ R := mem_union_left _ ((td 71).mpr (by simp))
  have in_73 : 73 ∈ T ∪ R := mem_union_left _ ((td 73).mpr (by simp))
  have in_281 : 281 ∈ T ∪ R := mem_union_left _ ((td 281).mpr (by simp))
  have in_q : q ∈ T ∪ R := mem_union_left _ ((td q).mpr (by simp))
  constructor
  · intro c hc
    rcases mem_union.mp hc with hm | hm
    · rcases (td c).mp hm with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by decide⟩
      · exact ⟨by norm_num, by decide⟩
      · exact ⟨by norm_num, by decide⟩
      · exact ⟨(hS _ h281).1, by decide⟩
      · exact ⟨(hS _ hqS).1, by have := (hS _ hqS).2; omega⟩
    · exact ⟨(hS _ (sub hm)).1, by have := small c hm; omega⟩
  · apply disjoint_left.mpr
    intro c hc hr
    have hb := small c hr
    rcases (td c).mp hc with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · exact no281 hr
    · exact noq hr
  · intro r hr c cp cd
    rcases hclosed r (sub hr) c cp cd with hc | hc
    · simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (no3 r hr cd).elim
      · exact Or.inr in_31
      · have he := uniqueSupplier (hspecial 47 (by simp)) h281 (sub hr) h47 cd
        exact (no281 (he.symm ▸ hr)).elim
      · exact Or.inr in_71
      · exact Or.inr in_73
      · have he := uniqueSupplier (hspecial 127 (by simp)) hqS (sub hr) h127 cd
        exact (noq (he.symm ▸ hr)).elim
    · right
      by_cases h₁ : c = 281
      · exact h₁ ▸ in_281
      by_cases h₂ : c = q
      · exact h₂ ▸ in_q
      exact mem_union_right _ (mem_erase.mpr ⟨h₂, mem_erase.mpr ⟨h₁, hc⟩⟩)
  · intro c hc
    apply liftSq
    rcases mem_union.mp hc with hm | hm
    · rcases (td c).mp hm with rfl | rfl | rfl | rfl | rfl
      · exact hspecial 31 (by simp)
      · exact hspecial 71 (by simp)
      · exact hspecial 73 (by simp)
      · exact hsquare 281 h281
      · exact hsquare _ hqS
    · exact hsquare c (sub hm)

end OMA.Erdos1052Interval

open OMA.Erdos1052Interval

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro S hS h281 hclosed hsquare hspecial hthree hsupplier hlower hupper
  obtain ⟨q, hqS, h127, hqcase⟩ := hsupplier
  have hq : q ∈ S.erase 281 :=
    Finset.mem_erase.mpr ⟨by rcases hqcase with rfl | rfl <;> decide, hqS⟩
  have v := initial_valid (fun r hr => ⟨(hS r hr).1, (hS r hr).2.1⟩)
    h281 hclosed hsquare (fun c hc => (hspecial c hc).2) hthree hq h127 hqcase
  have hw := original_window (fun r hr => (hS r hr).1.pos) hlower hupper
  have hw' : InWindow (initialNumerator q) (initialDenominator q) ((S.erase 281).erase q) :=
    (hw.erase h281 (by decide)).erase hq (hS q hqS).1.pos
  have hlo (r : ℕ) (hr : r ∈ (S.erase 281).erase q) : 281 < r :=
    lt_of_le_of_ne (hS r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2.1
      (Ne.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1)
  rcases hqcase with rfl | rfl
  · exact search_sound search761 v (by decide) hlo hw'
  · exact search_sound search1523 v (by decide) hlo hw'
