import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1
import Mathlib.Data.List.Sort

/-!
Split the eight-prime case by the second prime. Prime-power abundancy and the
least possible prime suffix bound the first few primes. Primitive abundance
rules out small abundant divisors and forces gaps after nearly perfect cores.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1

open scoped BigOperators
open ArithmeticFunction

private def powerIndex (p e : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e

private def ceiling (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem ceiling_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ ceiling p := by
  have h : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  unfold ceiling
  exact div_nonneg (by positivity) (sub_nonneg.mpr h)

private theorem ceiling_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    ceiling q ≤ ceiling p := by
  have ppos : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  have qpos : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have pq : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [ceiling, ceiling, div_le_div_iff₀ (sub_pos.mpr qpos) (sub_pos.mpr ppos)]
  nlinarith only [pq]

private theorem powerIndex_le_ceiling {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerIndex p e ≤ ceiling p := by
  have ppos : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hone : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  rw [powerIndex, ceiling, div_le_div_iff₀ (pow_pos ppos _) (sub_pos.mpr hone),
    geom_sum_mul, pow_succ]
  nlinarith

private theorem powerIndex_nonneg (p e : ℕ) : 0 ≤ powerIndex p e := by
  unfold powerIndex
  positivity

private theorem tailIndex_nonneg (n : ℕ) (ps : List ℕ) :
    0 ≤ (ps.map fun p => powerIndex p (n.factorization p)).prod := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact powerIndex_nonneg _ _

private theorem tailBound (n : ℕ) {bs ps : List ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps) :
    (ps.map fun p => powerIndex p (n.factorization p)).prod ≤ (bs.map ceiling).prod := by
  induction h with
  | nil => simp
  | @cons b p bs ps hb _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul
      ((powerIndex_le_ceiling (hb.1.trans hb.2) _).trans (ceiling_antitone hb.1 hb.2))
      ih (tailIndex_nonneg n ps) (ceiling_nonneg hb.1)

private theorem sortedIndex {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex =
      ((n.primeFactors.sort).map fun p => powerIndex p (n.factorization p)).prod := by
  have castProduct : (n : ℚ) =
      ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [powerIndex, mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, Finset.prod_div_distrib]
  rw [← castProduct]

private abbrev indexProd (n : ℕ) (ps : List ℕ) : ℚ :=
  (ps.map fun p => powerIndex p (n.factorization p)).prod

private theorem consIndexBound {n p : ℕ} {ps : List ℕ} {a b : ℚ}
    (ha : powerIndex p (n.factorization p) ≤ a) (hb : indexProd n ps ≤ b) :
    indexProd n (p :: ps) ≤ a * b :=
  mul_le_mul ha hb (tailIndex_nonneg n ps) ((powerIndex_nonneg _ _).trans ha)

/-- A sorted list that contains every eligible smaller prime gives lower bounds on a suffix. -/
private theorem smallestPrefix {bs ps : List ℕ}
    (hbs : bs.Pairwise (· < ·)) (hps : ps.Pairwise (· < ·))
    (htwo : ∀ b ∈ bs, 2 ≤ b)
    (hcomplete : ∀ p ∈ ps, ∀ b ∈ bs, p < b → p ∈ bs)
    (hlen : ps.length ≤ bs.length) :
    List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) (bs.take ps.length) ps := by
  induction ps generalizing bs with
  | nil => simp
  | cons p ps ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      obtain ⟨hb, hbSort⟩ := List.pairwise_cons.mp hbs
      obtain ⟨hp, hpSort⟩ := List.pairwise_cons.mp hps
      have hbp : b ≤ p := by
        by_contra! hlt
        have hm := hcomplete p (by simp) b (by simp) hlt
        rcases List.mem_cons.mp hm with he | hm
        · omega
        · exact (not_lt_of_ge hlt.le) (hb p hm)
      rw [List.length_cons, List.take_succ_cons]
      refine .cons ⟨htwo b (by simp), hbp⟩ (ih hbSort hpSort ?_ ?_ ?_)
      · exact fun c hc => htwo c (List.mem_cons_of_mem _ hc)
      · intro p' hp' b' hb' hlt
        have hm := hcomplete p' (List.mem_cons_of_mem _ hp') b'
          (List.mem_cons_of_mem _ hb') hlt
        exact (List.mem_cons.mp hm).resolve_left (ne_of_gt (hbp.trans_lt (hp _ hp')))
      · simpa using hlen

private def boundedPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
    61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private theorem boundedPrimes_eq :
    (List.range 120).filter (fun p => decide p.Prime) = boundedPrimes := by decide +kernel

private def primesFrom (lo : ℕ) : List ℕ :=
  boundedPrimes.filter (fun p => decide (lo ≤ p))

private theorem mem_primesFrom {lo p : ℕ} : p ∈ primesFrom lo ↔ p < 120 ∧ lo ≤ p ∧ p.Prime := by
  simp only [primesFrom, ← boundedPrimes_eq, List.mem_filter, List.mem_range, decide_eq_true_eq]
  tauto

private theorem lowerTail {lo : ℕ} {ps : List ℕ}
    (hps : ps.Pairwise (· < ·)) (hprime : ∀ p ∈ ps, p.Prime) (hlo : ∀ p ∈ ps, lo ≤ p)
    (hlen : ps.length ≤ (primesFrom lo).length) :
    List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) ((primesFrom lo).take ps.length) ps := by
  have hsort : (primesFrom lo).Pairwise (· < ·) := by
    rw [primesFrom, ← boundedPrimes_eq]
    exact (List.pairwise_lt_range.filter _).filter _
  refine smallestPrefix hsort hps (fun b hb => (mem_primesFrom.mp hb).2.2.two_le) ?_ hlen
  exact fun p hp b hb hlt =>
    mem_primesFrom.mpr ⟨hlt.trans (mem_primesFrom.mp hb).1, hlo p hp, hprime p hp⟩

private theorem sortPairwise {n : ℕ} {ps : List ℕ} (h : n.primeFactors.sort = ps) :
    ps.Pairwise (· < ·) :=
  h ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)

private theorem sortMem {n p : ℕ} {ps : List ℕ} (h : n.primeFactors.sort = ps) (hp : p ∈ ps) :
    p ∈ n.primeFactors := by
  rw [← Finset.mem_sort (r := (· ≤ ·)), h]
  exact hp

private theorem tailPairwise {n : ℕ} {pre ps : List ℕ} (h : n.primeFactors.sort = pre ++ ps) :
    ps.Pairwise (· < ·) :=
  (List.pairwise_append.mp (sortPairwise h)).2.1

private theorem tailLength {n : ℕ} {pre ps : List ℕ} (hc : n.primeFactors.card = 8)
    (hs : n.primeFactors.sort = pre ++ ps) : ps.length = 8 - pre.length := by
  have hlen : n.primeFactors.sort.length = 8 := by simpa using hc
  rw [hs, List.length_append] at hlen
  omega

private abbrev TailTest (k lo : ℕ) (a : ℚ) : Prop :=
  k ≤ (primesFrom lo).length ∧ a * (((primesFrom lo).take k).map ceiling).prod ≤ 2

private theorem head_le {n p cap : ℕ} {pre ps : List ℕ} {idx : ℚ}
    (ha : n.Abundant) (hc : n.primeFactors.card = 8)
    (hs : n.primeFactors.sort = pre ++ (p :: ps)) (hpre : indexProd n pre ≤ idx)
    (htest : TailTest (8 - pre.length) (cap + 1) idx) : p ≤ cap := by
  by_contra! hgt
  have hpair := tailPairwise hs
  have hlen := tailLength hc hs
  have hlo : ∀ b ∈ p :: ps, cap + 1 ≤ b := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact (Nat.succ_le_of_lt hgt).trans ((List.pairwise_cons.mp hpair).1 b hb).le
  have hrel := lowerTail hpair
    (fun b hb => Nat.prime_of_mem_primeFactors (sortMem hs (List.mem_append_right _ hb))) hlo
    (by rw [hlen]; exact htest.1)
  have hindex := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [sortedIndex ha.pos.ne', hs, List.map_append, List.prod_append] at hindex
  have hbound := mul_le_mul hpre (tailBound n hrel)
    (tailIndex_nonneg n _) ((tailIndex_nonneg n _).trans hpre)
  rw [hlen] at hbound
  exact (not_le_of_gt (hindex.trans_le hbound)) htest.2

private theorem withHeadThree {n : ℕ} (ho : Odd n) (hn : n ≠ 0) (h3 : 3 ∣ n)
    (hc : n.primeFactors.card = 8) :
    ∃ q r s t ps, n.primeFactors.sort = [3, q, r, s, t] ++ ps := by
  have hlen : n.primeFactors.sort.length = 8 := by simpa using hc
  obtain ⟨p, l, hp, hl⟩ := List.length_eq_succ_iff.mp hlen
  have h3mem : 3 ∈ p :: l := by
    rw [hp, Finset.mem_sort]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩
  have hpmem := sortMem hp.symm (List.mem_cons_self (a := p) (l := l))
  have hp3 : 3 ≤ p := by
    have := (Nat.prime_of_mem_primeFactors hpmem).two_le
    obtain ⟨a, ha⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpmem)
    omega
  have hp_eq : p = 3 := by
    rcases List.mem_cons.mp h3mem with h | h
    · exact h.symm
    · exact False.elim ((not_lt_of_ge hp3) ((List.pairwise_cons.mp (sortPairwise hp.symm)).1 3 h))
  obtain ⟨q, l, hq, hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨r, l, hr, hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨s, l, hs, hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨t, ps, ht, _⟩ := List.length_eq_succ_iff.mp hl
  exact ⟨q, r, s, t, ps, by rw [← hp, hp_eq, ← hq, ← hr, ← hs, ← ht]; rfl⟩

private def bucketIndex (p cap bucket : ℕ) : ℚ :=
  if bucket < cap then powerIndex p bucket else ceiling p

private theorem powerIndex_le_bucket {p : ℕ} (hp : 2 ≤ p) (cap e : ℕ) :
    powerIndex p e ≤ bucketIndex p cap (min e cap) := by
  by_cases h : e < cap
  · simp [bucketIndex, min_eq_left h.le, h]
  · simpa [bucketIndex, min_eq_right (Nat.le_of_not_gt h)] using powerIndex_le_ceiling hp e

private def bucketCapFive (a b : ℕ) : ℕ :=
  match a, b with
  | 1, 1 => 17
  | 1, 2 => 19
  | 1, _ => 23
  | 2, 1 => 31
  | 2, 2 => 43
  | 2, _ => 47
  | 3, 1 => 41
  | 3, 2 => 59
  | 3, _ => 67
  | 4, 1 => 43
  | 4, 2 => 67
  | 4, _ => 73
  | _, 1 => 43
  | _, 2 => 71
  | _, _ => 79

private def bucketCapSeven (a b : ℕ) : ℕ :=
  match a, b with
  | 1, 1 => 13
  | 1, _ => 17
  | 2, 1 => 19
  | 2, _ => 23
  | 3, 1 => 23
  | _, 1 => 29
  | _, _ => 31

/-- Third-prime ceiling when the first two primes are three and five. -/
private def thirdCapFive (e₃ e₅ : ℕ) : ℕ := bucketCapFive (min e₃ 5) (min e₅ 3)

/-- Third-prime ceiling when the first two primes are three and seven. -/
private def thirdCapSeven (e₃ e₇ : ℕ) : ℕ := bucketCapSeven (min e₃ 5) (min e₇ 2)

private theorem fiveTableCheck (a b : ℕ) (ha₁ : 1 ≤ a) (ha₅ : a ≤ 5)
    (hb₁ : 1 ≤ b) (hb₃ : b ≤ 3) :
    TailTest 6 (bucketCapFive a b + 1) (bucketIndex 3 5 a * bucketIndex 5 3 b) := by
  interval_cases a <;> interval_cases b <;> decide +kernel

private theorem sevenTableCheck (a b : ℕ) (ha₁ : 1 ≤ a) (ha₅ : a ≤ 5)
    (hb₁ : 1 ≤ b) (hb₂ : b ≤ 2) :
    TailTest 6 (bucketCapSeven a b + 1) (bucketIndex 3 5 a * bucketIndex 7 2 b) := by
  interval_cases a <;> interval_cases b <;> decide +kernel

private theorem valuation_pos {n p : ℕ} {l : List ℕ} (hn : n ≠ 0) (hs : n.primeFactors.sort = l)
    (h : p ∈ l) : 0 < n.factorization p := by
  have hp := sortMem hs h
  exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)

private theorem boundFive {n r : ℕ} {ps : List ℕ} (ha : n.Abundant)
    (hc : n.primeFactors.card = 8) (hs : n.primeFactors.sort = [3, 5] ++ (r :: ps)) :
    r ≤ thirdCapFive (n.factorization 3) (n.factorization 5) := by
  have h3 := valuation_pos ha.pos.ne' hs (p := 3) (by simp)
  have h5 := valuation_pos ha.pos.ne' hs (p := 5) (by simp)
  let a := min (n.factorization 3) 5
  let b := min (n.factorization 5) 3
  have ha' : 1 ≤ a ∧ a ≤ 5 := ⟨le_min h3 (by decide), min_le_right _ _⟩
  have hb' : 1 ≤ b ∧ b ≤ 3 := ⟨le_min h5 (by decide), min_le_right _ _⟩
  apply head_le ha hc hs (idx := bucketIndex 3 5 a * bucketIndex 5 3 b)
  · apply consIndexBound (powerIndex_le_bucket (by decide) 5 _)
    simpa [indexProd, b] using powerIndex_le_bucket (p := 5) (by decide) 3 (n.factorization 5)
  · exact fiveTableCheck a b ha'.1 ha'.2 hb'.1 hb'.2

private theorem boundSeven {n r : ℕ} {ps : List ℕ} (ha : n.Abundant)
    (hc : n.primeFactors.card = 8) (hs : n.primeFactors.sort = [3, 7] ++ (r :: ps)) :
    r ≤ thirdCapSeven (n.factorization 3) (n.factorization 7) := by
  have h3 := valuation_pos ha.pos.ne' hs (p := 3) (by simp)
  have h7 := valuation_pos ha.pos.ne' hs (p := 7) (by simp)
  let a := min (n.factorization 3) 5
  let b := min (n.factorization 7) 2
  have ha' : 1 ≤ a ∧ a ≤ 5 := ⟨le_min h3 (by decide), min_le_right _ _⟩
  have hb' : 1 ≤ b ∧ b ≤ 2 := ⟨le_min h7 (by decide), min_le_right _ _⟩
  apply head_le ha hc hs (idx := bucketIndex 3 5 a * bucketIndex 7 2 b)
  · apply consIndexBound (powerIndex_le_bucket (by decide) 5 _)
    simpa [indexProd, b] using powerIndex_le_bucket (p := 7) (by decide) 2 (n.factorization 7)
  · exact sevenTableCheck a b ha'.1 ha'.2 hb'.1 hb'.2

private theorem prefixBoundTwo {n q : ℕ} {a : ℚ}
    (h3 : powerIndex 3 (n.factorization 3) ≤ a) (hq : 2 ≤ q) :
    indexProd n [3, q] ≤ a * ceiling q := by
  apply consIndexBound h3
  simpa [indexProd] using powerIndex_le_ceiling hq (n.factorization q)

private theorem prefixBoundThree {n q r : ℕ} {a : ℚ}
    (h3 : powerIndex 3 (n.factorization 3) ≤ a) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    indexProd n [3, q, r] ≤ a * (ceiling q * ceiling r) := by
  apply consIndexBound h3
  apply consIndexBound (powerIndex_le_ceiling hq _)
  simpa [indexProd] using powerIndex_le_ceiling hr (n.factorization r)

private theorem prefixBoundFour {n q r s : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    indexProd n [3, q, r, s] ≤ ceiling 3 * (ceiling q * (ceiling r * ceiling s)) := by
  apply consIndexBound (powerIndex_le_ceiling (by decide) _)
  apply consIndexBound (powerIndex_le_ceiling hq _)
  apply consIndexBound (powerIndex_le_ceiling hr _)
  simpa [indexProd] using powerIndex_le_ceiling hs (n.factorization s)

private theorem head_lt_next {n p q : ℕ} {pre ps : List ℕ}
    (hs : n.primeFactors.sort = pre ++ (p :: q :: ps)) : p < q :=
  (List.pairwise_cons.mp (tailPairwise hs)).1 q (by simp)

private theorem secondCandidates {n q : ℕ} {ps : List ℕ}
    (ha : n.Abundant) (hc : n.primeFactors.card = 8)
    (hs : n.primeFactors.sort = 3 :: q :: ps) : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (sortMem hs (by simp))
  have hlo := head_lt_next (pre := []) (p := 3) (q := q) hs
  have hhi : q ≤ 13 := head_le (pre := [3]) (ps := ps) ha hc hs
    (by simpa [indexProd] using powerIndex_le_ceiling (p := 3) (by decide) (n.factorization 3))
    (by decide +kernel)
  interval_cases q <;> first | decide | norm_num at hq

private theorem threeValAtLeastTwo {n q r : ℕ} {ps : List ℕ}
    (ha : n.Abundant) (hc : n.primeFactors.card = 8)
    (hs : n.primeFactors.sort = 3 :: q :: r :: ps) (hq : q = 11 ∨ q = 13) :
    2 ≤ n.factorization 3 := by
  have hv := valuation_pos ha.pos.ne' hs (p := 3) (by simp)
  by_contra! h
  have h3 : n.factorization 3 = 1 := by omega
  have hpre : indexProd n [3] ≤ powerIndex 3 1 := by simp [indexProd, h3]
  have hq' : q ≤ 7 := head_le (pre := [3]) (ps := r :: ps) ha hc hs hpre (by decide +kernel)
  omega

private theorem boundEleven {n r s : ℕ} {ps : List ℕ}
    (ha : n.Abundant) (hc : n.primeFactors.card = 8)
    (hs : n.primeFactors.sort = 3 :: 11 :: r :: s :: ps) :
    (r = 13 ∨ r = 17 ∨ r = 19) ∧ s ≤ (if r = 13 then 37 else 29) ∧
      (n.factorization 3 = 2 → (r = 13 ∧ s ≤ 23) ∨ (r = 17 ∧ s = 19)) := by
  have ht3 : powerIndex 3 (n.factorization 3) ≤ ceiling 3 := powerIndex_le_ceiling (by decide) _
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (sortMem hs (by simp))
  have hrl := head_lt_next (pre := [3]) (p := 11) (q := r) hs
  have hsl := head_lt_next (pre := [3, 11]) (p := r) (q := s) hs
  have hsh := Nat.prime_of_mem_primeFactors (sortMem hs (p := s) (by simp))
  have hr19 : r ≤ 19 := head_le (pre := [3, 11]) (ps := s :: ps) ha hc hs
    (prefixBoundTwo ht3 (by decide)) (by decide +kernel)
  have hrcases : r = 13 ∨ r = 17 ∨ r = 19 := by
    interval_cases r <;> first | decide | norm_num at hrp
  refine ⟨hrcases, ?_, ?_⟩
  · rcases hrcases with rfl | rfl | rfl
    · exact head_le (pre := [3, 11, 13]) (ps := ps) ha hc hs
        (prefixBoundThree ht3 (by decide) (by decide)) (by decide +kernel)
    · exact head_le (pre := [3, 11, 17]) (ps := ps) ha hc hs
        (prefixBoundThree ht3 (by decide) (by decide)) (by decide +kernel)
    · exact head_le (pre := [3, 11, 19]) (ps := ps) ha hc hs
        (prefixBoundThree ht3 (by decide) (by decide)) (by decide +kernel)
  · intro he
    have h3 : powerIndex 3 (n.factorization 3) ≤ powerIndex 3 2 := by simp [he]
    have hr17 : r ≤ 17 := head_le (pre := [3, 11]) (ps := s :: ps) ha hc hs
      (prefixBoundTwo h3 (by decide)) (by decide +kernel)
    rcases (show r = 13 ∨ r = 17 by omega) with rfl | rfl
    · exact Or.inl ⟨rfl, head_le (pre := [3, 11, 13]) (ps := ps) ha hc hs
        (prefixBoundThree h3 (by decide) (by decide)) (by decide +kernel)⟩
    · have h19 : s ≤ 19 := head_le (pre := [3, 11, 17]) (ps := ps) ha hc hs
        (prefixBoundThree h3 (by decide) (by decide)) (by decide +kernel)
      right
      refine ⟨rfl, ?_⟩
      interval_cases s <;> first | rfl | norm_num at hsh

private theorem boundThirteen {n r s t : ℕ} {ps : List ℕ}
    (ha : n.Abundant) (hc : n.primeFactors.card = 8)
    (hs : n.primeFactors.sort = 3 :: 13 :: r :: s :: t :: ps)
    (he : 2 ≤ n.factorization 3) :
    ((r = 17 ∧ s = 19) ∨ (r = 17 ∧ s = 23) ∨ (r = 19 ∧ s = 23)) ∧
      t ≤ (if r = 19 then 29 else if s = 23 then 31 else 37) ∧
      (r = 19 → 4 ≤ n.factorization 3) ∧
      (n.factorization 3 = 2 ∨
        (n.factorization 3 = 3 ∧ n.factorization 13 = 1) → s = 19) := by
  have ht3 : powerIndex 3 (n.factorization 3) ≤ ceiling 3 := powerIndex_le_ceiling (by decide) _
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (sortMem hs (by simp))
  have hsp : s.Prime := Nat.prime_of_mem_primeFactors (sortMem hs (by simp))
  have hrl := head_lt_next (pre := [3]) (p := 13) (q := r) hs
  have hsl := head_lt_next (pre := [3, 13]) (p := r) (q := s) hs
  have hr19 : r ≤ 19 := head_le (pre := [3, 13]) (ps := s :: t :: ps) ha hc hs
    (prefixBoundTwo ht3 (by decide)) (by decide +kernel)
  have hre : r = 17 ∨ r = 19 := by
    interval_cases r <;> first | decide | norm_num at hrp
  have hs23 : s ≤ 23 := by
    rcases hre with rfl | rfl
    · exact head_le (pre := [3, 13, 17]) (ps := t :: ps) ha hc hs
        (prefixBoundThree ht3 (by decide) (by decide)) (by decide +kernel)
    · exact head_le (pre := [3, 13, 19]) (ps := t :: ps) ha hc hs
        (prefixBoundThree ht3 (by decide) (by decide)) (by decide +kernel)
  have hse : s = 19 ∨ s = 23 := by
    have : 17 < s := by omega
    interval_cases s <;> first | decide | norm_num at hsp
  have hcases : (r = 17 ∧ s = 19) ∨ (r = 17 ∧ s = 23) ∨ (r = 19 ∧ s = 23) := by omega
  have he3 : r = 19 → 4 ≤ n.factorization 3 := by
    rintro rfl
    by_contra! h
    rcases (show n.factorization 3 = 2 ∨ n.factorization 3 = 3 by omega) with h2 | h3
    · have h3idx : powerIndex 3 (n.factorization 3) ≤ powerIndex 3 2 := by simp [h2]
      have := head_le (pre := [3, 13]) (p := 19) (cap := 17) (ps := s :: t :: ps) ha hc hs
        (prefixBoundTwo h3idx (by decide)) (by decide +kernel)
      omega
    · have h3idx : powerIndex 3 (n.factorization 3) ≤ powerIndex 3 3 := by simp [h3]
      have := head_le (pre := [3, 13]) (p := 19) (cap := 17) (ps := s :: t :: ps) ha hc hs
        (prefixBoundTwo h3idx (by decide)) (by decide +kernel)
      omega
  refine ⟨hcases, ?_, he3, ?_⟩
  · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact head_le (pre := [3, 13, 17, 19]) (ps := ps) ha hc hs
        (prefixBoundFour (by decide) (by decide) (by decide)) (by decide +kernel)
    · exact head_le (pre := [3, 13, 17, 23]) (ps := ps) ha hc hs
        (prefixBoundFour (by decide) (by decide) (by decide)) (by decide +kernel)
    · exact head_le (pre := [3, 13, 19, 23]) (ps := ps) ha hc hs
        (prefixBoundFour (by decide) (by decide) (by decide)) (by decide +kernel)
  · intro hx
    have hr17 : r = 17 := by
      rcases hre with h | h
      · exact h
      · have := he3 h
        omega
    subst r
    rcases hx with h2 | ⟨h3, h13⟩
    · have h3idx : powerIndex 3 (n.factorization 3) ≤ powerIndex 3 2 := by simp [h2]
      have h19 : s ≤ 19 := head_le (pre := [3, 13, 17]) (ps := t :: ps) ha hc hs
        (prefixBoundThree h3idx (by decide) (by decide)) (by decide +kernel)
      omega
    · have hpre : indexProd n [3, 13, 17] ≤
          powerIndex 3 3 * (powerIndex 13 1 * ceiling 17) := by
        apply consIndexBound (by simp [h3])
        apply consIndexBound (by simp [h13])
        simpa [indexProd] using powerIndex_le_ceiling (p := 17) (by decide) (n.factorization 17)
      have h19 : s ≤ 19 := head_le (pre := [3, 13, 17]) (ps := t :: ps) ha hc hs
        hpre (by decide +kernel)
      omega

private theorem tailProductLower {n : ℕ} {bs ps : List ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps)
    (hpos : ∀ p ∈ ps, 0 < n.factorization p) :
    bs.prod ≤ (ps.map fun p => p ^ n.factorization p).prod := by
  induction h with
  | nil => simp
  | @cons b p bs ps hb _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (hb.2.trans (Nat.le_self_pow (hpos p (by simp)).ne' p))
      (ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)))

private abbrev SizeTest (q cap₃ capq : ℕ) : Prop :=
  6 ≤ (primesFrom (q + 1)).length ∧
  10 ^ 21 ≤ 3 ^ (cap₃ + 1) * (q * ((primesFrom (q + 1)).take 6).prod) ∧
  10 ^ 21 ≤ 3 * (q ^ (capq + 1) * ((primesFrom (q + 1)).take 6).prod)

private theorem exponentBounds {n q cap₃ capq : ℕ} {ps : List ℕ}
    (ha : n.Abundant) (hsz : n < 10 ^ 21) (hc : n.primeFactors.card = 8)
    (hs : n.primeFactors.sort = [3, q] ++ ps) (htest : SizeTest q cap₃ capq) :
    n.factorization 3 ≤ cap₃ ∧ n.factorization q ≤ capq := by
  have hn := ha.pos.ne'
  have hlen : ps.length = 6 := tailLength hc hs
  have hsPair := sortPairwise hs
  have hsRel := List.pairwise_append.mp hsPair
  have hrel := lowerTail hsRel.2.1
    (fun p hp => Nat.prime_of_mem_primeFactors (sortMem hs (List.mem_append_right _ hp)))
    (fun p hp => Nat.succ_le_of_lt (hsRel.2.2 q (by simp) p hp))
    (by rw [hlen]; exact htest.1)
  have htail := tailProductLower (n := n) hrel
    (fun p hp => valuation_pos hn hs (List.mem_append_right _ hp))
  rw [hlen] at htail
  have h3 := valuation_pos hn hs (p := 3) (by simp)
  have hq := valuation_pos hn hs (p := q) (by simp)
  have hqp := Nat.prime_of_mem_primeFactors (sortMem hs (p := q) (by simp))
  have hprod : 3 ^ n.factorization 3 *
      (q ^ n.factorization q * (ps.map fun p => p ^ n.factorization p).prod) = n := by
    have hh := Nat.prod_primeFactors_pow_factorization hn
    rw [← Finset.sort_toFinset (r := (· ≤ ·)) n.primeFactors,
      List.prod_toFinset _ (Finset.sort_nodup _ _), hs] at hh
    simpa using hh.symm
  constructor
  · by_contra! hv
    have hm := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_of_lt hv))
      (Nat.mul_le_mul (Nat.le_self_pow hq.ne' q) htail)
    exact (not_le_of_gt hsz) (htest.2.1.trans (hm.trans_eq hprod))
  · by_contra! hv
    have hm := Nat.mul_le_mul (Nat.le_self_pow h3.ne' 3)
      (Nat.mul_le_mul (Nat.pow_le_pow_right hqp.pos (Nat.succ_le_of_lt hv)) htail)
    exact (not_le_of_gt hsz) (htest.2.2.trans (hm.trans_eq hprod))

private theorem smallSupportDeficient {n d : ℕ} (ha : n.Abundant)
    (hprim : ∀ k ∈ n.properDivisors, k.Deficient) (hc : n.primeFactors.card = 8)
    (hd : d ∣ n) (hdc : d.primeFactors.card < 8) : sigma 1 d < 2 * d := by
  have hne : d ≠ n := by
    intro he
    simp [he, hc] at hdc
  have hdlt := lt_of_le_of_ne (Nat.le_of_dvd ha.pos hd) hne
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hdlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private theorem sigmaPrimeMul {m p : ℕ} (hp : p.Prime) (hcop : m.Coprime p) :
    sigma 1 (m * p) = sigma 1 m * (p + 1) := by
  have hsig := sigma_one_apply_prime_pow (i := 1) hp
  simp [Finset.sum_range_succ, add_comm] at hsig
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig]

/-- Multiplying a deficient core by a further prime forces a lower bound on that prime. -/
private theorem deficiencyGap {n m p S D : ℕ} (ha : n.Abundant)
    (hprim : ∀ k ∈ n.properDivisors, k.Deficient) (hc : n.primeFactors.card = 8)
    (hm0 : m ≠ 0) (hmc : m.primeFactors.card < 7)
    (hm : m ∣ n) (hp : p.Prime) (hpd : p ∣ n) (hcop : m.Coprime p)
    (hS : sigma 1 m = S) (hD : 2 * m = S + D) : S < p * D := by
  have hd := hcop.mul_dvd_of_dvd_of_dvd hm hpd
  have hcard : (m * p).primeFactors.card < 8 := by
    rw [Nat.primeFactors_mul hm0 hp.ne_zero, hp.primeFactors]
    have h := Finset.card_union_le m.primeFactors ({p} : Finset ℕ)
    simp only [Finset.card_singleton] at h
    omega
  have hdef := smallSupportDeficient ha hprim hc hd hcard
  rw [sigmaPrimeMul hp hcop, hS] at hdef
  have heq : 2 * (m * p) = (S + D) * p := by rw [← hD, mul_assoc]
  nlinarith only [heq, hdef]

private theorem coprimeOfLarger {m p bound : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hbound : ∀ q ∈ m.primeFactors, q ≤ bound) (hlt : bound < p) : m.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).mpr
    (fun hd => (not_le_of_gt hlt) (hbound p (Nat.mem_primeFactors.mpr ⟨hp, hd, hm⟩)))).symm

private theorem sigma315 : sigma 1 315 = 624 := by
  rw [show (315 : ℕ) = (3 ^ 2 * 5) * 7 by decide]
  rw [sigmaPrimeMul (by decide) (by decide), sigmaPrimeMul (by decide) (by decide),
    sigma_one_apply_prime_pow Nat.prime_three]
  norm_num [Finset.sum_range_succ]

private theorem fivePrimitive {n : ℕ} (ha : n.Abundant)
    (hprim : ∀ k ∈ n.properDivisors, k.Deficient) (hc : n.primeFactors.card = 8)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) :
    n.factorization 3 ≤ 2 ∧
      (2 ≤ n.factorization 3 → n.factorization 5 = 1 ∧ n.factorization 7 = 1 ∧
        ∀ p ∈ n.primeFactors, 7 < p → 104 < p) := by
  have hn := ha.pos.ne'
  have h35 : 35 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 7) h5 h7
  refine ⟨?_, fun hv => ?_⟩
  · by_contra! h
    have h27 : 27 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 3) hn).mpr h
    have hd : 945 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 27 35) h27 h35
    have hdef := smallSupportDeficient ha hprim hc hd (by decide +kernel)
    have hsig : sigma 1 945 = 1920 := by
      rw [show (945 : ℕ) = (3 ^ 3 * 5) * 7 by decide]
      rw [sigmaPrimeMul (by decide) (by decide), sigmaPrimeMul (by decide) (by decide),
        sigma_one_apply_prime_pow Nat.prime_three]
      norm_num [Finset.sum_range_succ]
    rw [hsig] at hdef
    omega
  · have h9 : 9 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) hn).mpr hv
    have h315 : 315 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 35) h9 h35
    have p5 : Nat.Prime 5 := by decide
    have p7 : Nat.Prime 7 := by decide
    refine ⟨?_, ?_, fun p hp hlt => ?_⟩
    · have hpos := p5.factorization_pos_of_dvd hn h5
      by_contra h'
      have h25 : 25 ∣ n := (p5.pow_dvd_iff_le_factorization (k := 2) hn).mpr (by omega)
      have h225 : 225 ∣ n :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 25) h9 h25
      have hd : 1575 ∣ n :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 225 7) h225 h7
      have hdef := smallSupportDeficient ha hprim hc hd (by decide +kernel)
      have hsig : sigma 1 1575 = 3224 := by
        rw [show (1575 : ℕ) = (3 ^ 2 * 5 ^ 2) * 7 by decide]
        rw [sigmaPrimeMul p7 (by decide),
          isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (5 ^ 2)),
          sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow p5]
        norm_num [Finset.sum_range_succ]
      rw [hsig] at hdef
      omega
    · have hpos := p7.factorization_pos_of_dvd hn h7
      by_contra h'
      have h49 : 49 ∣ n := (p7.pow_dvd_iff_le_factorization (k := 2) hn).mpr (by omega)
      have h45 : 45 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 5) h9 h5
      have hd : 2205 ∣ n :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 45 49) h45 h49
      have hdef := smallSupportDeficient ha hprim hc hd (by decide +kernel)
      have hsig : sigma 1 2205 = 4446 := by
        rw [show (2205 : ℕ) = (3 ^ 2 * 5) * 7 ^ 2 by decide]
        rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2 * 5) (7 ^ 2)),
          sigmaPrimeMul p5 (by decide), sigma_one_apply_prime_pow Nat.prime_three,
          sigma_one_apply_prime_pow p7]
        norm_num [Finset.sum_range_succ]
      rw [hsig] at hdef
      omega
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have hcop := coprimeOfLarger (m := 315) (by decide) hp' (by decide +kernel) hlt
      have h := deficiencyGap ha hprim hc (by decide) (by decide +kernel) h315 hp'
        (Nat.dvd_of_mem_primeFactors hp) hcop sigma315 (D := 6) (by decide)
      omega

private theorem fiveElevenGap {n : ℕ} (ha : n.Abundant)
    (hprim : ∀ k ∈ n.properDivisors, k.Deficient) (hc : n.primeFactors.card = 8)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n) :
    ∀ p ∈ n.primeFactors, 11 < p → 384 < p := by
  have h15 : 15 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 5) h3 h5
  have h105 : 105 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 15 7) h15 h7
  have hm : 1155 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 105 11) h105 h11
  have hsig : sigma 1 1155 = 2304 := by
    rw [show (1155 : ℕ) = ((3 * 5) * 7) * 11 by decide]
    rw [sigmaPrimeMul (by decide) (by decide), sigmaPrimeMul (by decide) (by decide),
      sigmaPrimeMul (by decide) (by decide)]
    have h := sigma_one_apply_prime_pow (i := 1) Nat.prime_three
    norm_num [Finset.sum_range_succ] at h
    omega
  intro p hp hlt
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hcop := coprimeOfLarger (m := 1155) (by decide) hp' (by decide +kernel) hlt
  have h := deficiencyGap ha hprim hc (by decide) (by decide +kernel) hm hp'
    (Nat.dvd_of_mem_primeFactors hp) hcop hsig (D := 6) (by decide)
  omega

private theorem sevenPrimitive {n : ℕ} (ha : n.Abundant)
    (hprim : ∀ k ∈ n.properDivisors, k.Deficient) (hc : n.primeFactors.card = 8)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) (h13 : 13 ∣ n) :
    n.factorization 3 ≤ 3 ∧
      (2 ≤ n.factorization 3 → ∀ p ∈ n.primeFactors, 13 < p → 32 < p) ∧
      (3 ≤ n.factorization 3 → ∀ p ∈ n.primeFactors, 13 < p → 182 < p) := by
  have hn := ha.pos.ne'
  have h77 : 77 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 7 11) h7 h11
  have h1001 : 1001 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 77 13) h77 h13
  have hsig (e : ℕ) : sigma 1 (3 ^ e * 1001) = sigma 1 (3 ^ e) * 1344 := by
    have hcop := (show Nat.Coprime 3 1001 by decide).pow_left e
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
    rw [show (1001 : ℕ) = (7 * 11) * 13 by decide]
    rw [sigmaPrimeMul (by decide) (by decide), sigmaPrimeMul (by decide) (by decide)]
    have h := sigma_one_apply_prime_pow (i := 1) (show Nat.Prime 7 by decide)
    norm_num [Finset.sum_range_succ] at h
    rw [show sigma 1 7 = 8 from h]
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hv
    have h81 : 81 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 4) hn).mpr hv
    have h81081 : 81081 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 81 1001) h81 h1001
    have hdef := smallSupportDeficient ha hprim hc h81081 (by decide +kernel)
    rw [show (81081 : ℕ) = 3 ^ 4 * 1001 by decide] at hdef
    rw [hsig, sigma_one_apply_prime_pow Nat.prime_three] at hdef
    norm_num [Finset.sum_range_succ] at hdef
  · intro hv p hp hlt
    have h9 : 9 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) hn).mpr hv
    have hm : 9009 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 1001) h9 h1001
    have hmS : sigma 1 9009 = 17472 := by
      rw [show (9009 : ℕ) = 3 ^ 2 * 1001 by decide]
      rw [hsig, sigma_one_apply_prime_pow Nat.prime_three]
      norm_num [Finset.sum_range_succ]
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hcop := coprimeOfLarger (m := 9009) (by decide) hp' (by decide +kernel) hlt
    have h := deficiencyGap ha hprim hc (by decide) (by decide +kernel) hm hp'
      (Nat.dvd_of_mem_primeFactors hp) hcop hmS (D := 546) (by decide)
    omega
  · intro hv p hp hlt
    have h27 : 27 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 3) hn).mpr hv
    have hm : 27027 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 27 1001) h27 h1001
    have hmS : sigma 1 27027 = 53760 := by
      rw [show (27027 : ℕ) = 3 ^ 3 * 1001 by decide]
      rw [hsig, sigma_one_apply_prime_pow Nat.prime_three]
      norm_num [Finset.sum_range_succ]
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hcop := coprimeOfLarger (m := 27027) (by decide) hp' (by decide +kernel) hlt
    have h := deficiencyGap ha hprim hc (by decide) (by decide +kernel) hm hp'
      (Nat.dvd_of_mem_primeFactors hp) hcop hmS (D := 294) (by decide)
    omega

/-- The second prime is five. The third-prime cap uses both leading exponents. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.primeFactors.card = 8 →
    n.primeFactors.sort = 3 :: 5 :: r :: ps →
    n.factorization 3 ≤ 28 → n.factorization 5 ≤ 19 →
    r ≤ (match min (n.factorization 3) 5, min (n.factorization 5) 3 with
      | 1, 1 => 17 | 1, 2 => 19 | 1, _ => 23
      | 2, 1 => 31 | 2, 2 => 43 | 2, _ => 47
      | 3, 1 => 41 | 3, 2 => 59 | 3, _ => 67
      | 4, 1 => 43 | 4, 2 => 67 | 4, _ => 73
      | _, 1 => 43 | _, 2 => 71 | _, _ => 79) →
    (7 ∣ n → n.factorization 3 ≤ 2 ∧
      (2 ≤ n.factorization 3 → n.factorization 5 = 1 ∧ n.factorization 7 = 1 ∧
        ∀ p ∈ n.primeFactors, 7 < p → 104 < p)) →
    (7 ∣ n → 11 ∣ n → ∀ p ∈ n.primeFactors, 11 < p → 384 < p) →
    n.Pseudoperfect

/-- The second prime is seven. Having eleven and thirteen forces further gaps. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.primeFactors.card = 8 →
    n.primeFactors.sort = 3 :: 7 :: r :: ps →
    n.factorization 3 ≤ 26 → n.factorization 7 ≤ 15 →
    r ≤ (match min (n.factorization 3) 5, min (n.factorization 7) 2 with
      | 1, 1 => 13 | 1, _ => 17 | 2, 1 => 19 | 2, _ => 23
      | 3, 1 => 23 | _, 1 => 29 | _, _ => 31) →
    (11 ∣ n → 13 ∣ n → n.factorization 3 ≤ 3 ∧
      (2 ≤ n.factorization 3 → ∀ p ∈ n.primeFactors, 13 < p → 32 < p) ∧
      (3 ≤ n.factorization 3 → ∀ p ∈ n.primeFactors, 13 < p → 182 < p)) →
    n.Pseudoperfect

/-- The second prime is eleven, with three possible third primes. -/
def H3 : Prop :=
  ∀ (n r s : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.primeFactors.card = 8 →
    n.primeFactors.sort = 3 :: 11 :: r :: s :: ps →
    2 ≤ n.factorization 3 → n.factorization 3 ≤ 25 → n.factorization 11 ≤ 12 →
    (r = 13 ∨ r = 17 ∨ r = 19) → s ≤ (if r = 13 then 37 else 29) →
    (n.factorization 3 = 2 → (r = 13 ∧ s ≤ 23) ∨ (r = 17 ∧ s = 19)) →
    n.Pseudoperfect

/-- The second prime is thirteen, with three allowed pairs of successors. -/
def H4 : Prop :=
  ∀ (n r s t : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.primeFactors.card = 8 →
    n.primeFactors.sort = 3 :: 13 :: r :: s :: t :: ps →
    2 ≤ n.factorization 3 → n.factorization 3 ≤ 24 → n.factorization 13 ≤ 10 →
    ((r = 17 ∧ s = 19) ∨ (r = 17 ∧ s = 23) ∨ (r = 19 ∧ s = 23)) →
    t ≤ (if r = 19 then 29 else if s = 23 then 31 else 37) →
    (r = 19 → 4 ≤ n.factorization 3) →
    (n.factorization 3 = 2 ∨ (n.factorization 3 = 3 ∧ n.factorization 13 = 1) → s = 19) →
    n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H3 := by
  intro h1 h2 h3 h4 n hsize ho ha hprim hthree hc
  obtain ⟨q, r, s, t, ps, hs⟩ := withHeadThree ho ha.pos.ne' hthree hc
  rcases secondCandidates (ps := r :: s :: t :: ps) ha hc hs with rfl | rfl | rfl | rfl
  · have h5 : 5 ∣ n := Nat.dvd_of_mem_primeFactors (sortMem hs (by simp))
    obtain ⟨he3, he5⟩ := exponentBounds (q := 5) (ps := r :: s :: t :: ps)
      (cap₃ := 28) (capq := 19) ha hsize hc hs (by decide +kernel)
    exact h1 n r (s :: t :: ps) hsize ho ha hprim hc hs he3 he5
      (boundFive (ps := s :: t :: ps) ha hc hs) (fivePrimitive ha hprim hc h5)
      (fiveElevenGap ha hprim hc hthree h5)
  · have h7 : 7 ∣ n := Nat.dvd_of_mem_primeFactors (sortMem hs (by simp))
    obtain ⟨he3, he7⟩ := exponentBounds (q := 7) (ps := r :: s :: t :: ps)
      (cap₃ := 26) (capq := 15) ha hsize hc hs (by decide +kernel)
    exact h2 n r (s :: t :: ps) hsize ho ha hprim hc hs he3 he7
      (boundSeven (ps := s :: t :: ps) ha hc hs) (sevenPrimitive ha hprim hc h7)
  · have htwo := threeValAtLeastTwo (q := 11) (r := r) (ps := s :: t :: ps)
      ha hc hs (Or.inl rfl)
    obtain ⟨he3, he11⟩ := exponentBounds (q := 11) (ps := r :: s :: t :: ps)
      (cap₃ := 25) (capq := 12) ha hsize hc hs (by decide +kernel)
    obtain ⟨hr, hsb, hexp⟩ := boundEleven (ps := t :: ps) ha hc hs
    exact h3 n r s (t :: ps) hsize ho ha hprim hc hs htwo he3 he11 hr hsb hexp
  · have htwo := threeValAtLeastTwo (q := 13) (r := r) (ps := s :: t :: ps)
      ha hc hs (Or.inr rfl)
    obtain ⟨he3, he13⟩ := exponentBounds (q := 13) (ps := r :: s :: t :: ps)
      (cap₃ := 24) (capq := 10) ha hsize hc hs (by decide +kernel)
    obtain ⟨hpair, htb, hrex, hsex⟩ := boundThirteen (ps := ps) ha hc hs htwo
    exact h4 n r s t ps hsize ho ha hprim hc hs htwo he3 he13 hpair htb hrex hsex

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1
