import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1

/-!
Split the nine-prime case by the second prime. Consecutive primes give
abundancy ceilings and lower bounds on the number itself. Deficiency of
proper divisors gives additional restrictions when small primes divide n.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1

open scoped BigOperators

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

private def primesBetween (lo hi : ℕ) : List ℕ :=
  (List.range' lo (hi - lo)).filter fun p => decide p.Prime

private theorem mem_primesBetween {p lo hi : ℕ} :
    p ∈ primesBetween lo hi ↔ lo ≤ p ∧ p < hi ∧ p.Prime := by
  simp only [primesBetween, List.mem_filter, decide_eq_true_eq, List.mem_range', one_mul]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hp⟩
    exact ⟨by omega, by omega, hp⟩
  · rintro ⟨hlo, hhi, hp⟩
    exact ⟨⟨p - lo, by omega, by omega⟩, hp⟩

private theorem le_taken_primes : ∀ {bs ps : List ℕ},
    bs.Pairwise (· < ·) → ps.Pairwise (· < ·) →
    (∀ p ∈ ps, ∀ b ∈ bs, p < b → p ∈ bs) →
    ps.length ≤ bs.length → List.Forall₂ (· ≤ ·) (bs.take ps.length) ps
  | _, [], _, _, _, _ => .nil
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | b :: bs, p :: ps, hb, hp, hfull, hlen => by
    obtain ⟨hbs, hb'⟩ := List.pairwise_cons.mp hb
    obtain ⟨hps, hp'⟩ := List.pairwise_cons.mp hp
    have hbp : b ≤ p := by
      by_contra! hlt
      rcases List.mem_cons.mp (hfull p List.mem_cons_self b List.mem_cons_self hlt) with h | h
      · omega
      · exact (Nat.not_lt_of_ge hlt.le) (hbs _ h)
    refine .cons hbp (le_taken_primes hb' hp' ?_ (Nat.le_of_succ_le_succ hlen))
    intro q hq a ha hqa
    rcases List.mem_cons.mp (hfull q (List.mem_cons_of_mem _ hq) a
        (List.mem_cons_of_mem _ ha) hqa) with h | h
    · have := hps q hq
      omega
    · exact h

private theorem primeInSort {n p : ℕ} (hp : p ∈ n.primeFactors.sort) :
    p.Prime ∧ p ∣ n := by
  have hm : p ∈ n.primeFactors := by simpa using hp
  exact ⟨Nat.prime_of_mem_primeFactors hm, Nat.dvd_of_mem_primeFactors hm⟩

private theorem tailComparison {n p lo hi : ℕ} {front tail : List ℕ}
    (hs : n.primeFactors.sort = front ++ p :: tail)
    (hlo : lo ≤ p) (hlen : (p :: tail).length ≤ (primesBetween lo hi).length) :
    List.Forall₂ (· ≤ ·) ((primesBetween lo hi).take (p :: tail).length) (p :: tail) := by
  have hsorted := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [hs, List.pairwise_append] at hsorted
  refine le_taken_primes ((List.pairwise_lt_range' 1).filter _) hsorted.2.1 ?_ hlen
  intro q hq b hb hqb
  have hqlo : lo ≤ q := by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hlo
    · exact hlo.trans ((List.pairwise_cons.mp hsorted.2.1).1 q hq).le
  have hqp : q.Prime :=
    (primeInSort (by rw [hs]; exact List.mem_append_right front hq)).1
  exact mem_primesBetween.mpr ⟨hqlo, hqb.trans (mem_primesBetween.mp hb).2.1, hqp⟩

-- Fix an exponent where it is known, and use the geometric ceiling elsewhere.
private def exponentMatches (n : ℕ) (pe : ℕ × Option ℕ) : Prop :=
  match pe.2 with
  | none => True
  | some e => n.factorization pe.1 = e

private def indexBound (pe : ℕ × Option ℕ) : ℚ :=
  match pe.2 with
  | none => ceiling pe.1
  | some e => powerIndex pe.1 e

private def window (lo : ℕ) : List ℕ := primesBetween lo (lo + 64)

private def rejectsTail (front : List (ℕ × Option ℕ)) (lo : ℕ) : Bool :=
  let k := 9 - front.length
  let ps := window lo
  decide (k ≤ ps.length) &&
    decide ((front.map indexBound).prod * ((ps.take k).map ceiling).prod ≤ 2)

private theorem boundNextPrime {n p upper lo : ℕ} {front : List (ℕ × Option ℕ)}
    {tail : List ℕ} (ha : n.Abundant) (hc : n.primeFactors.card = 9)
    (hs : n.primeFactors.sort = front.map Prod.fst ++ p :: tail)
    (he : ∀ pe ∈ front, exponentMatches n pe)
    (hlo : upper < p → lo ≤ p)
    (hcheck : rejectsTail front lo = true) : p ≤ upper := by
  by_contra! hlarge
  have hlen := congrArg List.length hs
  simp only [Finset.length_sort, hc, List.length_append, List.length_map] at hlen
  have hk : 9 - front.length = (p :: tail).length := by omega
  simp only [rejectsTail, Bool.and_eq_true, decide_eq_true_eq, hk] at hcheck
  have hrel := tailComparison hs (hlo hlarge) hcheck.1
  have relate : ∀ {bs ps : List ℕ}, List.Forall₂ (· ≤ ·) bs ps →
      (∀ b ∈ bs, 2 ≤ b) → List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps := by
    intro bs ps h
    induction h with
    | nil => exact fun _ => .nil
    | @cons b p bs ps hb _ ih =>
      intro hsmall
      exact .cons ⟨hsmall b List.mem_cons_self, hb⟩ (ih fun x hx =>
        hsmall x (List.mem_cons_of_mem _ hx))
  have hrel := relate hrel fun b hb =>
    (mem_primesBetween.mp (List.mem_of_mem_take hb)).2.2.two_le
  have pointwise : ∀ pe ∈ front, powerIndex pe.1 (n.factorization pe.1) ≤ indexBound pe := by
    rintro ⟨q, e⟩ hpe
    cases e with
    | none =>
      have hq : q ∈ n.primeFactors.sort := by
        rw [hs]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(q, none), hpe, rfl⟩)
      exact powerIndex_le_ceiling (primeInSort hq).1.two_le _
    | some e =>
      have h := he (q, some e) hpe
      change n.factorization q = e at h
      simp [indexBound, h]
  have front_nonneg (l : List (ℕ × Option ℕ)) :
      0 ≤ (l.map fun pe => powerIndex pe.1 (n.factorization pe.1)).prod := by
    simpa only [List.map_map, Function.comp_def] using tailIndex_nonneg n (l.map Prod.fst)
  have compare : ∀ {l : List (ℕ × Option ℕ)},
      (∀ pe ∈ l, powerIndex pe.1 (n.factorization pe.1) ≤ indexBound pe) →
      (l.map fun pe => powerIndex pe.1 (n.factorization pe.1)).prod ≤
        (l.map indexBound).prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha := hl a List.mem_cons_self
      exact mul_le_mul ha (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (front_nonneg as) ((powerIndex_nonneg _ _).trans ha)
  have hfront := compare pointwise
  have hlargeIndex := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [sortedIndex ha.pos.ne', hs, List.map_append, List.prod_append, List.map_map] at hlargeIndex
  have hle := mul_le_mul hfront (tailBound n hrel) (tailIndex_nonneg n (p :: tail))
    ((front_nonneg front).trans hfront)
  exact (not_lt_of_ge (hle.trans hcheck.2)) hlargeIndex

private theorem capNextPrime {n p upper : ℕ} {front : List (ℕ × Option ℕ)}
    {tail : List ℕ} (ha : n.Abundant) (hc : n.primeFactors.card = 9)
    (hs : n.primeFactors.sort = front.map Prod.fst ++ p :: tail)
    (he : ∀ pe ∈ front, exponentMatches n pe)
    (hcheck : rejectsTail front (upper + 1) = true) : p ≤ upper :=
  boundNextPrime ha hc hs he (fun h => h) hcheck

private theorem tailProductLower {n q lo : ℕ} {qs : List ℕ}
    (hn : n ≠ 0) (hc : n.primeFactors.card = 9)
    (hs : n.primeFactors.sort = 3 :: q :: qs) (hlo : lo ≤ q)
    (hcheck : 8 ≤ (window lo).length) :
    3 ^ n.factorization 3 * ((window lo).take 8).prod ≤ n := by
  have hlen : (q :: qs).length = 8 := by
    have h := congrArg List.length hs
    simp only [Finset.length_sort, hc, List.length_cons] at h
    simp only [List.length_cons]
    omega
  have hrel := tailComparison (front := [3]) hs hlo (hlen.symm ▸ hcheck)
  rw [hlen] at hrel
  have hl : ((window lo).take 8).prod ≤ (q :: qs).prod := hrel.prod_le_prod'
  have ht : (q :: qs).prod ≤
      ((q :: qs).map fun p => p ^ n.factorization p).prod := by
    have h := List.prod_le_prod' (l := q :: qs) (f := id)
      (g := fun p => p ^ n.factorization p) (by
        intro p hp
        obtain ⟨hpr, hd⟩ := primeInSort (n := n)
          (by rw [hs]; exact List.mem_cons_of_mem _ hp)
        exact (pow_one p).symm.le.trans
          (Nat.pow_le_pow_right hpr.pos (hpr.factorization_pos_of_dvd hn hd)))
    simpa using h
  have hfac : n = ((n.primeFactors.sort).map fun p => p ^ n.factorization p).prod := by
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact Nat.prod_primeFactors_pow_factorization hn
  rw [hs, List.map_cons, List.prod_cons] at hfac
  exact (Nat.mul_le_mul_left (3 ^ n.factorization 3) (hl.trans ht)).trans_eq hfac.symm

private def rejectsExponent (lo e : ℕ) : Bool :=
  decide (8 ≤ (window lo).length) &&
    decide (10 ^ 21 ≤ 3 ^ e * ((window lo).take 8).prod)

private theorem capThree {n q lo upper : ℕ} {qs : List ℕ}
    (hn0 : n ≠ 0) (hn : n < 10 ^ 21) (hc : n.primeFactors.card = 9)
    (hs : n.primeFactors.sort = 3 :: q :: qs) (hlo : lo ≤ q)
    (hcheck : rejectsExponent lo (upper + 1) = true) : n.factorization 3 ≤ upper := by
  by_contra! hlarge
  simp only [rejectsExponent, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hle := Nat.mul_le_mul_right (((window lo).take 8).prod)
    (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show upper + 1 ≤ n.factorization 3 from hlarge))
  exact (not_lt_of_ge (hcheck.2.trans (hle.trans
    (tailProductLower hn0 hc hs hlo hcheck.1)))) hn

private theorem choices {p lo hi : ℕ} {ps : List ℕ} (hp : p.Prime) (hlo : lo ≤ p)
    (hhi : p < hi) (hps : primesBetween lo hi = ps) : p ∈ ps :=
  hps ▸ mem_primesBetween.mpr ⟨hlo, hhi, hp⟩

private theorem sigma_mul_prime {a p : ℕ} (hp : p.Prime) (hcop : a.Coprime p) :
    ArithmeticFunction.sigma 1 (a * p) = ArithmeticFunction.sigma 1 a * (p + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  congr 1
  rw [ArithmeticFunction.sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]

private theorem sigma_3_5_7 (a b c : ℕ) :
    ArithmeticFunction.sigma 1 (3 ^ a * 5 ^ b * 7 ^ c) =
      (∑ j ∈ Finset.range (a + 1), 3 ^ j) *
      (∑ j ∈ Finset.range (b + 1), 5 ^ j) *
      (∑ j ∈ Finset.range (c + 1), 7 ^ j) := by
  have h35 : Nat.Coprime (3 ^ a) (5 ^ b) := (by decide : Nat.Coprime 3 5).pow a b
  have h37 : Nat.Coprime (3 ^ a) (7 ^ c) := (by decide : Nat.Coprime 3 7).pow a c
  have h57 : Nat.Coprime (5 ^ b) (7 ^ c) := (by decide : Nat.Coprime 5 7).pow b c
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (h37.mul_left h57),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h35,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_five,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_seven]

private theorem sigma_3_7_11_13 (a b : ℕ) :
    ArithmeticFunction.sigma 1 (3 ^ a * 7 ^ b * 11 * 13) =
      (∑ j ∈ Finset.range (a + 1), 3 ^ j) *
      (∑ j ∈ Finset.range (b + 1), 7 ^ j) * 12 * 14 := by
  have h11 : Nat.Coprime (3 ^ a * 7 ^ b) 11 :=
    ((by decide : Nat.Coprime 3 11).pow_left a).mul_left
      ((by decide : Nat.Coprime 7 11).pow_left b)
  have h13 : Nat.Coprime (3 ^ a * 7 ^ b * 11) 13 :=
    (((by decide : Nat.Coprime 3 13).pow_left a).mul_left
      ((by decide : Nat.Coprime 7 13).pow_left b)).mul_left (by decide)
  rw [sigma_mul_prime (by decide : Nat.Prime 13) h13,
    sigma_mul_prime (by decide : Nat.Prime 11) h11,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((by decide : Nat.Coprime 3 7).pow a b),
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_seven]

private theorem properSigmaLt {n d : ℕ} (hprim : ∀ a ∈ n.properDivisors, a.Deficient)
    (hd : d ∣ n) (hlt : d < n) : ArithmeticFunction.sigma 1 d < 2 * d := by
  have h := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at h
  omega

private theorem lowerBoundN {n q : ℕ} {qs : List ℕ} (ha : n.Abundant)
    (hc : n.primeFactors.card = 9) (hs : n.primeFactors.sort = 3 :: q :: qs)
    (hq : 5 ≤ q) (h3 : 1 ≤ n.factorization 3) : 3234846615 ≤ n := by
  have h := tailProductLower ha.pos.ne' hc hs hq (by decide +kernel)
  change 3 ^ n.factorization 3 * ((window 5).take 8).prod ≤ n at h
  rw [show ((window 5).take 8).prod = 1078282205 by decide +kernel] at h
  have hp := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) h3
  change 3 ≤ 3 ^ n.factorization 3 at hp
  exact (Nat.mul_le_mul_right 1078282205 hp).trans h

private theorem fiveSevenRestrictions {n s : ℕ}
    (hn : n ≠ 0) (hnlarge : 3234846615 ≤ n)
    (hprim : ∀ a ∈ n.properDivisors, a.Deficient) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (hs : s.Prime) (h7s : 7 < s) (hsd : s ∣ n) :
    n.factorization 3 ≤ 2 ∧ (n.factorization 3 = 2 →
      n.factorization 5 = 1 ∧ n.factorization 7 = 1 ∧ 107 ≤ s) := by
  have hd {a b c : ℕ} (h3 : a ≤ n.factorization 3)
      (h5 : b ≤ n.factorization 5) (h7 : c ≤ n.factorization 7) :
      3 ^ a * 5 ^ b * 7 ^ c ∣ n := by
    have d3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mpr h3
    have d5 := (Nat.prime_five.pow_dvd_iff_le_factorization hn).mpr h5
    have d7 := (Nat.prime_seven.pow_dvd_iff_le_factorization hn).mpr h7
    have h35 : Nat.Coprime (3 ^ a) (5 ^ b) := (by decide : Nat.Coprime 3 5).pow a b
    have h37 : Nat.Coprime (3 ^ a) (7 ^ c) := (by decide : Nat.Coprime 3 7).pow a c
    have h57 : Nat.Coprime (5 ^ b) (7 ^ c) := (by decide : Nat.Coprime 5 7).pow b c
    exact (h37.mul_left h57).mul_dvd_of_dvd_of_dvd (h35.mul_dvd_of_dvd_of_dvd d3 d5) d7
  have hv5 := Nat.prime_five.factorization_pos_of_dvd hn h5
  have hv7 := Nat.prime_seven.factorization_pos_of_dvd hn h7
  have hcontra {a b c : ℕ} (ha : a ≤ n.factorization 3)
      (hb : b ≤ n.factorization 5) (hc : c ≤ n.factorization 7)
      (hsize : 3 ^ a * 5 ^ b * 7 ^ c < 3234846615)
      (hsig : 2 * (3 ^ a * 5 ^ b * 7 ^ c) ≤
        (∑ j ∈ Finset.range (a + 1), 3 ^ j) *
        (∑ j ∈ Finset.range (b + 1), 5 ^ j) *
        (∑ j ∈ Finset.range (c + 1), 7 ^ j)) : False := by
    have h := properSigmaLt hprim (hd ha hb hc) (hsize.trans_le hnlarge)
    rw [sigma_3_5_7] at h
    exact (not_lt_of_ge hsig) h
  constructor
  · by_contra! h
    exact hcontra (a := 3) (b := 1) (c := 1) (by omega) hv5 hv7 (by decide) (by decide +kernel)
  intro he
  have h5e : n.factorization 5 = 1 := by
    by_contra hne
    exact hcontra (a := 2) (b := 2) (c := 1) he.ge (by omega) hv7 (by decide) (by decide +kernel)
  have h7e : n.factorization 7 = 1 := by
    by_contra hne
    exact hcontra (a := 2) (b := 1) (c := 2) he.ge hv5 (by omega) (by decide) (by decide +kernel)
  refine ⟨h5e, h7e, ?_⟩
  by_contra! hsmall
  have hcop : Nat.Coprime 315 s := by
    have hp {p : ℕ} (hp : p.Prime) (hps : p < s) : Nat.Coprime p s :=
      (Nat.coprime_primes hp hs).mpr hps.ne
    have h3s := (hp Nat.prime_three (by omega)).pow_left 2
    exact (h3s.mul_left (hp Nat.prime_five (by omega))).mul_left (hp Nat.prime_seven h7s)
  have hm : 315 ∣ n := hd (a := 2) (b := 1) (c := 1) he.ge hv5 hv7
  have hsigma : ArithmeticFunction.sigma 1 315 = 624 := by
    change ArithmeticFunction.sigma 1 (3 ^ 2 * 5 ^ 1 * 7 ^ 1) = _
    rw [sigma_3_5_7]
    decide +kernel
  have h := properSigmaLt hprim (hcop.mul_dvd_of_dvd_of_dvd hm hsd) (by omega)
  rw [sigma_mul_prime hs hcop, hsigma] at h
  have hs105 : 105 ≤ s := by omega
  interval_cases s <;> norm_num at hs

private theorem sevenElevenThirteenRestrictions {n : ℕ} (hn : n ≠ 0)
    (hnlarge : 3234846615 ≤ n) (hprim : ∀ a ∈ n.properDivisors, a.Deficient)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) (h13 : 13 ∣ n) :
    n.factorization 3 ≤ 3 ∧ (n.factorization 3 = 3 → n.factorization 7 = 1) := by
  have hcontra {a b : ℕ} (ha : a ≤ n.factorization 3) (hb : b ≤ n.factorization 7)
      (hsize : 3 ^ a * 7 ^ b * 11 * 13 < 3234846615)
      (hsig : 2 * (3 ^ a * 7 ^ b * 11 * 13) ≤
        (∑ j ∈ Finset.range (a + 1), 3 ^ j) *
        (∑ j ∈ Finset.range (b + 1), 7 ^ j) * 12 * 14) : False := by
    have d3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mpr ha
    have d7 := (Nat.prime_seven.pow_dvd_iff_le_factorization hn).mpr hb
    have h37 : Nat.Coprime (3 ^ a) (7 ^ b) := (by decide : Nat.Coprime 3 7).pow a b
    have h11c : Nat.Coprime (3 ^ a * 7 ^ b) 11 :=
      ((by decide : Nat.Coprime 3 11).pow_left a).mul_left
        ((by decide : Nat.Coprime 7 11).pow_left b)
    have h13c : Nat.Coprime (3 ^ a * 7 ^ b * 11) 13 :=
      (((by decide : Nat.Coprime 3 13).pow_left a).mul_left
        ((by decide : Nat.Coprime 7 13).pow_left b)).mul_left (by decide)
    have h : 3 ^ a * 7 ^ b * 11 * 13 ∣ n :=
      h13c.mul_dvd_of_dvd_of_dvd
        (h11c.mul_dvd_of_dvd_of_dvd (h37.mul_dvd_of_dvd_of_dvd d3 d7) h11) h13
    have hdef := properSigmaLt hprim h (hsize.trans_le hnlarge)
    rw [sigma_3_7_11_13] at hdef
    exact (not_lt_of_ge hsig) hdef
  have h7e := Nat.prime_seven.factorization_pos_of_dvd hn h7
  constructor
  · by_contra! h
    exact hcontra (a := 4) (b := 1) (by omega) h7e (by decide) (by decide +kernel)
  · intro he
    by_contra h7ne
    exact hcontra (a := 3) (b := 2) he.ge (by omega) (by decide) (by decide +kernel)

/-- The third-prime bounds in the branches with second prime five or seven. -/
private def thirdPrimeCap (q e : ℕ) : ℕ :=
  if q = 5 then
    if e = 1 then 29 else if e = 2 then 53 else if e = 3 then 73 else 97
  else
    if e = 1 then 17 else if e = 2 then 29 else if e = 3 then 37 else 41

private theorem boundThird {n q r : ℕ} {tail : List ℕ}
    (ha : n.Abundant) (hc : n.primeFactors.card = 9)
    (hs : n.primeFactors.sort = 3 :: q :: r :: tail)
    (hq : q = 5 ∨ q = 7) : r ≤ thirdPrimeCap q (n.factorization 3) := by
  have cap {e : Option ℕ} {u : ℕ} (he : exponentMatches n (3, e))
      (hcheck : rejectsTail [(3, e), (q, none)] (u + 1) = true) : r ≤ u :=
    capNextPrime (front := [(3, e), (q, none)]) ha hc hs
      (by simpa [exponentMatches] using he) hcheck
  rcases hq with rfl | rfl
  all_goals
    by_cases h1 : n.factorization 3 = 1
    · simp [thirdPrimeCap, h1]
      exact cap (e := some 1) h1 (by decide +kernel)
    by_cases h2 : n.factorization 3 = 2
    · simp [thirdPrimeCap, h2]
      exact cap (e := some 2) h2 (by decide +kernel)
    by_cases h3 : n.factorization 3 = 3
    · simp [thirdPrimeCap, h3]
      exact cap (e := some 3) h3 (by decide +kernel)
    · simp [thirdPrimeCap, h1, h2, h3]
      exact cap (e := none) trivial (by decide +kernel)

private theorem sevenFirstPower {n r s : ℕ} {tail : List ℕ}
    (ha : n.Abundant) (hc : n.primeFactors.card = 9)
    (hshape : n.primeFactors.sort = 3 :: 7 :: r :: s :: tail) (hr : r.Prime)
    (hrs : r < s) (h7r : 7 < r) (hs : s.Prime)
    (hb : r ≤ thirdPrimeCap 7 (n.factorization 3)) (he : n.factorization 3 = 1) :
    (r = 11 ∧ s ≤ 29) ∨ (r = 13 ∧ s ≤ 23) ∨ (r = 17 ∧ s = 19) := by
  simp [thirdPrimeCap, he] at hb
  have hcases := choices hr (lo := 8) (hi := 18) (ps := [11, 13, 17])
    (by omega) (by omega) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  have cap {u : ℕ} (hcheck : rejectsTail [(3, some 1), (7, none), (r, none)] (u + 1) = true) :
      s ≤ u :=
    capNextPrime (front := [(3, some 1), (7, none), (r, none)]) ha hc hshape
      (by simp [exponentMatches, he]) hcheck
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, cap (by decide +kernel)⟩
  · exact Or.inr (Or.inl ⟨rfl, cap (by decide +kernel)⟩)
  · have hsle : s ≤ 19 := cap (by decide +kernel)
    have hm := choices hs (lo := 18) (hi := 20) (ps := [19])
      (by omega) (by omega) (by decide +kernel)
    exact Or.inr (Or.inr ⟨rfl, by simpa using hm⟩)

/-- The fourth-prime bounds when eleven is the second prime. Zero excludes the pair. -/
private def fourthPrimeCap11 (e r : ℕ) : ℕ :=
  if e = 1 then
    if r = 13 then 17 else 0
  else if e = 2 then
    if r = 13 then 29 else if r = 17 ∨ r = 19 then 23 else 0
  else if e = 3 then
    if r = 13 then 37 else if r = 17 then 31 else if r = 19 ∨ r = 23 then 29 else 0
  else
    if r = 13 then 43 else if r = 17 then 37 else if r = 19 ∨ r = 23 then 31 else 0

private theorem boundFourthEleven {n r s : ℕ} {tail : List ℕ}
    (ha : n.Abundant) (hc : n.primeFactors.card = 9)
    (hshape : n.primeFactors.sort = 3 :: 11 :: r :: s :: tail) (hr : r.Prime)
    (h11r : 11 < r) (hrs : r < s) :
    r ≤ 23 ∧ s ≤ fourthPrimeCap11 (n.factorization 3) r := by
  have hrle : r ≤ 23 :=
    capNextPrime (front := [(3, none), (11, none)]) ha hc hshape
      (by simp [exponentMatches]) (by decide +kernel)
  refine ⟨hrle, ?_⟩
  have hcases := choices hr (lo := 12) (hi := 24) (ps := [13, 17, 19, 23])
    (by omega) (by omega) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  have cap {e : Option ℕ} {u : ℕ} (he : exponentMatches n (3, e))
      (hcheck : rejectsTail [(3, e), (11, none), (r, none)] (max (r + 1) (u + 1)) = true) :
      s ≤ u :=
    boundNextPrime (front := [(3, e), (11, none), (r, none)]) ha hc hshape
      (by simpa [exponentMatches] using he) (fun h => max_le (by omega) (by omega)) hcheck
  rcases hcases with rfl | rfl | rfl | rfl
  all_goals
    by_cases h1 : n.factorization 3 = 1
    · conv_rhs => simp [fourthPrimeCap11, h1]
      exact cap (e := some 1) h1 (by decide +kernel)
    by_cases h2 : n.factorization 3 = 2
    · conv_rhs => simp [fourthPrimeCap11, h2]
      exact cap (e := some 2) h2 (by decide +kernel)
    by_cases h3 : n.factorization 3 = 3
    · conv_rhs => simp [fourthPrimeCap11, h3]
      exact cap (e := some 3) h3 (by decide +kernel)
    · conv_rhs => simp [fourthPrimeCap11, h1, h2, h3]
      exact cap (e := none) trivial (by decide +kernel)

private theorem elevenFirstPower {n r s t : ℕ} {tail : List ℕ}
    (ha : n.Abundant) (hc : n.primeFactors.card = 9)
    (hshape : n.primeFactors.sort = 3 :: 11 :: r :: s :: t :: tail) (hs : s.Prime)
    (ht : t.Prime) (h11r : 11 < r) (hrs : r < s) (hst : s < t)
    (hb : s ≤ fourthPrimeCap11 (n.factorization 3) r) (he : n.factorization 3 = 1) :
    r = 13 ∧ s = 17 ∧ t = 19 := by
  have hr : r = 13 := by
    by_contra hne
    simp [fourthPrimeCap11, he, hne] at hb
    omega
  subst r
  simp [fourthPrimeCap11, he] at hb
  have hs17 := choices hs (lo := 14) (hi := 18) (ps := [17])
    (by omega) (by omega) (by decide +kernel)
  have hs17 : s = 17 := by simpa using hs17
  subst s
  have ht19 : t ≤ 19 :=
    capNextPrime (front := [(3, some 1), (11, none), (13, none), (17, none)]) ha hc hshape
      (by simp [exponentMatches, he]) (by decide +kernel)
  have hm := choices ht (lo := 18) (hi := 20) (ps := [19])
    (by omega) (by omega) (by decide +kernel)
  exact ⟨rfl, rfl, by simpa using hm⟩

/-- Fifth-prime bounds when the second prime is thirteen or seventeen. Zero excludes the triple. -/
private def fifthPrimeCap (e q r s : ℕ) : ℕ :=
  match q, r, s with
  | 13, 17, 19 => if e = 2 then 29 else if e = 3 then 41 else 43
  | 13, 17, 23 => if e = 2 then 29 else if e = 3 then 37 else 41
  | 13, 17, 29 => if e = 2 then 0 else if e = 3 then 31 else 37
  | 13, 17, 31 => if e = 2 ∨ e = 3 then 0 else 37
  | 13, 19, 23 => if e = 2 then 0 else if e = 3 then 31 else 37
  | 13, 19, 29 => if e = 2 ∨ e = 3 then 0 else 31
  | 13, 23, 29 => if e = 2 ∨ e = 3 then 0 else 31
  | 17, 19, 23 => if e = 2 then 0 else if e = 3 then 29 else 31
  | _, _, _ => 0

private theorem boundFifthThirteen {n r s t : ℕ} {tail : List ℕ}
    (ha : n.Abundant) (hc : n.primeFactors.card = 9)
    (hshape : n.primeFactors.sort = 3 :: 13 :: r :: s :: t :: tail)
    (hr : r.Prime) (hs : s.Prime) (h13r : 13 < r) (hrs : r < s) (hst : s < t) :
    t ≤ fifthPrimeCap (n.factorization 3) 13 r s := by
  have hrle : r ≤ 23 :=
    capNextPrime (front := [(3, none), (13, none)]) ha hc hshape
      (by simp [exponentMatches]) (by decide +kernel)
  have hrCases := choices hr (lo := 14) (hi := 24) (ps := [17, 19, 23])
    (by omega) (by omega) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrCases
  have fourth {u : ℕ} (hcheck : rejectsTail [(3, none), (13, none), (r, none)] (u + 1) = true) :
      s ≤ u :=
    capNextPrime (front := [(3, none), (13, none), (r, none)]) ha hc hshape
      (by simp [exponentMatches]) hcheck
  have hsle : s ≤ 31 := by
    rcases hrCases with rfl | rfl | rfl <;> exact fourth (by decide +kernel)
  have hsCases := choices hs (lo := 18) (hi := 32) (ps := [19, 23, 29, 31])
    (by omega) (by omega) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsCases
  have fifth {e : Option ℕ} {u : ℕ} (he : exponentMatches n (3, e))
      (hcheck : rejectsTail [(3, e), (13, none), (r, none), (s, none)]
        (max (s + 1) (u + 1)) = true) : t ≤ u :=
    boundNextPrime (front := [(3, e), (13, none), (r, none), (s, none)]) ha hc hshape
      (by simpa [exponentMatches] using he) (fun h => max_le (by omega) (by omega)) hcheck
  rcases hrCases with rfl | rfl | rfl <;>
    rcases hsCases with rfl | rfl | rfl | rfl <;> try omega
  all_goals
    by_cases h2 : n.factorization 3 = 2
    · conv_rhs => simp [fifthPrimeCap, h2]
      exact fifth (e := some 2) h2 (by decide +kernel)
    by_cases h3 : n.factorization 3 = 3
    · conv_rhs => simp [fifthPrimeCap, h3]
      exact fifth (e := some 3) h3 (by decide +kernel)
    · conv_rhs => simp [fifthPrimeCap, h2, h3]
      exact fifth (e := none) trivial (by decide +kernel)

private theorem boundFifthSeventeen {n r s t : ℕ} {tail : List ℕ}
    (ha : n.Abundant) (hc : n.primeFactors.card = 9)
    (hshape : n.primeFactors.sort = 3 :: 17 :: r :: s :: t :: tail)
    (he : 3 ≤ n.factorization 3) (hr : r.Prime) (hs : s.Prime)
    (h17r : 17 < r) (hrs : r < s) : t ≤ fifthPrimeCap (n.factorization 3) 17 r s := by
  have hrle : r ≤ 19 :=
    capNextPrime (front := [(3, none), (17, none)]) ha hc hshape
      (by simp [exponentMatches]) (by decide +kernel)
  have hr19 := choices hr (lo := 18) (hi := 20) (ps := [19])
    (by omega) (by omega) (by decide +kernel)
  have hr19 : r = 19 := by simpa using hr19
  subst r
  have hsle : s ≤ 23 :=
    capNextPrime (front := [(3, none), (17, none), (19, none)]) ha hc hshape
      (by simp [exponentMatches]) (by decide +kernel)
  have hs23 := choices hs (lo := 20) (hi := 24) (ps := [23])
    (by omega) (by omega) (by decide +kernel)
  have hs23 : s = 23 := by simpa using hs23
  subst s
  have h2 : n.factorization 3 ≠ 2 := by omega
  by_cases h3 : n.factorization 3 = 3
  · conv_rhs => simp [fifthPrimeCap, h3]
    exact capNextPrime (front := [(3, some 3), (17, none), (19, none), (23, none)]) ha hc hshape
      (by simp [exponentMatches, h3]) (by decide +kernel)
  · conv_rhs => simp [fifthPrimeCap, h2, h3]
    exact capNextPrime (front := [(3, none), (17, none), (19, none), (23, none)]) ha hc hshape
      (by simp [exponentMatches]) (by decide +kernel)

/-- The second prime is five. The valuation constraints sharpen when seven also divides n. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 9 →
    ∀ (r s : ℕ) (tail : List ℕ), n.primeFactors.sort = 3 :: 5 :: r :: s :: tail →
    let e := n.factorization 3
    1 ≤ e → e ≤ 25 →
    r ≤ (if e = 1 then 29 else if e = 2 then 53 else if e = 3 then 73 else 97) →
    (r = 7 → e ≤ 2) →
    (r = 7 → e = 2 →
      n.factorization 5 = 1 ∧ n.factorization 7 = 1 ∧ 107 ≤ s ∧ s ≤ 613) →
    (r = 7 → e = 1 → n.factorization 5 = 1 → n.factorization 7 = 1 → s ≤ 53) →
    n.Pseudoperfect

/-- The second prime is seven. Eleven and thirteen together bound the valuation at three. -/
def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 9 →
    ∀ (r s : ℕ) (tail : List ℕ), n.primeFactors.sort = 3 :: 7 :: r :: s :: tail →
    let e := n.factorization 3
    1 ≤ e → e ≤ 23 →
    r ≤ (if e = 1 then 17 else if e = 2 then 29 else if e = 3 then 37 else 41) →
    (e = 1 → (r = 11 ∧ s ≤ 29) ∨ (r = 13 ∧ s ≤ 23) ∨ (r = 17 ∧ s = 19)) →
    (11 ∣ n → 13 ∣ n → e ≤ 3 ∧ (e = 3 → n.factorization 7 = 1)) →
    n.Pseudoperfect

/-- The second prime is eleven. The bound on the fourth prime depends on the third. -/
def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 9 →
    ∀ (r s t : ℕ) (tail : List ℕ), n.primeFactors.sort = 3 :: 11 :: r :: s :: t :: tail →
    let e := n.factorization 3
    1 ≤ e → e ≤ 21 → r ≤ 23 →
    s ≤ (if e = 1 then
        if r = 13 then 17 else 0
      else if e = 2 then
        if r = 13 then 29 else if r = 17 ∨ r = 19 then 23 else 0
      else if e = 3 then
        if r = 13 then 37 else if r = 17 then 31 else if r = 19 ∨ r = 23 then 29 else 0
      else
        if r = 13 then 43 else if r = 17 then 37 else if r = 19 ∨ r = 23 then 31 else 0) →
    (e = 1 → r = 13 ∧ s = 17 ∧ t = 19) →
    n.Pseudoperfect

/-- The second prime is thirteen or seventeen. The table excludes other triples of successors. -/
def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 9 →
    ∀ (q r s t : ℕ) (tail : List ℕ), n.primeFactors.sort = 3 :: q :: r :: s :: t :: tail →
    let e := n.factorization 3
    (q = 13 ∨ q = 17) →
    2 ≤ e → e ≤ 20 → (q = 17 → 3 ≤ e ∧ e ≤ 19) →
    t ≤ (match q, r, s with
      | 13, 17, 19 => if e = 2 then 29 else if e = 3 then 41 else 43
      | 13, 17, 23 => if e = 2 then 29 else if e = 3 then 37 else 41
      | 13, 17, 29 => if e = 2 then 0 else if e = 3 then 31 else 37
      | 13, 17, 31 => if e = 2 ∨ e = 3 then 0 else 37
      | 13, 19, 23 => if e = 2 then 0 else if e = 3 then 31 else 37
      | 13, 19, 29 => if e = 2 ∨ e = 3 then 0 else 31
      | 13, 23, 29 => if e = 2 ∨ e = 3 then 0 else 31
      | 17, 19, 23 => if e = 2 then 0 else if e = 3 then 29 else 31
      | _, _, _ => 0) →
    n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H4 := by
  intro h1 h2 h3 h4 n hsize ho ha hprim h3dvd hc
  have hlen : n.primeFactors.sort.length = 9 := by simpa using hc
  obtain ⟨p, ps, hpList, hpLen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨q, qs, hqList, hqLen⟩ := List.length_eq_succ_iff.mp hpLen
  obtain ⟨r, rs, hrList, hrLen⟩ := List.length_eq_succ_iff.mp hqLen
  obtain ⟨s, ss, hsList, hsLen⟩ := List.length_eq_succ_iff.mp hrLen
  obtain ⟨t, tail, htList, _⟩ := List.length_eq_succ_iff.mp hsLen
  have hshape : n.primeFactors.sort = p :: q :: r :: s :: t :: tail := by
    rw [← hpList, ← hqList, ← hrList, ← hsList, ← htList]
  have hmem {a : ℕ} (h : a ∈ p :: q :: r :: s :: t :: tail) : a.Prime ∧ a ∣ n :=
    primeInSort (n := n) (by rw [hshape]; exact h)
  have hp := hmem (a := p) (by simp)
  have hq := hmem (a := q) (by simp)
  have hr := hmem (a := r) (by simp)
  have hs := hmem (a := s) (by simp)
  have ht := hmem (a := t) (by simp)
  have hsorted := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [hshape] at hsorted
  have hp3 : p = 3 := by
    have hodd := ho.of_dvd_nat hp.2
    have hpmin : 3 ≤ p := by
      have := hp.1.two_le
      obtain ⟨a, hodd⟩ := hodd
      omega
    have hthree : 3 ∈ n.primeFactors.sort := by
      simpa using Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, ha.pos.ne'⟩
    rw [hshape] at hthree
    rcases List.mem_cons.mp hthree with h | h
    · exact h.symm
    · exact False.elim ((not_lt_of_ge hpmin) ((List.pairwise_cons.mp hsorted).1 3 h))
  subst p
  obtain ⟨hfirst, hsorted⟩ := List.pairwise_cons.mp hsorted
  obtain ⟨hsecond, hsorted⟩ := List.pairwise_cons.mp hsorted
  obtain ⟨hthird, hsorted⟩ := List.pairwise_cons.mp hsorted
  have h3q := hfirst q (by simp)
  have hqr := hsecond r (by simp)
  have hrs := hthird s (by simp)
  have hst := (List.pairwise_cons.mp hsorted).1 t (by simp)
  have hq5 : 5 ≤ q := by
    obtain ⟨a, hodd⟩ := ho.of_dvd_nat hq.2
    omega
  have hv := Nat.prime_three.factorization_pos_of_dvd ha.pos.ne' h3dvd
  have hnlarge := lowerBoundN ha hc hshape hq5 hv
  have hq17 : q ≤ 17 :=
    capNextPrime (front := [(3, none)]) ha hc hshape
      (by simp [exponentMatches]) (by decide +kernel)
  have hqCases := choices hq.1 hq5 (hi := 18) (ps := [5, 7, 11, 13, 17])
    (by omega) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqCases
  rcases hqCases with rfl | rfl | rfl | hqLate
  · have hcap := capThree ha.pos.ne' hsize hc hshape (lo := 5) (upper := 25)
      (by decide) (by decide +kernel)
    have hrCap := boundThird ha hc hshape (Or.inl rfl)
    have hrestrict (he : r = 7) := fiveSevenRestrictions ha.pos.ne' hnlarge hprim
      hq.2 (he ▸ hr.2) hs.1 (he ▸ hrs) hs.2
    refine h1 n hsize ho ha hprim hc r s (t :: tail) hshape hv hcap hrCap
      (fun he => (hrestrict he).1) ?_ ?_
    · intro hr7 he
      obtain ⟨he5, he7, hslo⟩ := (hrestrict hr7).2 he
      subst r
      exact ⟨he5, he7, hslo,
        capNextPrime (front := [(3, some 2), (5, some 1), (7, some 1)]) ha hc hshape
          (by simp [exponentMatches, he, he5, he7]) (by decide +kernel)⟩
    · intro hr7 he he5 he7
      subst r
      exact capNextPrime (front := [(3, some 1), (5, some 1), (7, some 1)]) ha hc hshape
        (by simp [exponentMatches, he, he5, he7]) (by decide +kernel)
  · have hcap := capThree ha.pos.ne' hsize hc hshape (lo := 7) (upper := 23)
      (by decide) (by decide +kernel)
    have hrCap := boundThird ha hc hshape (Or.inr rfl)
    exact h2 n hsize ho ha hprim hc r s (t :: tail) hshape hv hcap hrCap
      (sevenFirstPower ha hc hshape hr.1 hrs hqr hs.1 hrCap)
      (sevenElevenThirteenRestrictions ha.pos.ne' hnlarge hprim hq.2)
  · have hcap := capThree ha.pos.ne' hsize hc hshape (lo := 11) (upper := 21)
      (by decide) (by decide +kernel)
    obtain ⟨hrCap, hsCap⟩ := boundFourthEleven ha hc hshape hr.1 hqr hrs
    exact h3 n hsize ho ha hprim hc r s t tail hshape hv hcap hrCap hsCap
      (elevenFirstPower ha hc hshape hs.1 ht.1 hqr hrs hst hsCap)
  · have hq13 : 13 ≤ q := by omega
    have hlo : 2 ≤ n.factorization 3 := by
      by_contra! hsmall
      have h := capNextPrime (front := [(3, some 1)]) (upper := 12) ha hc hshape
        (by simp [exponentMatches, show n.factorization 3 = 1 by omega]) (by decide +kernel)
      omega
    have hcap := capThree ha.pos.ne' hsize hc hshape hq13 (upper := 20) (by decide +kernel)
    have h17 (he : q = 17) : 3 ≤ n.factorization 3 ∧ n.factorization 3 ≤ 19 := by
      subst q
      refine ⟨?_, capThree ha.pos.ne' hsize hc hshape (lo := 17) (by decide) (by decide +kernel)⟩
      by_contra! hsmall
      have h := capNextPrime (front := [(3, some 2)]) (upper := 16) ha hc hshape
        (by simp [exponentMatches, show n.factorization 3 = 2 by omega]) (by decide +kernel)
      omega
    refine h4 n hsize ho ha hprim hc q r s t tail hshape hqLate hlo hcap h17 ?_
    rcases hqLate with rfl | rfl
    · exact boundFifthThirteen ha hc hshape hr.1 hs.1 hqr hrs hst
    · exact boundFifthSeventeen ha hc hshape (h17 rfl).1 hr.1 hs.1 hqr hrs

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1
