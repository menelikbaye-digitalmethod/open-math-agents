import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1

/-!
Bound the second prime by the prime-power abundancy product. The four remaining
cases distinguish the exponent of three when five occurs, and the two possible
second primes when five is absent. Primitive abundance further restricts the
case where five, seven and nine all divide the number.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1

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

private theorem exceedsTailBound {n : ℕ} (ha : n.Abundant) {ps bs : List ℕ}
    (hs : n.primeFactors.sort = 3 :: ps)
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps) {a : ℚ}
    (h3 : powerIndex 3 (n.factorization 3) ≤ a) :
    2 < a * (bs.map ceiling).prod := by
  have hi := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [sortedIndex ha.pos.ne', hs, List.map_cons, List.prod_cons] at hi
  exact hi.trans_le (mul_le_mul h3 (tailBound n h)
    (tailIndex_nonneg n ps) ((powerIndex_nonneg 3 _).trans h3))

private theorem oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) :
    p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

private theorem prime_ge_17 {p : ℕ} (hp : p.Prime) (h : 15 ≤ p) : 17 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem prime_ge_23 {p : ℕ} (hp : p.Prime) (h : 21 ≤ p) : 23 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem supportCases {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 6) :
    (5 ∣ n ∧ (n.factorization 3 = 1 → ∃ p ∈ ({7, 11, 13, 17, 19} : Finset ℕ), p ∣ n)) ∨
    (¬ 5 ∣ n ∧ 7 ∣ n ∧ (n.factorization 3 = 1 → 11 ∣ n)) ∨
    (¬ 5 ∣ n ∧ ¬ 7 ∣ n ∧ 11 ∣ n ∧ 2 ≤ n.factorization 3) := by
  have mem {p : ℕ} (hp : p ∈ n.primeFactors.sort) : p.Prime ∧ p ∣ n ∧ Odd p := by
    have hmem : p ∈ n.primeFactors := by simpa using hp
    have hd := Nat.dvd_of_mem_primeFactors hmem
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hd, ho.of_dvd_nat hd⟩
  have inSort {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨hp, hd, ha.pos.ne'⟩)
  have hlen : n.primeFactors.sort.length = 6 := by simpa using hc
  obtain ⟨p, ps, hpList, hpLen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨q, qs, hqList, hqLen⟩ := List.length_eq_succ_iff.mp hpLen
  obtain ⟨r, rs, hrList, hrLen⟩ := List.length_eq_succ_iff.mp hqLen
  obtain ⟨s, ss, hsList, hsLen⟩ := List.length_eq_succ_iff.mp hrLen
  obtain ⟨t, ts, htList, htLen⟩ := List.length_eq_succ_iff.mp hsLen
  obtain ⟨u, us, huList, huLen⟩ := List.length_eq_succ_iff.mp htLen
  have hs : n.primeFactors.sort = [p, q, r, s, t, u] := by
    rw [← hpList, ← hqList, ← hrList, ← hsList, ← htList, ← huList,
      List.length_eq_zero_iff.mp huLen]
  have hp := mem (p := p) (by simp [hs])
  have hq := mem (p := q) (by simp [hs])
  have hr := mem (p := r) (by simp [hs])
  have hsp := mem (p := s) (by simp [hs])
  have ht := mem (p := t) (by simp [hs])
  have hu := mem (p := u) (by simp [hs])
  have hsort := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [hs] at hsort
  have pmin : 3 ≤ p := by
    have := hp.1.two_le
    obtain ⟨a, ha⟩ := hp.2.2
    omega
  have hhead : p = 3 := by
    have hmem := inSort Nat.prime_three h3
    by_contra hne
    have htail : 3 ∈ [q, r, s, t, u] := by simpa [hs, Ne.symm hne] using hmem
    exact (not_lt_of_ge pmin) ((List.pairwise_cons.mp hsort).1 3 htail)
  subst p
  have hq5 := oddGap (by decide : Odd 3) hq.2.2 ((List.pairwise_cons.mp hsort).1 q (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have hqr := oddGap hq.2.2 hr.2.2 ((List.pairwise_cons.mp hsort).1 r (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have hrs := oddGap hr.2.2 hsp.2.2 ((List.pairwise_cons.mp hsort).1 s (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have hst := oddGap hsp.2.2 ht.2.2 ((List.pairwise_cons.mp hsort).1 t (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have htu := oddGap ht.2.2 hu.2.2 ((List.pairwise_cons.mp hsort).1 u (by simp))
  have hval : 0 < n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd ha.pos.ne' h3
  have oneIndex (h : n.factorization 3 = 1) : powerIndex 3 (n.factorization 3) ≤ 4 / 3 := by
    norm_num [h, powerIndex, Finset.sum_range_succ]
  by_cases h5 : q = 5
  · subst q
    left
    refine ⟨hq.2.1, fun hval1 => ⟨r, ?_, hr.2.1⟩⟩
    have hr7 : 7 ≤ r := by omega
    have hr23 : r < 23 := by
      by_contra! hlarge
      have h := exceedsTailBound ha hs
        (bs := [5, 23, 25, 27, 29]) (by
          refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
          all_goals constructor <;> omega) (oneIndex hval1)
      norm_num [ceiling] at h
    interval_cases r <;> first | decide | (norm_num at hr)
  have hno5 : ¬ 5 ∣ n := by
    intro hd
    have hm := inSort (by decide : Nat.Prime 5) hd
    simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  right
  by_cases h7 : q = 7
  · subst q
    left
    refine ⟨hno5, hq.2.1, fun hval1 => ?_⟩
    have hr11 : 11 ≤ r := by
      by_contra! h'
      have : 9 ≤ r := by omega
      interval_cases r <;> norm_num at hr
    have hr13 : r < 13 := by
      by_contra! h'
      have h17 := prime_ge_17 hsp.1 (by omega)
      have h23 := prime_ge_23 hu.1 (by omega)
      have h := exceedsTailBound ha hs
        (bs := [7, 13, 17, 19, 23]) (by
          refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
          all_goals constructor <;> omega) (oneIndex hval1)
      norm_num [ceiling] at h
    have heq : r = 11 := by
      obtain ⟨a, ha⟩ := hr.2.2
      omega
    simpa [heq] using hr.2.1
  have hq11 : 11 ≤ q := by
    obtain ⟨a, ha⟩ := hq.2.2
    have h9 : q ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hq.1)
    omega
  have hq13 : q < 13 := by
    by_contra! h'
    have h17 := prime_ge_17 hr.1 (by omega)
    have h23 := prime_ge_23 ht.1 (by omega)
    have h := exceedsTailBound ha hs
      (bs := [13, 17, 19, 23, 25]) (by
        refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
        all_goals constructor <;> omega)
      (powerIndex_le_ceiling (show 2 ≤ 3 by decide) _)
    norm_num [ceiling] at h
  have hqe : q = 11 := by
    obtain ⟨a, ha⟩ := hq.2.2
    omega
  subst q
  have hno7 : ¬ 7 ∣ n := by
    intro hd
    have hm := inSort (by decide : Nat.Prime 7) hd
    simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  right
  refine ⟨hno5, hno7, hq.2.1, ?_⟩
  by_contra! h'
  have he : n.factorization 3 = 1 := by omega
  have h := exceedsTailBound ha hs
    (bs := [11, 13, 15, 17, 19]) (by
      refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
      all_goals constructor <;> omega) (oneIndex he)
  norm_num [ceiling] at h

private theorem sevenRestrictions {n : ℕ} (ha : n.Abundant)
    (hp : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 6)
    (h3 : 2 ≤ n.factorization 3) (h5 : 5 ∣ n) (h7 : 7 ∣ n) :
    n.factorization 3 = 2 ∧ ¬ 11 ∣ n := by
  have reject {d : ℕ} (hd : d ∣ n) (hda : d.Abundant) (hdc : d.primeFactors.card ≠ 6) :
      False := by
    have hne : d ≠ n := fun h => hdc (h.symm ▸ hc)
    have hlt := lt_of_le_of_ne (Nat.le_of_dvd ha.pos hd) hne
    have hdef := hp d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
    exact ((Nat.deficient_iff_not_abundant_and_not_perfect hda.pos.ne').mp hdef).1 hda
  have h35 : 35 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 7) h5 h7
  constructor
  · by_contra h
    have h27 : 27 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 3) ha.pos.ne').mpr (by omega)
    have h945 : 945 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 27 35) h27 h35
    exact reject h945 (by decide +kernel) (by decide +kernel)
  · intro h11
    have h9 : 9 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) ha.pos.ne').mpr h3
    have h315 : 315 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 35) h9 h35
    have h3465 : 3465 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 315 11) h315 h11
    exact reject h3465 (by decide +kernel) (by decide +kernel)

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → n.factorization 3 = 1 → 5 ∣ n →
    (∃ p ∈ ({7, 11, 13, 17, 19} : Finset ℕ), p ∣ n) → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → 2 ≤ n.factorization 3 → 5 ∣ n →
    (7 ∣ n → n.factorization 3 = 2 ∧ ¬ 11 ∣ n) → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → 3 ∣ n → ¬ 5 ∣ n → 7 ∣ n →
    (n.factorization 3 = 1 → 11 ∣ n) → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → 2 ≤ n.factorization 3 → ¬ 5 ∣ n → ¬ 7 ∣ n →
    11 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H1 := by
  intro h1 h2 h3 h4 n hsize ho ha hp hthree hc
  rcases supportCases ho ha hthree hc with ⟨h5, hsmall⟩ | ⟨hn5, h7, h11⟩ | ⟨hn5, hn7, h11, he⟩
  · by_cases he : n.factorization 3 = 1
    · exact h1 n hsize ho ha hp hc he h5 (hsmall he)
    · have hpos := Nat.prime_three.factorization_pos_of_dvd ha.pos.ne' hthree
      have he2 : 2 ≤ n.factorization 3 := by omega
      exact h2 n hsize ho ha hp hc he2 h5 (sevenRestrictions ha hp hc he2 h5)
  · exact h3 n hsize ho ha hp hc hthree hn5 h7 h11
  · exact h4 n hsize ho ha hp hc he hn5 hn7 h11

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1
