import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1

/-!
Split the rank-seven branch with factors three and seven by the valuation at
three and the third prime. Ranked abundancy bounds restrict the next primes.
Primitive abundance constrains the prefix with third and fourth primes eleven
and thirteen.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1

open scoped BigOperators

private theorem prime_of_sorted_mem {n p : ℕ} (h : p ∈ n.primeFactors.sort) :
    p.Prime :=
  Nat.prime_of_mem_primeFactors (by simpa using h)

private theorem dvd_of_sorted_mem {n p : ℕ} (h : p ∈ n.primeFactors.sort) :
    p ∣ n :=
  Nat.dvd_of_mem_primeFactors (by simpa using h)

private theorem sorted_mem_of_prime_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
  simpa using Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩

private theorem sortedHead {ps : List ℕ} {p : ℕ} (hs : ps.Pairwise (· < ·))
    (hp : p ∈ ps) (hmin : ∀ q ∈ ps, p ≤ q) : ∃ tail, ps = p :: tail := by
  cases ps with
  | nil => simp at hp
  | cons q tail =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨tail, rfl⟩
      · exact ((List.pairwise_cons.mp hs).1 p hp).not_ge (hmin q (by simp)) |>.elim

private theorem orderedFactors {n : ℕ} (ho : Odd n) (hcard : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n) :
    ∃ p q r s t, n.primeFactors.sort = [3, 7, p, q, r, s, t] := by
  have sorted := n.primeFactors.sortedLT_sort.pairwise
  obtain ⟨rest, hrest⟩ :=
    sortedHead sorted (sorted_mem_of_prime_dvd ho.pos.ne' Nat.prime_three h3) (by
      intro p hp
      have hprime := (prime_of_sorted_mem hp).two_le
      obtain ⟨k, hk⟩ := ho.of_dvd_nat (dvd_of_sorted_mem hp)
      omega)
  rw [hrest] at sorted
  obtain ⟨tail, htail⟩ := sortedHead (List.pairwise_cons.mp sorted).2
    (by simpa [hrest] using sorted_mem_of_prime_dvd ho.pos.ne' Nat.prime_seven h7) (by
      intro p hp
      have hpmem : p ∈ n.primeFactors.sort := by simp [hrest, hp]
      have hgt := (List.pairwise_cons.mp sorted).1 p hp
      have hne : p ≠ 5 := fun e => h5 (e ▸ dvd_of_sorted_mem hpmem)
      obtain ⟨k, hk⟩ := ho.of_dvd_nat (dvd_of_sorted_mem hpmem)
      omega)
  have hlen : n.primeFactors.sort.length = 7 := by simpa using hcard
  have hlenTail : tail.length = 5 := by
    simpa [hrest, htail] using hlen
  obtain ⟨p, ps, hp, hps⟩ := List.length_eq_succ_iff.mp hlenTail
  obtain ⟨q, qs, hq, hqs⟩ := List.length_eq_succ_iff.mp hps
  obtain ⟨r, rs, hr, hrs⟩ := List.length_eq_succ_iff.mp hqs
  obtain ⟨s, ss, hs, hss⟩ := List.length_eq_succ_iff.mp hrs
  obtain ⟨t, ts, ht, hts⟩ := List.length_eq_succ_iff.mp hss
  exact ⟨p, q, r, s, t, by
    rw [hrest, htail, ← hp, ← hq, ← hr, ← hs, ← ht, List.length_eq_zero_iff.mp hts]⟩

private theorem primePowerIndex_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).abundancyIndex =
      (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e := by
  rw [Nat.abundancyIndex, Nat.sum_divisors_prime_pow hp]
  push_cast
  rfl

private theorem sortedIndex {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex =
      (n.primeFactors.sort.map fun p => (p ^ n.factorization p).abundancyIndex).prod := by
  have castProduct : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun m : ℕ => (m : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    Finset.prod_congr rfl (fun p hp => primePowerIndex_eq
      (Nat.prime_of_mem_primeFactors hp) (n.factorization p)), Finset.prod_div_distrib,
    ← castProduct]
  rw [Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow]

private theorem primePowerIndex_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).abundancyIndex ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  rw [primePowerIndex_eq hp e, div_le_div_iff₀ (pow_pos (by linarith : (0 : ℚ) < p) _) (sub_pos.mpr hpq),
    geom_sum_mul, pow_succ]
  linarith

private theorem primeCeiling_antitone {b p : ℕ} (hb : 1 < b) (hbp : b ≤ p) :
    (p : ℚ) / ((p : ℚ) - 1) ≤ (b : ℚ) / ((b : ℚ) - 1) := by
  have hbq : (1 : ℚ) < b := by exact_mod_cast hb
  have hbpq : (b : ℚ) ≤ p := by exact_mod_cast hbp
  rw [div_le_div_iff₀ (sub_pos.mpr (hbq.trans_le hbpq)) (sub_pos.mpr hbq)]
  nlinarith only [hbpq]

private theorem index_nonneg (n : ℕ) : 0 ≤ n.abundancyIndex := by
  unfold Nat.abundancyIndex
  positivity

private theorem rankedIndex_le (n : ℕ) {floors ps : List ℕ}
    (h : List.Forall₂ (fun b p => 1 < b ∧ b ≤ p ∧ p.Prime) floors ps) :
    (ps.map fun p => (p ^ n.factorization p).abundancyIndex).prod ≤
      (floors.map fun b => (b : ℚ) / ((b : ℚ) - 1)).prod := by
  induction h with
  | nil => simp
  | @cons b p bs ps hbp _ ih =>
      simp only [List.map_cons, List.prod_cons]
      have hindex := (primePowerIndex_le hbp.2.2 (n.factorization p)).trans
        (primeCeiling_antitone hbp.1 hbp.2.1)
      exact mul_le_mul hindex ih
        (List.prod_nonneg fun x hx => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
          exact index_nonneg _)
        ((index_nonneg _).trans hindex)

private theorem rankedFloors {cut : ℕ} {floors ps : List ℕ}
    (hgaps : List.IsChain (fun a b => 1 < b ∧ ∀ p ∈ Finset.Ioo a b, ¬ p.Prime)
      (cut :: floors))
    (hlen : floors.length = ps.length) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, p.Prime) (hcut : ∀ p ∈ ps, cut < p) :
    List.Forall₂ (fun b p => 1 < b ∧ b ≤ p ∧ p.Prime) floors ps := by
  induction floors generalizing cut ps with
  | nil =>
      rw [List.length_eq_zero_iff.mp hlen.symm]
      exact .nil
  | cons b floors ih =>
      cases ps with
      | nil => simp at hlen
      | cons p ps =>
          obtain ⟨⟨hb, hgap⟩, hgaps⟩ := List.isChain_cons_cons.mp hgaps
          have hprime := hp p (by simp)
          have hbp : b ≤ p := le_of_not_gt fun hlt =>
            hgap p (Finset.mem_Ioo.mpr ⟨hcut p (by simp), hlt⟩) hprime
          obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
          exact .cons ⟨hb, hbp, hprime⟩
            (ih hgaps (by simpa using hlen) htail (fun q hq => hp q (by simp [hq]))
              (fun q hq => hbp.trans_lt (hhead q hq)))

/-- If a ranked prime exceeds the cutoff, the listed floors bound its suffix. -/
private theorem rankBound {n q cut : ℕ} {fixed tail floors : List ℕ} {a b : ℚ}
    (ha : n.Abundant) (hs : n.primeFactors.sort = [3, 7] ++ fixed ++ q :: tail)
    (h3 : (3 ^ n.factorization 3).abundancyIndex ≤ a)
    (h7 : (7 ^ n.factorization 7).abundancyIndex ≤ b)
    (hlen : floors.length = (q :: tail).length)
    (hgaps : List.IsChain (fun l u => 1 < u ∧ ∀ p ∈ Finset.Ioo l u, ¬ p.Prime)
      (cut :: floors))
    (hle : a * b * ((fixed ++ floors).map fun p => (p : ℚ) / ((p : ℚ) - 1)).prod ≤ 2) :
    q ≤ cut := by
  by_contra! hq
  have hsort : (q :: tail).Pairwise (· < ·) := by
    have h := n.primeFactors.sortedLT_sort.pairwise
    rw [hs, List.pairwise_append] at h
    exact h.2.1
  have hfixed : List.Forall₂ (fun u p => 1 < u ∧ u ≤ p ∧ p.Prime) fixed fixed :=
    List.forall₂_same.mpr fun p hp => by
      have hmem : p ∈ n.primeFactors.sort := by simp [hs, hp]
      exact ⟨(prime_of_sorted_mem hmem).one_lt, le_rfl, prime_of_sorted_mem hmem⟩
  have hfloor := rankedFloors hgaps hlen hsort
    (fun p hp => prime_of_sorted_mem (n := n) (by simp [hs, hp]))
    (fun p hp => (List.mem_cons.mp hp).elim (fun he => he.symm ▸ hq)
      (fun hm => hq.trans ((List.pairwise_cons.mp hsort).1 p hm)))
  have htail := rankedIndex_le n (List.rel_append hfixed hfloor)
  have hi := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [sortedIndex ha.pos.ne', hs] at hi
  change 2 < (3 ^ n.factorization 3).abundancyIndex *
    ((7 ^ n.factorization 7).abundancyIndex *
      ((fixed ++ q :: tail).map fun p => (p ^ n.factorization p).abundancyIndex).prod) at hi
  rw [← mul_assoc] at hi
  have hp := mul_le_mul h3 h7 (index_nonneg _) ((index_nonneg _).trans h3)
  exact (hi.trans_le (mul_le_mul hp htail
    (List.prod_nonneg fun x hx => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact index_nonneg _)
    ((mul_nonneg (index_nonneg _) (index_nonneg _)).trans hp))).not_ge hle

private theorem indexThreeOne {n : ℕ} (h : n.factorization 3 = 1) :
    (3 ^ n.factorization 3).abundancyIndex ≤ 4 / 3 := by
  norm_num [h, Nat.abundancyIndex, Nat.sum_divisors_prime_pow Nat.prime_three,
    Finset.sum_range_succ]

private theorem indexThreeTwo {n : ℕ} (h : n.factorization 3 = 2) :
    (3 ^ n.factorization 3).abundancyIndex ≤ 13 / 9 := by
  rw [h, Nat.abundancyIndex, Nat.sum_divisors_prime_pow Nat.prime_three]
  norm_num [Finset.sum_range_succ]

private theorem indexSevenOne {n : ℕ} (h : n.factorization 7 = 1) :
    (7 ^ n.factorization 7).abundancyIndex ≤ 8 / 7 := by
  rw [h, Nat.abundancyIndex, Nat.sum_divisors_prime_pow Nat.prime_seven]
  norm_num [Finset.sum_range_succ]

private theorem indexThree (n : ℕ) : (3 ^ n.factorization 3).abundancyIndex ≤ 3 / 2 := by
  have h := primePowerIndex_le Nat.prime_three (n.factorization 3)
  norm_num at h
  exact h

private theorem indexSeven (n : ℕ) : (7 ^ n.factorization 7).abundancyIndex ≤ 7 / 6 := by
  have h := primePowerIndex_le Nat.prime_seven (n.factorization 7)
  norm_num at h
  exact h

private theorem thirdPrime_le_29 {n p q r s t : ℕ} (ha : n.Abundant)
    (hs : n.primeFactors.sort = [3, 7, p, q, r, s, t]) :
    p ≤ 29 := by
  exact rankBound (fixed := []) (floors := [31, 37, 41, 43, 47])
    ha hs (indexThree n) (indexSeven n) rfl (by decide +kernel) (by norm_num)

private theorem ranksIncreasing {n p q r s t : ℕ}
    (hs : n.primeFactors.sort = [3, 7, p, q, r, s, t]) :
    7 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t := by
  have h := n.primeFactors.sortedLT_sort.pairwise.isChain
  rw [hs] at h
  simpa [List.isChain_cons_cons] using h

private theorem primeCandidates {p lo hi : ℕ} {candidates : List ℕ}
    (hp : p.Prime) (hlo : lo ≤ p) (hhi : p ≤ hi)
    (h : ∀ k ∈ Finset.Icc lo hi, k.Prime → k ∈ candidates) : p ∈ candidates :=
  h p (Finset.mem_Icc.mpr ⟨hlo, hhi⟩) hp

private theorem thirdOne {n p q r s t : ℕ} (hn : n ≠ 0)
    (hs : n.primeFactors.sort = [3, 7, p, q, r, s, t])
    (hd : 11 ∣ n ∨ 13 ∣ n) : p = 11 ∨ p = 13 := by
  have ⟨h7p, hpq, hqr, hrs, hst⟩ := ranksIncreasing hs
  have hp : p.Prime := prime_of_sorted_mem (n := n) (by simp [hs])
  have hupper : p ≤ 13 := by
    rcases hd with h11 | h13
    · have hm := sorted_mem_of_prime_dvd hn (by decide : Nat.Prime 11) h11
      simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hm
      omega
    · have hm := sorted_mem_of_prime_dvd hn (by decide : Nat.Prime 13) h13
      simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hm
      omega
  simpa using primeCandidates (candidates := [11, 13]) hp (by omega : 8 ≤ p) hupper
    (by decide +kernel)

private theorem elevenBounds {n q r s t : ℕ} (ha : n.Abundant)
    (hs : n.primeFactors.sort = [3, 7, 11, q, r, s, t]) (he : n.factorization 3 = 1) :
    ((q = 13 ∧ r ≤ 31) ∨ (q = 17 ∧ r ≤ 23) ∨ (q = 19 ∧ r = 23)) ∧
    (n.factorization 7 = 1 → (q = 13 ∧ r ≤ 23) ∨ (q = 17 ∧ r = 19)) := by
  have ⟨_, h11q, hqr, _, _⟩ := ranksIncreasing hs
  have hq : q.Prime := prime_of_sorted_mem (n := n) (by simp [hs])
  have hr : r.Prime := prime_of_sorted_mem (n := n) (by simp [hs])
  have h3 := indexThreeOne he
  have h7 := indexSeven n
  have hq19 : q ≤ 19 := rankBound (fixed := [11]) (floors := [23, 29, 31, 37])
    ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  have hcases : q = 13 ∨ q = 17 ∨ q = 19 := by
    simpa using primeCandidates (candidates := [13, 17, 19]) hq
      (by omega : 12 ≤ q) hq19 (by decide +kernel)
  rcases hcases with rfl | rfl | rfl
  · have hr31 : r ≤ 31 := rankBound (fixed := [11, 13]) (floors := [37, 41, 43])
      ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
    refine ⟨Or.inl ⟨rfl, hr31⟩, fun he7 => Or.inl ⟨rfl, ?_⟩⟩
    exact rankBound (fixed := [11, 13]) (floors := [29, 31, 37])
      ha hs h3 (indexSevenOne he7) rfl (by decide +kernel) (by norm_num)
  · have hr23 : r ≤ 23 := rankBound (fixed := [11, 17]) (floors := [29, 31, 37])
      ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
    refine ⟨Or.inr (Or.inl ⟨rfl, hr23⟩), fun he7 => Or.inr ⟨rfl, ?_⟩⟩
    have hr19 : r ≤ 19 := rankBound (fixed := [11, 17]) (floors := [23, 29, 31])
      ha hs h3 (indexSevenOne he7) rfl (by decide +kernel) (by norm_num)
    simpa using primeCandidates (candidates := [19]) hr (by omega : 18 ≤ r) hr19
      (by decide +kernel)
  · have hr23 : r ≤ 23 := rankBound (fixed := [11, 19]) (floors := [29, 31, 37])
      ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
    have hre : r = 23 := by
      simpa using primeCandidates (candidates := [23]) hr (by omega : 20 ≤ r) hr23
        (by decide +kernel)
    refine ⟨Or.inr (Or.inr ⟨rfl, hre⟩), fun he7 => ?_⟩
    have : 19 ≤ 17 := rankBound (fixed := [11]) (floors := [19, 23, 29, 31])
      ha hs h3 (indexSevenOne he7) rfl (by decide +kernel) (by norm_num)
    omega

private theorem thirteenBounds {n q r s t : ℕ} (ha : n.Abundant)
    (hs : n.primeFactors.sort = [3, 7, 13, q, r, s, t]) (he : n.factorization 3 = 1) :
    q = 17 ∧
    ((r = 19 ∧ s = 23 ∧ t ≤ 79) ∨ (r = 19 ∧ s = 29 ∧ t ≤ 47) ∨
      (r = 19 ∧ s = 31 ∧ t ≤ 41) ∨ (r = 23 ∧ s = 29 ∧ t = 31)) ∧
    (n.factorization 7 = 1 → r = 19 ∧ s = 23 ∧ t ≤ 31) := by
  obtain ⟨_, h13q, hqr, hrs, hst⟩ := ranksIncreasing hs
  have hq : q.Prime := prime_of_sorted_mem (n := n) (by simp [hs])
  have hr : r.Prime := prime_of_sorted_mem (n := n) (by simp [hs])
  have hpS : s.Prime := prime_of_sorted_mem (n := n) (by simp [hs])
  have ht : t.Prime := prime_of_sorted_mem (n := n) (by simp [hs])
  have h3 := indexThreeOne he
  have h7 := indexSeven n
  have hq17 : q ≤ 17 := rankBound (fixed := [13]) (floors := [19, 23, 29, 31])
    ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  have hqe : q = 17 := by
    simpa using primeCandidates (candidates := [17]) hq (by omega : 14 ≤ q) hq17
      (by decide +kernel)
  subst q
  have hr23 : r ≤ 23 := rankBound (fixed := [13, 17]) (floors := [29, 31, 37])
    ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  have hrCases : r = 19 ∨ r = 23 := by
    simpa using primeCandidates (candidates := [19, 23]) hr (by omega : 18 ≤ r) hr23
      (by decide +kernel)
  refine ⟨rfl, ?_, ?_⟩
  · rcases hrCases with rfl | rfl
    · have hs31 : s ≤ 31 := rankBound (fixed := [13, 17, 19]) (floors := [37, 41])
        ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
      have hsCases : s = 23 ∨ s = 29 ∨ s = 31 := by
        simpa using primeCandidates (candidates := [23, 29, 31]) hpS (by omega : 20 ≤ s) hs31
          (by decide +kernel)
      rcases hsCases with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rankBound (fixed := [13, 17, 19, 23]) (floors := [83])
          ha hs h3 h7 rfl (by decide +kernel) (by norm_num)⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl,
          rankBound (fixed := [13, 17, 19, 29]) (floors := [53])
            ha hs h3 h7 rfl (by decide +kernel) (by norm_num)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
          rankBound (fixed := [13, 17, 19, 31]) (floors := [43])
            ha hs h3 h7 rfl (by decide +kernel) (by norm_num)⟩))
    · have hs29 : s ≤ 29 := rankBound (fixed := [13, 17, 23]) (floors := [31, 37])
        ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
      have hse : s = 29 := by
        simpa using primeCandidates (candidates := [29]) hpS (by omega : 24 ≤ s) hs29
          (by decide +kernel)
      subst s
      have ht31 : t ≤ 31 := rankBound (fixed := [13, 17, 23, 29]) (floors := [37])
        ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
      have hte : t = 31 := by
        simpa using primeCandidates (candidates := [31]) ht (by omega : 30 ≤ t) ht31
          (by decide +kernel)
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hte⟩))
  · intro he7
    have h7one := indexSevenOne he7
    have hr19 : r ≤ 19 := rankBound (fixed := [13, 17]) (floors := [23, 29, 31])
      ha hs h3 h7one rfl (by decide +kernel) (by norm_num)
    have hre : r = 19 := by omega
    subst r
    have hs23 : s ≤ 23 := rankBound (fixed := [13, 17, 19]) (floors := [29, 31])
      ha hs h3 h7one rfl (by decide +kernel) (by norm_num)
    have hse : s = 23 := by
      simpa using primeCandidates (candidates := [23]) hpS (by omega : 20 ≤ s) hs23
        (by decide +kernel)
    subst s
    have ht31 : t ≤ 31 := rankBound (fixed := [13, 17, 19, 23]) (floors := [37])
      ha hs h3 h7one rfl (by decide +kernel) (by norm_num)
    exact ⟨rfl, rfl, ht31⟩

private theorem thirdCandidates {n p q r s t : ℕ} (ha : n.Abundant)
    (hs : n.primeFactors.sort = [3, 7, p, q, r, s, t]) :
    p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
  have hp : p.Prime := prime_of_sorted_mem (n := n) (by simp [hs])
  have hmin := (ranksIncreasing hs).1
  have hmax := thirdPrime_le_29 ha hs
  simpa using primeCandidates (candidates := [11, 13, 17, 19, 23, 29]) hp
    (by omega : 8 ≤ p) hmax (by decide +kernel)

private theorem twoBounds {n p q r s t : ℕ} (ha : n.Abundant)
    (hs : n.primeFactors.sort = [3, 7, p, q, r, s, t]) (he : n.factorization 3 = 2) :
    (p = 11 ∧ q ≤ if n.factorization 7 = 1 then 37 else 43) ∨
    (p = 13 ∧ q ≤ if n.factorization 7 = 1 then 29 else 37) ∨
    (p = 17 ∧ q ≤ if n.factorization 7 = 1 then 23 else 29) ∨
    (p = 19 ∧ q ≤ if n.factorization 7 = 1 then 23 else 29) := by
  have h3 := indexThreeTwo he
  have h7 := indexSeven n
  have hp19 : p ≤ 19 := rankBound (fixed := []) (floors := [23, 29, 31, 37, 41])
    ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  rcases thirdCandidates ha hs with rfl | rfl | rfl | rfl | rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    by_cases h : n.factorization 7 = 1
    · rw [if_pos h]
      exact rankBound (fixed := [11]) (floors := [41, 43, 47, 53])
        ha hs h3 (indexSevenOne h) rfl (by decide +kernel) (by norm_num)
    · rw [if_neg h]
      exact rankBound (fixed := [11]) (floors := [47, 53, 59, 61])
        ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  · right; left
    refine ⟨rfl, ?_⟩
    by_cases h : n.factorization 7 = 1
    · rw [if_pos h]
      exact rankBound (fixed := [13]) (floors := [31, 37, 41, 43])
        ha hs h3 (indexSevenOne h) rfl (by decide +kernel) (by norm_num)
    · rw [if_neg h]
      exact rankBound (fixed := [13]) (floors := [41, 43, 47, 53])
        ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  · right; right; left
    refine ⟨rfl, ?_⟩
    by_cases h : n.factorization 7 = 1
    · rw [if_pos h]
      exact rankBound (fixed := [17]) (floors := [29, 31, 37, 41])
        ha hs h3 (indexSevenOne h) rfl (by decide +kernel) (by norm_num)
    · rw [if_neg h]
      exact rankBound (fixed := [17]) (floors := [31, 37, 41, 43])
        ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  · right; right; right
    refine ⟨rfl, ?_⟩
    by_cases h : n.factorization 7 = 1
    · rw [if_pos h]
      exact rankBound (fixed := [19]) (floors := [29, 31, 37, 41])
        ha hs h3 (indexSevenOne h) rfl (by decide +kernel) (by norm_num)
    · rw [if_neg h]
      exact rankBound (fixed := [19]) (floors := [31, 37, 41, 43])
        ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  · omega
  · omega

private theorem higherBounds {n p q r s t : ℕ} (ha : n.Abundant)
    (hs : n.primeFactors.sort = [3, 7, p, q, r, s, t]) :
    (p = 11 ∧ q ≤ if n.factorization 7 = 1 then 61 else 101) ∨
    (p = 13 ∧ q ≤ if n.factorization 7 = 1 then 47 else 67) ∨
    (p = 17 ∧ q ≤ if n.factorization 7 = 1 then 37 else 47) ∨
    (p = 19 ∧ q ≤ if n.factorization 7 = 1 then 31 else 43) ∨
    (p = 23 ∧ q ≤ if n.factorization 7 = 1 then 29 else 37) ∨
    (p = 29 ∧ q = 31 ∧ 2 ≤ n.factorization 7) := by
  have h3 := indexThree n
  have h7 := indexSeven n
  rcases thirdCandidates ha hs with rfl | rfl | rfl | rfl | rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    by_cases h : n.factorization 7 = 1
    · rw [if_pos h]
      exact rankBound (fixed := [11]) (floors := [67, 71, 73, 79])
        ha hs h3 (indexSevenOne h) rfl (by decide +kernel) (by norm_num)
    · rw [if_neg h]
      exact rankBound (fixed := [11]) (floors := [103, 107, 109, 113])
        ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  · right; left
    refine ⟨rfl, ?_⟩
    by_cases h : n.factorization 7 = 1
    · rw [if_pos h]
      exact rankBound (fixed := [13]) (floors := [53, 59, 61, 67])
        ha hs h3 (indexSevenOne h) rfl (by decide +kernel) (by norm_num)
    · rw [if_neg h]
      exact rankBound (fixed := [13]) (floors := [71, 73, 79, 83])
        ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  · right; right; left
    refine ⟨rfl, ?_⟩
    by_cases h : n.factorization 7 = 1
    · rw [if_pos h]
      exact rankBound (fixed := [17]) (floors := [41, 43, 47, 53])
        ha hs h3 (indexSevenOne h) rfl (by decide +kernel) (by norm_num)
    · rw [if_neg h]
      exact rankBound (fixed := [17]) (floors := [53, 59, 61, 67])
        ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  · right; right; right; left
    refine ⟨rfl, ?_⟩
    by_cases h : n.factorization 7 = 1
    · rw [if_pos h]
      exact rankBound (fixed := [19]) (floors := [37, 41, 43, 47])
        ha hs h3 (indexSevenOne h) rfl (by decide +kernel) (by norm_num)
    · rw [if_neg h]
      exact rankBound (fixed := [19]) (floors := [47, 53, 59, 61])
        ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  · right; right; right; right; left
    refine ⟨rfl, ?_⟩
    by_cases h : n.factorization 7 = 1
    · rw [if_pos h]
      exact rankBound (fixed := [23]) (floors := [31, 37, 41, 43])
        ha hs h3 (indexSevenOne h) rfl (by decide +kernel) (by norm_num)
    · rw [if_neg h]
      exact rankBound (fixed := [23]) (floors := [41, 43, 47, 53])
        ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
  · right; right; right; right; right
    have hpq := (ranksIncreasing hs).2.1
    have hq31 : q ≤ 31 := rankBound (fixed := [29]) (floors := [37, 41, 43, 47])
      ha hs h3 h7 rfl (by decide +kernel) (by norm_num)
    have hqe : q = 31 := by
      simpa using primeCandidates (candidates := [31]) (prime_of_sorted_mem (n := n) (by simp [hs]))
        (by omega : 30 ≤ q) hq31 (by decide +kernel)
    refine ⟨rfl, hqe, ?_⟩
    have hd7 : 7 ∣ n := dvd_of_sorted_mem (by simp [hs])
    have hpos := Nat.prime_seven.factorization_pos_of_dvd ha.pos.ne' hd7
    by_contra! hlt
    have h : n.factorization 7 = 1 := by omega
    have : q ≤ 29 := rankBound (fixed := [29]) (floors := [31, 37, 41, 43])
      ha hs h3 (indexSevenOne h) rfl (by decide +kernel) (by norm_num)
    omega

private theorem sortedFactorization {n : ℕ} (hn : n ≠ 0) :
    n = (n.primeFactors.sort.map fun p => p ^ n.factorization p).prod := by
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  exact Nat.prod_primeFactors_pow_factorization hn

private theorem powerProduct_dvd {n : ℕ} {ps qs es : List ℕ} (hn : n ≠ 0)
    (hs : n.primeFactors.sort = ps ++ qs)
    (he : List.Forall₂ (fun p e => e ≤ n.factorization p) ps es) :
    (List.zipWith (fun p e => p ^ e) ps es).prod ∣ n := by
  have hd : (List.zipWith (fun p e => p ^ e) ps es).prod ∣
      (ps.map fun p => p ^ n.factorization p).prod := by
    clear hs
    induction he with
    | nil => exact dvd_rfl
    | cons hle _ ih =>
        simp only [List.zipWith_cons_cons, List.map_cons, List.prod_cons]
        exact Nat.mul_dvd_mul (pow_dvd_pow _ hle) ih
  rw [sortedFactorization hn, hs, List.map_append, List.prod_append]
  exact hd.trans (dvd_mul_right _ _)

private theorem val_pos_of_sorted_mem {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors.sort) :
    0 < n.factorization p :=
  (prime_of_sorted_mem hp).factorization_pos_of_dvd hn (dvd_of_sorted_mem hp)

private theorem floorProduct_le {floors ps : List ℕ}
    (h : List.Forall₂ (fun b p => 1 < b ∧ b ≤ p ∧ p.Prime) floors ps) :
    floors.prod ≤ ps.prod := by
  induction h with
  | nil => exact le_rfl
  | cons hbp _ ih => exact Nat.mul_le_mul hbp.2.1 ih

/-- The five primes after seven are at least eleven through twenty-three. -/
private theorem sizeLower {n p q r s t a b : ℕ} (hn : 0 < n)
    (hs : n.primeFactors.sort = [3, 7, p, q, r, s, t])
    (h3 : a ≤ n.factorization 3) (h7 : b ≤ n.factorization 7) :
    3 ^ a * (7 ^ b * (11 * (13 * (17 * (19 * 23))))) ≤ n := by
  have hsort := n.primeFactors.sortedLT_sort.pairwise
  rw [hs] at hsort
  have htail := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2)
  have floor : List.Forall₂ (fun b p => 1 < b ∧ b ≤ p ∧ p.Prime)
      [11, 13, 17, 19, 23] [p, q, r, s, t] :=
    rankedFloors (cut := 7) (by decide +kernel) rfl htail.2
      (fun u hu => prime_of_sorted_mem (n := n) (by simp [hs, hu]))
      htail.1
  have hpos (u : ℕ) (hu : u ∈ [p, q, r, s, t]) : 1 ≤ n.factorization u :=
    val_pos_of_sorted_mem hn.ne' (by simp [hs, hu])
  have hd := powerProduct_dvd (ps := [3, 7, p, q, r, s, t]) (qs := [])
    (es := [a, b, 1, 1, 1, 1, 1]) hn.ne' (by simpa using hs)
    (.cons h3 (.cons h7 (.cons (hpos p (by simp)) (.cons (hpos q (by simp))
      (.cons (hpos r (by simp)) (.cons (hpos s (by simp)) (.cons (hpos t (by simp)) .nil)))))))
  calc
    _ ≤ 3 ^ a * (7 ^ b * [p, q, r, s, t].prod) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by simpa using floorProduct_le floor))
    _ ≤ n := Nat.le_of_dvd hn (by simpa using hd)

private theorem exponentBounds {n p q r s t : ℕ} (hn : 0 < n) (hsize : n < 10 ^ 21)
    (hs : n.primeFactors.sort = [3, 7, p, q, r, s, t])
    (he : 2 ≤ n.factorization 3) : n.factorization 3 ≤ 29 ∧ n.factorization 7 ≤ 16 := by
  constructor
  · by_contra! h
    have h7 : 1 ≤ n.factorization 7 := val_pos_of_sorted_mem hn.ne' (by simp [hs])
    have hlo := sizeLower hn hs (show 30 ≤ n.factorization 3 by omega) h7
    exact hsize.not_ge (le_trans (by decide) hlo)
  · by_contra! h
    have hlo := sizeLower hn hs he (show 17 ≤ n.factorization 7 by omega)
    exact hsize.not_ge (le_trans (by decide) hlo)

private theorem index_mul {m k : ℕ} (h : m.Coprime k) :
    (m * k).abundancyIndex = m.abundancyIndex * k.abundancyIndex := by
  simp only [Nat.abundancyIndex, h.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]

private theorem fourPowerIndex (a b c d : ℕ) :
    (3 ^ a * (7 ^ b * (11 ^ c * 13 ^ d))).abundancyIndex =
      ((∑ i ∈ Finset.range (a + 1), (3 : ℚ) ^ i) / (3 : ℚ) ^ a) *
        (((∑ i ∈ Finset.range (b + 1), (7 : ℚ) ^ i) / (7 : ℚ) ^ b) *
          (((∑ i ∈ Finset.range (c + 1), (11 : ℚ) ^ i) / (11 : ℚ) ^ c) *
            ((∑ i ∈ Finset.range (d + 1), (13 : ℚ) ^ i) / (13 : ℚ) ^ d))) := by
  have powers {p q : ℕ} (x y : ℕ) (h : Nat.Coprime p q) : (p ^ x).Coprime (q ^ y) :=
    (h.pow_left x).pow_right y
  rw [index_mul ((powers a b (by decide : Nat.Coprime 3 7)).mul_right
        ((powers a c (by decide : Nat.Coprime 3 11)).mul_right
          (powers a d (by decide : Nat.Coprime 3 13)))),
    index_mul ((powers b c (by decide : Nat.Coprime 7 11)).mul_right
      (powers b d (by decide : Nat.Coprime 7 13))),
    index_mul (powers c d (by decide : Nat.Coprime 11 13)),
    primePowerIndex_eq Nat.prime_three, primePowerIndex_eq Nat.prime_seven,
    primePowerIndex_eq (show Nat.Prime 11 by decide),
    primePowerIndex_eq (show Nat.Prime 13 by decide)]
  norm_num

private theorem index_lt_two_of_mul_dvd {n m p : ℕ} (hn : 0 < n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hm : 0 < m) (hp : 1 < p) (hd : m * p ∣ n) : m.abundancyIndex < 2 := by
  have hlt : m < m * p := by simpa using Nat.mul_lt_mul_of_pos_left hp hm
  have hdef := hprim m (Nat.mem_properDivisors.mpr
    ⟨(dvd_mul_right m p).trans hd, hlt.trans_le (Nat.le_of_dvd hn hd)⟩)
  have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
  rw [Nat.abundancyIndex, div_lt_iff₀ (by exact_mod_cast hm)]
  exact_mod_cast (by unfold Nat.Deficient at hdef; omega :
    (∑ i ∈ m.divisors, i) < 2 * m)

private theorem corePower_dvd {n r s t a b c d e f : ℕ} (hn : n ≠ 0)
    (hs : n.primeFactors.sort = [3, 7, 11, 13, r, s, t])
    (h3 : a ≤ n.factorization 3) (h7 : b ≤ n.factorization 7)
    (h11 : c ≤ n.factorization 11) (h13 : d ≤ n.factorization 13)
    (hr : e ≤ n.factorization r) (hS : f ≤ n.factorization s) :
    3 ^ a * (7 ^ b * (11 ^ c * (13 ^ d * (r ^ e * s ^ f)))) ∣ n := by
  have hd := powerProduct_dvd (ps := [3, 7, 11, 13, r, s]) (qs := [t])
    (es := [a, b, c, d, e, f]) hn hs
    (.cons h3 (.cons h7 (.cons h11 (.cons h13 (.cons hr (.cons hS .nil))))))
  simpa using hd

/-- The first five primes give a proper divisor even at their smallest exponents. -/
private theorem fifthIndex {n r s t a b : ℕ} (hn : 0 < n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hs : n.primeFactors.sort = [3, 7, 11, 13, r, s, t])
    (h3 : a ≤ n.factorization 3) (h7 : b ≤ n.factorization 7) :
    (3 ^ a * (7 ^ b * (11 ^ 1 * 13 ^ 1))).abundancyIndex * ((r : ℚ) + 1) <
      2 * (r : ℚ) := by
  let m : ℕ := 3 ^ a * (7 ^ b * (11 * 13))
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors.sort) : 1 ≤ n.factorization p :=
    val_pos_of_sorted_mem hn.ne' hp
  have hd : (m * r) * s ∣ n := by
    simpa only [m, Nat.mul_assoc, pow_one] using corePower_dvd hn.ne' hs h3 h7
      (hpos 11 (by simp [hs])) (hpos 13 (by simp [hs]))
      (hpos r (by simp [hs])) (hpos s (by simp [hs]))
  have hr : r.Prime := prime_of_sorted_mem (n := n) (by simp [hs])
  have hS : s.Prime := prime_of_sorted_mem (n := n) (by simp [hs])
  have hlt := (ranksIncreasing hs).2.2.1
  have hi := index_lt_two_of_mul_dvd hn hprim (show 0 < m * r by positivity) hS.one_lt hd
  have hcop (p : ℕ) (hp : p.Prime) (hpr : p < r) : p.Coprime r :=
    (Nat.coprime_primes hp hr).mpr hpr.ne
  have hmr : m.Coprime r :=
    ((hcop 3 Nat.prime_three (by omega)).pow_left a).mul_left
      (((hcop 7 Nat.prime_seven (by omega)).pow_left b).mul_left
        ((hcop 11 (by decide) (by omega)).mul_left (hcop 13 (by decide) hlt)))
  have hrIndex : r.abundancyIndex = ((r : ℚ) + 1) / (r : ℚ) := by
    simpa [Finset.sum_range_succ, add_comm] using primePowerIndex_eq hr 1
  rw [index_mul hmr, hrIndex, ← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hr.pos)] at hi
  simpa [m] using hi

private theorem twoCore {n r s t : ℕ} (hn : 0 < n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hs : n.primeFactors.sort = [3, 7, 11, 13, r, s, t]) (he : n.factorization 3 = 2) :
    (if n.factorization 7 = 1 then 32 else 76) < r := by
  have h7 : 1 ≤ n.factorization 7 := val_pos_of_sorted_mem hn.ne' (by simp [hs])
  by_cases hb : n.factorization 7 = 1
  · rw [if_pos hb]
    have hi := fifthIndex hn hprim hs he.ge h7
    rw [fourPowerIndex] at hi
    norm_num [Finset.sum_range_succ] at hi
    have : (32 : ℚ) < r := by linarith
    exact_mod_cast this
  · rw [if_neg hb]
    have hi := fifthIndex hn hprim hs he.ge (show 2 ≤ n.factorization 7 by omega)
    rw [fourPowerIndex] at hi
    norm_num [Finset.sum_range_succ] at hi
    have : (76 : ℚ) < r := by linarith
    exact_mod_cast this

/-- Increasing any of these four exponents makes the four-prime divisor abundant. -/
private theorem higherCore {n r s t : ℕ} (hn : 0 < n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hs : n.primeFactors.sort = [3, 7, 11, 13, r, s, t]) (he : 3 ≤ n.factorization 3) :
    n.factorization 3 = 3 ∧ n.factorization 7 = 1 ∧
      n.factorization 11 = 1 ∧ n.factorization 13 = 1 ∧ 182 < r := by
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors.sort) : 1 ≤ n.factorization p :=
    val_pos_of_sorted_mem hn.ne' hp
  have h7 := hpos 7 (by simp [hs])
  have h11 := hpos 11 (by simp [hs])
  have h13 := hpos 13 (by simp [hs])
  have hr : r.Prime := prime_of_sorted_mem (n := n) (by simp [hs])
  have hcore (a b c d : ℕ)
      (ha : a ≤ n.factorization 3) (hb : b ≤ n.factorization 7)
      (hc : c ≤ n.factorization 11) (hd : d ≤ n.factorization 13) :
      (3 ^ a * (7 ^ b * (11 ^ c * 13 ^ d))).abundancyIndex < 2 := by
    apply index_lt_two_of_mul_dvd hn hprim (by positivity) hr.one_lt
    simpa [Nat.mul_assoc] using corePower_dvd hn.ne' hs ha hb hc hd (hpos r (by simp [hs]))
      (Nat.zero_le (n.factorization s))
  have e3 : n.factorization 3 = 3 := by
    by_contra h
    have hi := hcore 4 1 1 1 (by omega) h7 h11 h13
    rw [fourPowerIndex] at hi
    norm_num [Finset.sum_range_succ] at hi
  have e7 : n.factorization 7 = 1 := by
    by_contra h
    have hi := hcore 3 2 1 1 he (by omega) h11 h13
    rw [fourPowerIndex] at hi
    norm_num [Finset.sum_range_succ] at hi
  have e11 : n.factorization 11 = 1 := by
    by_contra h
    have hi := hcore 3 1 2 1 he h7 (by omega) h13
    rw [fourPowerIndex] at hi
    norm_num [Finset.sum_range_succ] at hi
  have e13 : n.factorization 13 = 1 := by
    by_contra h
    have hi := hcore 3 1 1 2 he h7 h11 (by omega)
    rw [fourPowerIndex] at hi
    norm_num [Finset.sum_range_succ] at hi
  refine ⟨e3, e7, e11, e13, ?_⟩
  have hi := fifthIndex hn hprim hs he h7
  rw [fourPowerIndex] at hi
  norm_num [Finset.sum_range_succ] at hi
  have : (182 : ℚ) < r := by linarith
  exact_mod_cast this

def H1 : Prop :=
  ∀ n q r s t : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.sort = [3, 7, 11, q, r, s, t] → n.factorization 3 = 1 →
    ((q = 13 ∧ r ≤ 31) ∨ (q = 17 ∧ r ≤ 23) ∨ (q = 19 ∧ r = 23)) →
    (n.factorization 7 = 1 → (q = 13 ∧ r ≤ 23) ∨ (q = 17 ∧ r = 19)) →
    n.Pseudoperfect

def H2 : Prop :=
  ∀ n r s t : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.sort = [3, 7, 13, 17, r, s, t] → n.factorization 3 = 1 →
    ((r = 19 ∧ s = 23 ∧ t ≤ 79) ∨ (r = 19 ∧ s = 29 ∧ t ≤ 47) ∨
      (r = 19 ∧ s = 31 ∧ t ≤ 41) ∨ (r = 23 ∧ s = 29 ∧ t = 31)) →
    (n.factorization 7 = 1 → r = 19 ∧ s = 23 ∧ t ≤ 31) →
    n.Pseudoperfect

def H3 : Prop :=
  ∀ n p q r s t : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.sort = [3, 7, p, q, r, s, t] → n.factorization 3 = 2 →
    n.factorization 7 ≤ 16 →
    ((p = 11 ∧ q ≤ if n.factorization 7 = 1 then 37 else 43) ∨
      (p = 13 ∧ q ≤ if n.factorization 7 = 1 then 29 else 37) ∨
      (p = 17 ∧ q ≤ if n.factorization 7 = 1 then 23 else 29) ∨
      (p = 19 ∧ q ≤ if n.factorization 7 = 1 then 23 else 29)) →
    (p = 11 → q = 13 → (if n.factorization 7 = 1 then 32 else 76) < r) →
    n.Pseudoperfect

def H4 : Prop :=
  ∀ n p q r s t : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.sort = [3, 7, p, q, r, s, t] →
    3 ≤ n.factorization 3 → n.factorization 3 ≤ 29 → n.factorization 7 ≤ 16 →
    ((p = 11 ∧ q ≤ if n.factorization 7 = 1 then 61 else 101) ∨
      (p = 13 ∧ q ≤ if n.factorization 7 = 1 then 47 else 67) ∨
      (p = 17 ∧ q ≤ if n.factorization 7 = 1 then 37 else 47) ∨
      (p = 19 ∧ q ≤ if n.factorization 7 = 1 then 31 else 43) ∨
      (p = 23 ∧ q ≤ if n.factorization 7 = 1 then 29 else 37) ∨
      (p = 29 ∧ q = 31 ∧ 2 ≤ n.factorization 7)) →
    (p = 11 → q = 13 → n.factorization 3 = 3 ∧ n.factorization 7 = 1 ∧
      n.factorization 11 = 1 ∧ n.factorization 13 = 1 ∧ 182 < r) →
    n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hsize ho ha hprim hcard hd3 hn5 hd7 _ hsmall
  obtain ⟨p, q, r, s, t, hs⟩ := orderedFactors ho hcard hd3 hn5 hd7
  by_cases hone : n.factorization 3 = 1
  · rcases thirdOne ha.pos.ne' hs (hsmall hone) with rfl | rfl
    · obtain ⟨hprimes, hexp⟩ := elevenBounds ha hs hone
      exact h1 n q r s t hsize ho ha hprim hs hone hprimes hexp
    · obtain ⟨rfl, hprimes, hexp⟩ := thirteenBounds ha hs hone
      exact h2 n r s t hsize ho ha hprim hs hone hprimes hexp
  · have hpos := Nat.prime_three.factorization_pos_of_dvd ha.pos.ne' hd3
    have ⟨h3max, h7max⟩ := exponentBounds ha.pos hsize hs (by omega)
    by_cases htwo : n.factorization 3 = 2
    · apply h3 n p q r s t hsize ho ha hprim hs htwo h7max (twoBounds ha hs htwo)
      rintro rfl rfl
      exact twoCore ha.pos hprim hs htwo
    · have hthree : 3 ≤ n.factorization 3 := by omega
      apply h4 n p q r s t hsize ho ha hprim hs hthree h3max h7max (higherBounds ha hs)
      rintro rfl rfl
      exact higherCore ha.pos hprim hs hthree

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1
