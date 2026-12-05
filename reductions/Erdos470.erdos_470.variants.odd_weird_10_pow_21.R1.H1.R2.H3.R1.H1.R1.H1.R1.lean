import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1

/-!
Split by the least prime factor after three and five. The abundancy bound
excludes a third prime of nineteen or more and restricts the supports for
seventeen. Excesses six and eighteen are sums of fixed proper divisors.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1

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

private theorem exceedsBound {n p q r s a b c d : ℕ} {B : ℚ}
    (ha : n.Abundant) (h3 : n.factorization 3 = 1)
    (hs : n.primeFactors.sort = [3, 5, p, q, r, s])
    (h5 : powerIndex 5 (n.factorization 5) ≤ B)
    (hmin : a ≤ p ∧ b ≤ q ∧ c ≤ r ∧ d ≤ s)
    (hlo : 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ d) :
    2 < (4 / 3) * B * (ceiling a * (ceiling b * (ceiling c * ceiling d))) := by
  have htail := tailBound n (bs := [a, b, c, d]) (ps := [p, q, r, s])
    (.cons ⟨hlo.1, hmin.1⟩ (.cons ⟨hlo.2.1, hmin.2.1⟩
      (.cons ⟨hlo.2.2.1, hmin.2.2.1⟩ (.cons ⟨hlo.2.2.2, hmin.2.2.2⟩ .nil))))
  have hfirst : powerIndex 3 (n.factorization 3) = 4 / 3 := by
    norm_num [h3, powerIndex, Finset.sum_range_succ]
  have hi := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [sortedIndex ha.pos.ne', hs] at hi
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hfirst] at hi
  have htailNonneg := tailIndex_nonneg n [p, q, r, s]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at htail htailNonneg
  rw [mul_assoc]
  refine hi.trans_le (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact mul_le_mul h5 htail htailNonneg ((powerIndex_nonneg 5 _).trans h5)

private abbrev PrimeGap (a b : ℕ) : Prop :=
  ∀ k : Fin b, a < k.val → ¬ k.val.Prime

private theorem primeGeOfGap {a b p : ℕ} (hp : p.Prime) (h : a < p)
    (hgap : PrimeGap a b) : b ≤ p := by
  by_contra! hlt
  exact hgap ⟨p, hlt⟩ h hp

private theorem oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) :
    p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

private theorem eqHead {p q : ℕ} {tail : List ℕ}
    (h : p ∈ q :: tail) (hle : p ≤ q) (hs : (q :: tail).Pairwise (· < ·)) :
    p = q := by
  rcases List.mem_cons.mp h with he | hmem
  · exact he
  · exact ((not_lt_of_ge hle) ((List.pairwise_cons.mp hs).1 p hmem)).elim

private theorem threeDvd {n : ℕ} (ha : n.Abundant) (h3 : n.factorization 3 = 1) :
    3 ∣ n := by
  simpa using (Nat.prime_three.pow_dvd_iff_le_factorization (k := 1) ha.pos.ne').mpr h3.ge

private theorem lateSupport {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card = 6) (h3 : n.factorization 3 = 1) (h5 : 5 ∣ n)
    (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : ¬ 13 ∣ n) :
    2 ≤ n.factorization 5 ∧
      (n.primeFactors.sort = [3, 5, 17, 19, 29, 31] ∨
        ∃ t ∈ ({29, 31, 37, 41, 43} : Finset ℕ),
          n.primeFactors.sort = [3, 5, 17, 19, 23, t]) := by
  have hlen : n.primeFactors.sort.length = 6 := by simpa using hc
  obtain ⟨a, as, haList, haLen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨b, bs, hbList, hbLen⟩ := List.length_eq_succ_iff.mp haLen
  obtain ⟨p, q, r, s, hrest⟩ := List.length_eq_four.mp hbLen
  have hs : n.primeFactors.sort = [a, b, p, q, r, s] := by
    rw [← haList, ← hbList, hrest]
  have mem {x : ℕ} (hx : x ∈ [a, b, p, q, r, s]) : x.Prime ∧ x ∣ n ∧ Odd x := by
    have hm : x ∈ n.primeFactors := by simpa only [← hs, Finset.mem_sort] using hx
    have hd := Nat.dvd_of_mem_primeFactors hm
    exact ⟨Nat.prime_of_mem_primeFactors hm, hd, ho.of_dvd_nat hd⟩
  have inSort {x : ℕ} (hp : x.Prime) (hd : x ∣ n) : x ∈ [a, b, p, q, r, s] := by
    rw [← hs, Finset.mem_sort]
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, ha.pos.ne'⟩
  have order := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [hs] at order
  have h3d := threeDvd ha h3
  have ha3 : 3 ≤ a := by
    have h := mem (x := a) (by simp)
    obtain ⟨k, hk⟩ := h.2.2
    have := h.1.two_le
    omega
  have hae : a = 3 := (eqHead (inSort Nat.prime_three h3d) ha3 order).symm
  subst a
  have hb5 := oddGap (by decide : Odd 3) (mem (x := b) (by simp)).2.2
    ((List.pairwise_cons.mp order).1 b (by simp))
  have h5mem : 5 ∈ [b, p, q, r, s] := by
    simpa using inSort (by decide : Nat.Prime 5) h5
  have hbe : b = 5 := (eqHead h5mem hb5 (List.pairwise_cons.mp order).2).symm
  subst b
  have hp := mem (x := p) (by simp)
  have hq := mem (x := q) (by simp)
  have hr := mem (x := r) (by simp)
  have hsv := mem (x := s) (by simp)
  have order := (List.pairwise_cons.mp order).2
  have hp7 := oddGap (by decide : Odd 5) hp.2.2 ((List.pairwise_cons.mp order).1 p (by simp))
  have order := (List.pairwise_cons.mp order).2
  have hpq := (List.pairwise_cons.mp order).1 q (by simp)
  have order := (List.pairwise_cons.mp order).2
  have hqr := (List.pairwise_cons.mp order).1 r (by simp)
  have hrs := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 s (by simp)
  have hp17 : 17 ≤ p := by
    have hne7 : p ≠ 7 := fun he => h7 (he ▸ hp.2.1)
    have hne11 : p ≠ 11 := fun he => h11 (he ▸ hp.2.1)
    have hne13 : p ≠ 13 := fun he => h13 (he ▸ hp.2.1)
    have hne9 : p ≠ 9 := fun he => (by decide : ¬ Nat.Prime 9) (he ▸ hp.1)
    have hne15 : p ≠ 15 := fun he => (by decide : ¬ Nat.Prime 15) (he ▸ hp.1)
    obtain ⟨k, hk⟩ := hp.2.2
    omega
  have h5max : powerIndex 5 (n.factorization 5) ≤ 5 / 4 := by
    have hbound := powerIndex_le_ceiling (p := 5) (by decide) (n.factorization 5)
    norm_num [ceiling] at hbound
    exact hbound
  have exceeds (a b c d : ℕ) (hmin : a ≤ p ∧ b ≤ q ∧ c ≤ r ∧ d ≤ s)
      (hlo : 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ d) :
      2 < (4 / 3 : ℚ) * (5 / 4) * (ceiling a * (ceiling b * (ceiling c * ceiling d))) :=
    exceedsBound ha h3 hs h5max hmin hlo
  have tailMin (hq23 : 23 ≤ q) : 29 ≤ r ∧ 31 ≤ s := by
    have hr29 := primeGeOfGap hr.1 (show 23 < r by omega) (by decide : PrimeGap 23 29)
    exact ⟨hr29, by have := oddGap hr.2.2 hsv.2.2 hrs; omega⟩
  have hpe : p = 17 := by
    by_contra hne
    have hp19 : 19 ≤ p := by
      obtain ⟨k, hk⟩ := hp.2.2
      omega
    have hq23 := primeGeOfGap hq.1 (show 19 < q by omega) (by decide : PrimeGap 19 23)
    obtain ⟨hr29, hs31⟩ := tailMin hq23
    have h := exceeds 19 23 29 31 ⟨hp19, hq23, hr29, hs31⟩ (by decide)
    norm_num [ceiling] at h
  have hqe : q = 19 := by
    have hq19 := oddGap hp.2.2 hq.2.2 hpq
    by_contra hne
    have hq23 := primeGeOfGap hq.1 (show 19 < q by omega) (by decide : PrimeGap 19 23)
    obtain ⟨hr29, hs31⟩ := tailMin hq23
    have h := exceeds 17 23 29 31 ⟨hp17, hq23, hr29, hs31⟩ (by decide)
    norm_num [ceiling] at h
  have hr23 := primeGeOfGap hr.1 (show 19 < r by omega) (by decide : PrimeGap 19 23)
  have hs29 := primeGeOfGap hsv.1 (show 23 < s by omega) (by decide : PrimeGap 23 29)
  constructor
  · have h5pos := (by decide : Nat.Prime 5).factorization_pos_of_dvd ha.pos.ne' h5
    by_contra! h5lt
    have h5e : n.factorization 5 = 1 := by omega
    have h5index : powerIndex 5 (n.factorization 5) ≤ 6 / 5 := by
      norm_num [h5e, powerIndex, Finset.sum_range_succ]
    have h := exceedsBound ha h3 hs h5index
      (a := 17) (b := 19) (c := 23) (d := 29) ⟨hp17, by omega, hr23, hs29⟩ (by decide)
    norm_num [ceiling] at h
  · by_cases hre : r = 23
    · right
      have hs47 : s < 47 := by
        by_contra! hlarge
        have h := exceeds 17 19 23 47 ⟨hp17, by omega, hr23, hlarge⟩ (by decide)
        norm_num [ceiling] at h
      have hallowed : ∀ k : Fin 47, 29 ≤ k.val → k.val.Prime →
          k.val ∈ ({29, 31, 37, 41, 43} : Finset ℕ) := by decide +kernel
      have hsMem := hallowed ⟨s, hs47⟩ hs29 hsv.1
      exact ⟨s, hsMem, by simpa only [hpe, hqe, hre] using hs⟩
    · left
      have hr29 := primeGeOfGap hr.1 (show 23 < r by omega) (by decide : PrimeGap 23 29)
      have hs31 := oddGap hr.2.2 hsv.2.2 hrs
      have hse : s = 31 := by
        by_contra hne
        have hs37 := primeGeOfGap hsv.1 (show 31 < s by omega) (by decide : PrimeGap 31 37)
        have h := exceeds 17 19 29 37 ⟨hp17, by omega, hr29, hs37⟩ (by decide)
        norm_num [ceiling] at h
      have hre : r = 29 := by omega
      simpa only [hpe, hqe, hre, hse] using hs

private theorem pseudoperfectOfExcess {n : ℕ} (ha : n.Abundant) {t : Finset ℕ}
    (ht : t ⊆ n.properDivisors)
    (h : (∑ d ∈ n.divisors, d) - 2 * n = ∑ d ∈ t, d) : n.Pseudoperfect := by
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have hall := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have hlarge := Nat.abundant_iff_sum_divisors.mp ha
  omega

private theorem smallExcess {n : ℕ} (ha : n.Abundant) (h3 : n.factorization 3 = 1)
    (h5 : 5 ∣ n) (h : (∑ d ∈ n.divisors, d) - 2 * n ∈ ({6, 18} : Finset ℕ)) :
    n.Pseudoperfect := by
  have h3d := threeDvd ha h3
  have h15 : 15 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 5) h3d h5
  have hn15 : 15 < n := by
    have hle := Nat.le_of_dvd ha.pos h15
    by_contra! hge
    have he : n = 15 := by omega
    exact (by decide +kernel : ¬ (15 : ℕ).Abundant) (he ▸ ha)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · apply pseudoperfectOfExcess ha (t := {1, 5}) ?_ (by simpa using h)
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨h5, by omega⟩
  · apply pseudoperfectOfExcess ha (t := {3, 15}) ?_ (by simpa using h)
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨h3d, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨h15, hn15⟩

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → n.factorization 3 = 1 → 5 ∣ n → 7 ∣ n →
    (∑ d ∈ n.divisors, d) - 2 * n ∉ ({6, 18} : Finset ℕ) → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → n.factorization 3 = 1 → 5 ∣ n → ¬ 7 ∣ n → 11 ∣ n →
    (∑ d ∈ n.divisors, d) - 2 * n ∉ ({6, 18} : Finset ℕ) → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → n.factorization 3 = 1 → 5 ∣ n → ¬ 7 ∣ n → ¬ 11 ∣ n → 13 ∣ n →
    (∑ d ∈ n.divisors, d) - 2 * n ∉ ({6, 18} : Finset ℕ) → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → n.factorization 3 = 1 → 2 ≤ n.factorization 5 →
    (n.primeFactors.sort = [3, 5, 17, 19, 29, 31] ∨
      ∃ t ∈ ({29, 31, 37, 41, 43} : Finset ℕ), n.primeFactors.sort = [3, 5, 17, 19, 23, t]) →
    (∑ d ∈ n.divisors, d) - 2 * n ∉ ({6, 18} : Finset ℕ) → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H1 := by
  intro case7 case11 case13 case17 n hsize ho ha hprim hc h3 h5 _
  by_cases hex : (∑ d ∈ n.divisors, d) - 2 * n ∈ ({6, 18} : Finset ℕ)
  · exact smallExcess ha h3 h5 hex
  by_cases h7 : 7 ∣ n
  · exact case7 n hsize ho ha hprim hc h3 h5 h7 hex
  by_cases h11 : 11 ∣ n
  · exact case11 n hsize ho ha hprim hc h3 h5 h7 h11 hex
  by_cases h13 : 13 ∣ n
  · exact case13 n hsize ho ha hprim hc h3 h5 h7 h11 h13 hex
  obtain ⟨h5e, hsupport⟩ := lateSupport ho ha hc h3 h5 h7 h11 h13
  exact case17 n hsize ho ha hprim hc h3 h5e hsupport hex

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1
