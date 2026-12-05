import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H2_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H2.R1.H1.R1 of step OeisA63880.mod_216_of_a.R1.H2.R1.H1
-- Credit: @galkatz373. Uses unitary divisor decomposition from desenyon (reduction 1353) / PanPapag
-- and 2-adic prime-power balance adapted from Jakeybakeypants (PR #48723 / #48724).

/-!
# 2-adic balance, coprime divisibility, and prime lower bounds for the even-k Mersenne step

For odd `m`, even `k ≥ 4`, and `(2^k - 1) * (σ 1 m - usigma m) = 3 * usigma m`:
1. Writing `M = (2^k - 1) / 3`, we have `3 * M = 2^k - 1`, `M % 4 = 1`, `M * σ 1 m = (M + 1) * usigma m`,
   and since `Nat.Coprime M (M + 1)`, both `M ∣ usigma m` and `M + 1 ∣ σ 1 m`.
2. Since `Odd M` and `v_2(M + 1) = 1`, `σ 1 m` has exact 2-adic surplus `+1` over `usigma m`.
   This forces a prime `q ∣ m` with `m.factorization q % 4 = 3`, rules out `v_q % 8 = 7` with all-odd
   exponents, rules out an even exponent without a second `3 mod 4` prime, and rules out two `3 mod 4`
   primes when all exponents are odd.
3. From the exact rational ratio `∏_{p ∈ S} feq p (m.factorization p) = (M + 1) / M` over
   `S = m.primeFactors.filter (2 ≤ m.factorization ·)`:
   - Every `p ∈ S` satisfies `M ≤ p` (from `feq p 2 ≤ (M + 1) / M`).
   - Every prime `q ∣ m` with `3 ≤ m.factorization q` satisfies `M + 2 ≤ q` (from `feq q 3 ≤ (M + 1) / M`
     and parity).
   - No single-powerful-prime solution exists (`2 ≤ S.card`), proved directly modulo `q` from
     `M * σ 1 (q ^ e) = (M + 1) * (q ^ e + 1)`.
-/

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H2_R1_H1_R1

open OeisA63880
open scoped ArithmeticFunction.sigma

private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m * q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d * t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b * t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d * b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m * q) = usigma m * (q + 1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b * q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private theorem sigma_usigma_prod (m : ℕ) (hm : 0 < m) :
    σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) ∧
    usigma m = ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1) := by
  induction m using Nat.recOnPrimePow with
  | zero => omega
  | one => exact ⟨by simp, by simp [usigma, unitaryDivisors]; decide⟩
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha0 : 0 < a := Nat.pos_of_mul_pos_left hm
    have hcop : (p ^ n).Coprime a := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    have hp_not_mem : p ∉ a.primeFactors := fun h => hpa (Nat.dvd_of_mem_primeFactors h)
    have hpf : (p ^ n * a).primeFactors = insert p a.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero n hp.ne_zero) ha0.ne',
        Nat.primeFactors_pow p hn.ne', hp.primeFactors]
      simp
    have hfac_p : (p ^ n * a).factorization p = n := by
      rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) ha0.ne', Finsupp.add_apply,
        Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hpa, add_zero]
    have hfac_ne : ∀ r ∈ a.primeFactors, (p ^ n * a).factorization r = a.factorization r := by
      intro r hr
      have hrp : r ≠ p := fun h => hp_not_mem (h ▸ hr)
      rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) ha0.ne', Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_of_ne hrp, zero_add]
    obtain ⟨ihσ, ihu⟩ := ih ha0
    constructor
    · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ihσ,
        hpf, Finset.prod_insert hp_not_mem, hfac_p]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by rw [hfac_ne r hr]
    · rw [mul_comm (p ^ n) a,
        unitarySum ha0 ((isPrimePow_nat_iff _).2 ⟨p, n, hp, hn, rfl⟩) hcop, ihu,
        mul_comm (p ^ n) a |>.symm, hpf, Finset.prod_insert hp_not_mem, hfac_p, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by rw [hfac_ne r hr]

private theorem usigma_le_sigma (m : ℕ) : usigma m ≤ σ 1 m := by
  rw [usigma, ArithmeticFunction.sigma_apply]
  have hsub : unitaryDivisors m ⊆ m.divisors := Finset.filter_subset _ _
  calc ∑ d ∈ unitaryDivisors m, d
      ≤ ∑ d ∈ m.divisors, d := Finset.sum_le_sum_of_subset hsub
    _ = ∑ d ∈ m.divisors, d ^ 1 := by simp

private theorem usigma_pos {m : ℕ} (hm : 0 < m) : 0 < usigma m := by
  unfold usigma
  have h1 : 1 ∈ unitaryDivisors m := by
    simp [unitaryDivisors, hm.ne']
  exact lt_of_lt_of_le Nat.zero_lt_one (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1)

private theorem peel {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (he : m.factorization p ≠ 0) :
    σ 1 m = σ 1 (p ^ m.factorization p) * σ 1 (m / p ^ m.factorization p) ∧
    usigma m = (p ^ m.factorization p + 1) * usigma (m / p ^ m.factorization p) := by
  have hdvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
  have hcop : (p ^ m.factorization p).Coprime (m / p ^ m.factorization p) :=
    (Nat.coprime_ordCompl hp hm).pow_left _
  have hpos : 0 < m / p ^ m.factorization p := Nat.ordCompl_pos p hm
  have hpp : IsPrimePow (p ^ m.factorization p) :=
    (isPrimePow_nat_iff _).2 ⟨p, m.factorization p, hp, Nat.pos_of_ne_zero he, rfl⟩
  have hmul : p ^ m.factorization p * (m / p ^ m.factorization p) = m := Nat.mul_div_cancel' hdvd
  constructor
  · conv_lhs => rw [← hmul]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  · conv_lhs => rw [← hmul, mul_comm]
    rw [unitarySum hpos hpp hcop, mul_comm]

-- 2-adic prime-power divisibility lemmas.

private theorem geom_split (p a b : ℕ) :
    ∑ j ∈ Finset.range (a * b), p ^ j =
      (∑ i ∈ Finset.range a, p ^ i) * ∑ l ∈ Finset.range b, (p ^ a) ^ l := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    simp_rw [pow_add]
    rw [← Finset.mul_sum, pow_mul, mul_comm]

private theorem geom4 (p : ℕ) : ∑ i ∈ Finset.range 4, p ^ i = (p + 1) * (p ^ 2 + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

private theorem geom8 (p : ℕ) :
    ∑ i ∈ Finset.range 8, p ^ i = (p + 1) * (p ^ 2 + 1) * (p ^ 4 + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

private theorem odd_geom {x : ℕ} (hx : Odd x) (k : ℕ) :
    Odd (∑ j ∈ Finset.range (2 * k + 1), x ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ]
    exact (ih.add_odd hx.pow).add_odd hx.pow

private theorem odd_cofactor (a k : ℕ) :
    ∃ w : ℕ, Odd w ∧ (2 * a + 1) ^ (2 * k + 1) + 1 = (2 * a + 1 + 1) * w := by
  induction k with
  | zero => exact ⟨1, odd_one, by ring⟩
  | succ k ih =>
    obtain ⟨w, hw, eqn⟩ := ih
    have hle : 2 * a ≤ (2 * a + 1) ^ 2 * w :=
      le_trans (by nlinarith) (Nat.le_mul_of_pos_right _ hw.pos)
    have hW : (2 * a + 1) ^ 2 * w - 2 * a + 2 * a = (2 * a + 1) ^ 2 * w := Nat.sub_add_cancel hle
    refine ⟨(2 * a + 1) ^ 2 * w - 2 * a,
      Nat.Odd.sub_even hle ((Odd.pow ⟨a, rfl⟩).mul hw) ⟨a, by ring⟩, ?_⟩
    apply Nat.add_right_cancel (m := (2 * a + 1 + 1) * (2 * a))
    rw [← mul_add, hW]
    have h2 : (2 * a + 1 + 1) * ((2 * a + 1) ^ 2 * w) =
        (2 * a + 1) ^ 2 * ((2 * a + 1) ^ (2 * k + 1) + 1) := by
      rw [eqn]; ring
    rw [h2]; ring

private theorem pp_not_three {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : e % 4 ≠ 3) :
    ∃ t : ℕ, Odd t ∧ σ 1 (p ^ e) ∣ t * (p ^ e + 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  by_cases h2 : e % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
    exact ⟨_, odd_geom ho k, dvd_mul_right ..⟩
  · obtain ⟨k, rfl⟩ : ∃ k, e = 4 * k + 1 := ⟨e / 4, by omega⟩
    have heo : Odd (4 * k + 1) := ⟨2 * k, by omega⟩
    have hd : p + 1 ∣ p ^ (4 * k + 1) + 1 := by simpa using heo.nat_add_dvd_pow_add_pow p 1
    rw [show 4 * k + 1 + 1 = 2 * (2 * k + 1) by omega, geom_split]
    have hg2 : ∑ i ∈ Finset.range 2, p ^ i = p + 1 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
    rw [hg2]
    exact ⟨∑ l ∈ Finset.range (2 * k + 1), (p ^ 2) ^ l, odd_geom ho.pow k,
      by rw [mul_comm (p + 1)]; exact Nat.mul_dvd_mul_left _ hd⟩

private theorem pp_even {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : Even e) :
    ∃ t : ℕ, Odd t ∧ 2 * σ 1 (p ^ e) ∣ t * (p ^ e + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by obtain ⟨c, rfl⟩ := he; omega⟩
  refine ⟨σ 1 (p ^ (2 * k)), ?_, ?_⟩
  · rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]; exact odd_geom ho k
  · rw [mul_comm 2]; exact Nat.mul_dvd_mul_left _ (even_iff_two_dvd.mp (ho.pow.add_odd odd_one))

private theorem pp_three_mod8 {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : e % 8 = 3) :
    ∃ t : ℕ, Odd t ∧ σ 1 (p ^ e) ∣ 2 * t * (p ^ e + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 8 * k + 3 := ⟨e / 8, by omega⟩
  obtain ⟨a, rfl⟩ := ho
  have hd : 2 * a + 1 + 1 ∣ (2 * a + 1) ^ (8 * k + 3) + 1 := by
    simpa using (show Odd (8 * k + 3) from ⟨4 * k + 1, by omega⟩).nat_add_dvd_pow_add_pow (2 * a + 1) 1
  obtain ⟨w, hw⟩ := hd
  refine ⟨(2 * a ^ 2 + 2 * a + 1) * ∑ l ∈ Finset.range (2 * k + 1), ((2 * a + 1) ^ 4) ^ l, ?_, ?_⟩
  · exact Odd.mul ⟨a ^ 2 + a, by ring⟩ (odd_geom (Odd.pow ⟨a, rfl⟩) k)
  · rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, show 8 * k + 3 + 1 = 4 * (2 * k + 1) by ring,
      geom_split, geom4, hw]
    exact ⟨w, by ring⟩

private theorem pp_odd {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : Odd e) :
    ∃ t : ℕ, Odd t ∧ (p ^ e + 1 ∣ t * σ 1 (p ^ e)) ∧
      (e % 4 = 3 → 2 * (p ^ e + 1) ∣ t * σ 1 (p ^ e)) ∧
      (e % 8 = 7 → 4 * (p ^ e + 1) ∣ t * σ 1 (p ^ e)) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨a, rfl⟩ := ho
  obtain ⟨w, hw, eqn⟩ := odd_cofactor a k
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · rw [eqn, ArithmeticFunction.sigma_one_apply_prime_pow hp,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring, geom_split]
    have hg2 : ∑ i ∈ Finset.range 2, (2 * a + 1) ^ i = 2 * a + 1 + 1 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
    rw [hg2]
    exact ⟨∑ l ∈ Finset.range (k + 1), ((2 * a + 1) ^ 2) ^ l, by ring⟩
  · intro h3
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    subst hj
    rw [eqn, ArithmeticFunction.sigma_one_apply_prime_pow hp,
      show 2 * (2 * j + 1) + 1 + 1 = 4 * (j + 1) by ring, geom_split, geom4]
    refine ⟨(2 * a ^ 2 + 2 * a + 1) * ∑ l ∈ Finset.range (j + 1), ((2 * a + 1) ^ 4) ^ l, ?_⟩
    ring
  · intro h7
    obtain ⟨j, hj⟩ : ∃ j, k = 4 * j + 3 := ⟨k / 4, by omega⟩
    subst hj
    rw [eqn, ArithmeticFunction.sigma_one_apply_prime_pow hp,
      show 2 * (4 * j + 3) + 1 + 1 = 8 * (j + 1) by ring, geom_split, geom8]
    have h4 : 2 ∣ (2 * a + 1) ^ 4 + 1 := even_iff_two_dvd.mp ((Odd.pow ⟨a, rfl⟩).add_odd odd_one)
    obtain ⟨u, hu⟩ := h4
    rw [hu]
    refine ⟨(2 * a ^ 2 + 2 * a + 1) * u * ∑ l ∈ Finset.range (j + 1), ((2 * a + 1) ^ 8) ^ l, ?_⟩
    ring

private theorem product_bound_no_three (m : ℕ) (ho : Odd m)
    (h : ∀ q : ℕ, m.factorization q % 4 ≠ 3) :
    ∃ t : ℕ, Odd t ∧ σ 1 m ∣ t * usigma m := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at ho
  | one => exact ⟨1, odd_one, by simp [usigma, unitaryDivisors]⟩
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at ho
    have hd := Nat.factorization_eq_zero_of_not_dvd hpa
    have ep := h p
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, Finsupp.add_apply,
      Nat.factorization_pow_self hp, hd, add_zero] at ep
    have hodd := Nat.odd_mul.mp ho
    have op : Odd p := by
      by_contra hnodd
      exact (Nat.not_even_iff_odd.mpr hodd.1) ((Nat.not_odd_iff_even.mp hnodd).pow_of_ne_zero hn.ne')
    obtain ⟨u, hu, du⟩ := pp_not_three hp op ep
    obtain ⟨v, hv, dv⟩ := ih hodd.2 (by
      intro q
      by_cases eq : p = q
      · subst q; simp [hd]
      · have eqn := h q
        simpa [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha,
          hp.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm eq)] using eqn)
    have co := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    refine ⟨u * v, hu.mul hv, ?_⟩
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co, mul_comm (p ^ n) a,
      unitarySum (Nat.pos_of_ne_zero ha) ((isPrimePow_nat_iff _).2 ⟨p, n, hp, hn, rfl⟩) co]
    convert Nat.mul_dvd_mul du dv using 1; ring

private theorem reverse_bound_odd (m : ℕ) (ho : Odd m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → Odd (m.factorization p)) :
    ∃ t : ℕ, Odd t ∧ usigma m ∣ t * σ 1 m := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at ho
  | one => exact ⟨1, odd_one, by simp [usigma, unitaryDivisors]; decide⟩
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at ho
    have hd := Nat.factorization_eq_zero_of_not_dvd hpa
    have hodd := Nat.odd_mul.mp ho
    have op : Odd p := by
      by_contra hnodd
      exact (Nat.not_even_iff_odd.mpr hodd.1) ((Nat.not_odd_iff_even.mp hnodd).pow_of_ne_zero hn.ne')
    have hn_odd : Odd n := by
      have hp_dvd : p ∣ p ^ n * a := dvd_mul_of_dvd_left (dvd_pow_self p hn.ne') a
      have h1 := h p hp hp_dvd
      simpa [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, Finsupp.add_apply,
        Nat.factorization_pow_self hp, hp.factorization_self, hd] using h1
    obtain ⟨u, hu, du, _, _⟩ := pp_odd hp op hn_odd
    obtain ⟨v, hv, dv⟩ := ih hodd.2 (by
      intro q hq hqa
      have hqp : q ≠ p := fun heq => hpa (heq ▸ hqa)
      have h1 := h q hq (dvd_mul_of_dvd_right hqa _)
      simpa [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_of_ne hqp] using h1)
    have co := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    refine ⟨u * v, hu.mul hv, ?_⟩
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co, mul_comm (p ^ n) a,
      unitarySum (Nat.pos_of_ne_zero ha) ((isPrimePow_nat_iff _).2 ⟨p, n, hp, hn, rfl⟩) co]
    convert Nat.mul_dvd_mul du dv using 1 <;> ring

-- Modular arithmetic for 2^k - 1 when k ≥ 4 is even.

private theorem three_dvd_two_pow_sub_one {k : ℕ} (hk : Even k) : 3 ∣ 2 ^ k - 1 := by
  obtain ⟨j, rfl⟩ := hk
  induction j with
  | zero => simp
  | succ j ih =>
    have hle : 1 ≤ 2 ^ (j + j) := Nat.one_le_pow _ _ (by omega)
    have heq : 2 ^ (j + 1 + (j + 1)) - 1 = 4 * (2 ^ (j + j) - 1) + 3 := by
      have hpow : 2 ^ (j + 1 + (j + 1)) = 4 * 2 ^ (j + j) := by
        rw [show j + 1 + (j + 1) = j + j + 2 by omega, pow_add]; ring
      omega
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) dvd_rfl

private theorem mersenne_even_facts {m k : ℕ} (ho : Odd m) (hk4 : 4 ≤ k) (hke : Even k)
    (heq : (2 ^ k - 1) * (σ 1 m - usigma m) = 3 * usigma m) :
    let M := (2 ^ k - 1) / 3
    5 ≤ M ∧ M % 4 = 1 ∧ 3 * M = 2 ^ k - 1 ∧
    M * σ 1 m = (M + 1) * usigma m ∧
    M ∣ usigma m ∧ M + 1 ∣ σ 1 m := by
  have hm0 : 0 < m := ho.pos
  have hdvd3 : 3 ∣ 2 ^ k - 1 := three_dvd_two_pow_sub_one hke
  have hM3 : 3 * ((2 ^ k - 1) / 3) = 2 ^ k - 1 := Nat.mul_div_cancel' hdvd3
  have hpow16 : 16 ≤ 2 ^ k := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hk4)
  have h4dvd : 4 ∣ 2 ^ k := by
    have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  have hM5 : 5 ≤ (2 ^ k - 1) / 3 := by omega
  have hMmod4 : ((2 ^ k - 1) / 3) % 4 = 1 := by
    obtain ⟨c, hc⟩ := h4dvd
    omega
  have hle : usigma m ≤ σ 1 m := usigma_le_sigma m
  have hmul : (2 ^ k - 1) * σ 1 m = (2 ^ k + 2) * usigma m := by
    have h1 : (2 ^ k - 1) * (σ 1 m - usigma m) + (2 ^ k - 1) * usigma m =
        (2 ^ k - 1) * σ 1 m := by
      rw [← mul_add, Nat.sub_add_cancel hle]
    have h2 : 3 * usigma m + (2 ^ k - 1) * usigma m = (2 ^ k + 2) * usigma m := by
      rw [← add_mul]; congr 1; omega
    omega
  have hMeq : (2 ^ k - 1) / 3 * σ 1 m = ((2 ^ k - 1) / 3 + 1) * usigma m := by
    have h3 : 3 * ((2 ^ k - 1) / 3 * σ 1 m) = 3 * (((2 ^ k - 1) / 3 + 1) * usigma m) := by
      calc 3 * ((2 ^ k - 1) / 3 * σ 1 m)
          = (3 * ((2 ^ k - 1) / 3)) * σ 1 m := by ring
        _ = (2 ^ k - 1) * σ 1 m := by rw [hM3]
        _ = (2 ^ k + 2) * usigma m := hmul
        _ = (3 * ((2 ^ k - 1) / 3 + 1)) * usigma m := by congr 1; omega
        _ = 3 * (((2 ^ k - 1) / 3 + 1) * usigma m) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) h3
  have hcop : Nat.Coprime ((2 ^ k - 1) / 3) ((2 ^ k - 1) / 3 + 1) := by
    simp [Nat.coprime_self_add_right]
  refine ⟨hM5, hMmod4, hM3, hMeq, ?_, ?_⟩
  · exact hcop.dvd_of_dvd_mul_left ⟨σ 1 m, hMeq.symm⟩
  · exact hcop.symm.dvd_of_dvd_mul_left ⟨usigma m, hMeq⟩

-- Exact rational ratio lower bounds and single-powerful-prime elimination.

private def feq (p e : ℕ) : ℚ := ((σ 1 (p ^ e) : ℕ) : ℚ) / ((p ^ e + 1 : ℕ) : ℚ)

private theorem sigma_prime_pow_formula {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p - 1 : ℕ) : ℚ) * (σ 1 (p ^ e) : ℚ) = (p : ℚ) ^ (e + 1) - 1 := by
  have hp1 : 1 ≤ p := hp.one_le
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast [Nat.cast_sub hp1]
  have h := geom_sum_mul (p : ℚ) (e + 1)
  linarith

private theorem feq_eq_formula {p : ℕ} (hp : p.Prime) (e : ℕ) :
    feq p e = ((p : ℚ) ^ (e + 1) - 1) / (((p - 1 : ℕ) : ℚ) * ((p ^ e + 1 : ℕ) : ℚ)) := by
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
    have := hp.two_le; exact_mod_cast (by omega : 0 < p - 1)
  have hden : (0 : ℚ) < ((p ^ e + 1 : ℕ) : ℚ) := by positivity
  rw [feq, div_eq_div_iff hden.ne' (mul_pos hp1 hden).ne']
  have hf := sigma_prime_pow_formula hp e
  linear_combination ((p ^ e + 1 : ℕ) : ℚ) * hf

private theorem feq_ge_one {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) : 1 ≤ feq p e := by
  rw [feq_eq_formula hp e]
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hden : (0 : ℚ) < ((p ^ e + 1 : ℕ) : ℚ) := by positivity
  rw [le_div_iff₀ (mul_pos hp1 hden)]
  have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : ((p ^ e + 1 : ℕ) : ℚ) = (p : ℚ) ^ e + 1 := by push_cast; rfl
  rw [hcast, hcast2, pow_succ]
  have hpe : (p : ℚ) ≤ (p : ℚ) ^ e := by
    exact_mod_cast Nat.le_self_pow (by omega : e ≠ 0) p
  nlinarith

private theorem feq_mono {p : ℕ} (hp : p.Prime) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    feq p e₁ ≤ feq p e₂ := by
  rw [feq_eq_formula hp e₁, feq_eq_formula hp e₂]
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hd1 : (0 : ℚ) < ((p ^ e₁ + 1 : ℕ) : ℚ) := by positivity
  have hd2 : (0 : ℚ) < ((p ^ e₂ + 1 : ℕ) : ℚ) := by positivity
  rw [div_le_div_iff₀ (mul_pos hp1 hd1) (mul_pos hp1 hd2)]
  have hpow : (p : ℚ) ^ e₁ ≤ (p : ℚ) ^ e₂ := by
    exact_mod_cast Nat.pow_le_pow_right hp.pos h
  have hc1 : ((p ^ e₁ + 1 : ℕ) : ℚ) = (p : ℚ) ^ e₁ + 1 := by push_cast; rfl
  have hc2 : ((p ^ e₂ + 1 : ℕ) : ℚ) = (p : ℚ) ^ e₂ + 1 := by push_cast; rfl
  rw [hc1, hc2]
  have hdiff : ((p : ℚ) ^ (e₂ + 1) - 1) * ((p : ℚ) ^ e₁ + 1) -
      ((p : ℚ) ^ (e₁ + 1) - 1) * ((p : ℚ) ^ e₂ + 1) =
      ((p : ℚ) + 1) * ((p : ℚ) ^ e₂ - (p : ℚ) ^ e₁) := by
    rw [pow_succ, pow_succ]; ring
  have hnn : 0 ≤ ((p : ℚ) ^ (e₂ + 1) - 1) * ((p : ℚ) ^ e₁ + 1) -
      ((p : ℚ) ^ (e₁ + 1) - 1) * ((p : ℚ) ^ e₂ + 1) := by
    rw [hdiff]; positivity
  nlinarith

private theorem ratio_M_eq {m M : ℕ} (hm0 : 0 < m) (hM0 : 0 < M)
    (hMeq : M * σ 1 m = (M + 1) * usigma m) :
    ∏ p ∈ m.primeFactors.filter (fun p => 2 ≤ m.factorization p),
      feq p (m.factorization p) = ((M + 1 : ℕ) : ℚ) / (M : ℚ) := by
  obtain ⟨hσ, hu⟩ := sigma_usigma_prod m hm0
  have hprod_eq : (∏ p ∈ m.primeFactors, feq p (m.factorization p)) = ((M + 1 : ℕ) : ℚ) / (M : ℚ) := by
    simp only [feq, Finset.prod_div_distrib]
    have hden_pos : (0 : ℚ) < ∏ p ∈ m.primeFactors, ((p ^ m.factorization p + 1 : ℕ) : ℚ) :=
      Finset.prod_pos fun p _ => by positivity
    have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0
    rw [div_eq_div_iff hden_pos.ne' hMpos.ne']
    have hσq : (∏ p ∈ m.primeFactors, ((σ 1 (p ^ m.factorization p) : ℕ) : ℚ)) = (σ 1 m : ℚ) := by
      exact_mod_cast hσ.symm
    have huq : (∏ p ∈ m.primeFactors, ((p ^ m.factorization p + 1 : ℕ) : ℚ)) = (usigma m : ℚ) := by
      exact_mod_cast hu.symm
    rw [hσq, huq, mul_comm (σ 1 m : ℚ)]
    exact_mod_cast hMeq
  have hsplit := Finset.prod_filter_mul_prod_filter_not m.primeFactors
    (fun p => 2 ≤ m.factorization p) (fun p => feq p (m.factorization p))
  have hone : ∏ p ∈ m.primeFactors.filter (fun p => ¬ 2 ≤ m.factorization p),
      feq p (m.factorization p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp.1
    have hpd := Nat.dvd_of_mem_primeFactors hp.1
    have hpos := hpp.factorization_pos_of_dvd hm0.ne' hpd
    have he1 : m.factorization p = 1 := by omega
    rw [he1, feq, ArithmeticFunction.sigma_one_apply_prime_pow hpp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add, add_comm 1 p]
    exact div_self (by positivity : ((p + 1 : ℕ) : ℚ) ≠ 0)
  rw [hone, mul_one] at hsplit
  rw [← hsplit] at hprod_eq
  exact hprod_eq

private theorem one_le_prod_rat {s : Finset ℕ} {f : ℕ → ℚ} (h : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := h a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ x ∈ s, f x := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith

private theorem prime_ge_M {m M p : ℕ} (ho : Odd m) (hM0 : 0 < M)
    (hMeq : M * σ 1 m = (M + 1) * usigma m)
    (hp : p.Prime) (hpd : p ∣ m) (he2 : 2 ≤ m.factorization p) : M ≤ p := by
  have hm0 : 0 < m := ho.pos
  have hrid := ratio_M_eq hm0 hM0 hMeq
  let S := m.primeFactors.filter (fun r => 2 ≤ m.factorization r)
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hm0.ne'⟩, he2⟩
  have h1le : 1 ≤ ∏ r ∈ S.erase p, feq r (m.factorization r) :=
    one_le_prod_rat fun r hr => by
      have hrS := Finset.mem_of_mem_erase hr
      have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrS).1
      exact feq_ge_one hrp (by have := (Finset.mem_filter.mp hrS).2; omega)
  have hle_M : feq p 2 ≤ ((M + 1 : ℕ) : ℚ) / (M : ℚ) := by
    have hfe2 := feq_mono hp he2
    have hfep : 0 ≤ feq p (m.factorization p) := by linarith [feq_ge_one hp (by omega : 1 ≤ m.factorization p)]
    have hsplit : feq p (m.factorization p) * ∏ r ∈ S.erase p, feq r (m.factorization r) =
        ((M + 1 : ℕ) : ℚ) / (M : ℚ) := by
      rw [Finset.mul_prod_erase S (fun r => feq r (m.factorization r)) hpS]; exact hrid
    nlinarith
  have hfe2_eq : feq p 2 = ((p ^ 2 + p + 1 : ℕ) : ℚ) / ((p ^ 2 + 1 : ℕ) : ℚ) := by
    rw [feq, ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
    congr 1; push_cast; ring
  rw [hfe2_eq] at hle_M
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0
  have hdpos : (0 : ℚ) < ((p ^ 2 + 1 : ℕ) : ℚ) := by positivity
  rw [div_le_div_iff₀ hdpos hMpos] at hle_M
  have hnat : (p ^ 2 + p + 1) * M ≤ (M + 1) * (p ^ 2 + 1) := by exact_mod_cast hle_M
  have hop : Odd p := ho.of_dvd_nat hpd
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hop; omega
  by_contra hlt
  have hMge : p + 1 ≤ M := by omega
  nlinarith

private theorem q_ge_M_add_two {m M q : ℕ} (ho : Odd m) (hM0 : 0 < M) (hMmod : M % 4 = 1)
    (hMeq : M * σ 1 m = (M + 1) * usigma m)
    (hq : q.Prime) (hqd : q ∣ m) (he3 : 3 ≤ m.factorization q) : M + 2 ≤ q := by
  have hm0 : 0 < m := ho.pos
  have hrid := ratio_M_eq hm0 hM0 hMeq
  let S := m.primeFactors.filter (fun r => 2 ≤ m.factorization r)
  have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqd, hm0.ne'⟩, by omega⟩
  have h1le : 1 ≤ ∏ r ∈ S.erase q, feq r (m.factorization r) :=
    one_le_prod_rat fun r hr => by
      have hrS := Finset.mem_of_mem_erase hr
      have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrS).1
      exact feq_ge_one hrp (by have := (Finset.mem_filter.mp hrS).2; omega)
  have hle_M : feq q 3 ≤ ((M + 1 : ℕ) : ℚ) / (M : ℚ) := by
    have hfe3 := feq_mono hq he3
    have hfeq : 0 ≤ feq q (m.factorization q) := by linarith [feq_ge_one hq (by omega : 1 ≤ m.factorization q)]
    have hsplit : feq q (m.factorization q) * ∏ r ∈ S.erase q, feq r (m.factorization r) =
        ((M + 1 : ℕ) : ℚ) / (M : ℚ) := by
      rw [Finset.mul_prod_erase S (fun r => feq r (m.factorization r)) hqS]; exact hrid
    nlinarith
  have hfe3_eq : feq q 3 = ((q ^ 2 + 1 : ℕ) : ℚ) / ((q ^ 2 - q + 1 : ℕ) : ℚ) := by
    rw [feq_eq_formula hq 3]
    have hq2 : 2 ≤ q := hq.two_le
    have hq1 : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < q - 1)
    have hd1 : (0 : ℚ) < ((q ^ 3 + 1 : ℕ) : ℚ) := by positivity
    have hd2 : (0 : ℚ) < ((q ^ 2 - q + 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < q ^ 2 - q + 1 by nlinarith)
    rw [div_eq_div_iff (mul_pos hq1 hd1).ne' hd2.ne']
    have hsub : q ≤ q ^ 2 := by nlinarith
    have hc1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hc2 : ((q ^ 3 + 1 : ℕ) : ℚ) = (q : ℚ) ^ 3 + 1 := by push_cast; rfl
    have hc3 : ((q ^ 2 - q + 1 : ℕ) : ℚ) = (q : ℚ) ^ 2 - q + 1 := by
      push_cast [Nat.cast_sub hsub]; ring
    rw [hc1, hc2, hc3]; push_cast; ring
  rw [hfe3_eq] at hle_M
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0
  have hdpos : (0 : ℚ) < ((q ^ 2 - q + 1 : ℕ) : ℚ) := by
    have := hq.two_le; exact_mod_cast (show 0 < q ^ 2 - q + 1 by nlinarith)
  rw [div_le_div_iff₀ hdpos hMpos] at hle_M
  have hnat : (q ^ 2 + 1) * M ≤ (M + 1) * (q ^ 2 - q + 1) := by exact_mod_cast hle_M
  have hoq : Odd q := ho.of_dvd_nat hqd
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hoq; omega
  have hqge1 : M + 1 ≤ q := by
    by_contra hlt
    have hqle : q ≤ M := by omega
    have hsub : q ≤ q ^ 2 := by nlinarith
    zify [hsub] at hnat
    nlinarith
  have hqodd := Nat.odd_iff.mp hoq
  omega

private theorem two_le_powerful_card {m M q : ℕ} (ho : Odd m) (hM0 : 0 < M)
    (hMeq : M * σ 1 m = (M + 1) * usigma m)
    (hq : q.Prime) (hqd : q ∣ m) (he3 : 3 ≤ m.factorization q) :
    2 ≤ (m.primeFactors.filter (fun p => 2 ≤ m.factorization p)).card := by
  have hm0 : 0 < m := ho.pos
  let S := m.primeFactors.filter (fun p => 2 ≤ m.factorization p)
  have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqd, hm0.ne'⟩, by omega⟩
  by_contra hlt
  have hcard1 : S.card = 1 := by
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨q, hqS⟩
    dsimp [S] at hpos ⊢
    omega
  have hSeq : S = {q} := by
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard1
    have hqr : q = r := Finset.mem_singleton.mp (hr ▸ hqS)
    rw [hr, hqr]
  have hrid := ratio_M_eq hm0 hM0 hMeq
  change ∏ p ∈ S, feq p (m.factorization p) = ((M + 1 : ℕ) : ℚ) / (M : ℚ) at hrid
  rw [hSeq, Finset.prod_singleton, feq] at hrid
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM0
  have hdpos : (0 : ℚ) < ((q ^ m.factorization q + 1 : ℕ) : ℚ) := by positivity
  rw [div_eq_div_iff hdpos.ne' hMpos.ne'] at hrid
  have hnat : M * σ 1 (q ^ m.factorization q) = (M + 1) * (q ^ m.factorization q + 1) := by
    have : ((σ 1 (q ^ m.factorization q) : ℕ) : ℚ) * (M : ℚ) =
        ((M + 1 : ℕ) : ℚ) * ((q ^ m.factorization q + 1 : ℕ) : ℚ) := hrid
    have hq_nat : σ 1 (q ^ m.factorization q) * M = (M + 1) * (q ^ m.factorization q + 1) := by
      exact_mod_cast this
    linarith
  have hσ_split : σ 1 (q ^ m.factorization q) = 1 + q * ∑ j ∈ Finset.range (m.factorization q), q ^ j := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq, Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
  rw [hσ_split] at hnat
  have hcancel : M * (q * ∑ j ∈ Finset.range (m.factorization q), q ^ j) =
      (M + 1) * q ^ m.factorization q + 1 := by linarith
  have hq_lhs : q ∣ M * (q * ∑ j ∈ Finset.range (m.factorization q), q ^ j) :=
    dvd_mul_of_dvd_right (dvd_mul_right q _) M
  have hq_pow : q ∣ (M + 1) * q ^ m.factorization q :=
    dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) (M + 1)
  have hq_one : q ∣ 1 := (Nat.dvd_add_right hq_pow).mp (hcancel ▸ hq_lhs)
  exact hq.not_dvd_one hq_one

-- 2-adic elimination lemmas specialized to `M * σ 1 m = (M + 1) * usigma m` with `M % 4 = 1`.

private theorem exists_mod4_three {m M : ℕ} (ho : Odd m) (hMmod : M % 4 = 1)
    (hMeq : M * σ 1 m = (M + 1) * usigma m) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ m.factorization q % 4 = 3 := by
  by_contra! hno
  have hall : ∀ q : ℕ, m.factorization q % 4 ≠ 3 := by
    intro q
    by_cases hqz : m.factorization q = 0
    · omega
    · have hqm : q ∈ m.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hqz
      exact hno q (Nat.prime_of_mem_primeFactors hqm) (Nat.dvd_of_mem_primeFactors hqm)
  obtain ⟨t, ht, dt⟩ := product_bound_no_three m ho hall
  have hdiv : M * σ 1 m ∣ M * t * usigma m := by
    have := Nat.mul_dvd_mul_left M dt
    simpa [mul_assoc] using this
  rw [hMeq] at hdiv
  have hL : M + 1 = 2 * (2 * (M / 4) + 1) := by omega
  have h2dvd : 2 ∣ M * t := by
    have hpos : 0 < usigma m := usigma_pos ho.pos
    have h2 : 2 * usigma m ∣ M * t * usigma m := dvd_trans ⟨2 * (M / 4) + 1, by rw [hL]; ring⟩ hdiv
    exact Nat.dvd_of_mul_dvd_mul_right hpos h2
  have hMt : Odd (M * t) := Odd.mul ⟨2 * (M / 4), by omega⟩ ht
  exact (Nat.not_even_iff_odd.mpr hMt) (even_iff_two_dvd.mpr h2dvd)

private theorem no_seven_all_odd {m M q : ℕ} (ho : Odd m) (hMmod : M % 4 = 1)
    (hMeq : M * σ 1 m = (M + 1) * usigma m)
    (hodd : ∀ p : ℕ, p.Prime → p ∣ m → Odd (m.factorization p))
    (hq7 : m.factorization q % 8 = 7) : False := by
  have hm : m ≠ 0 := ho.pos.ne'
  have hqz : m.factorization q ≠ 0 := by omega
  have hqm : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hqz
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hqd := Nat.dvd_of_mem_primeFactors hqm
  obtain ⟨hσ1, hu1⟩ := peel hm hqp hqz
  have hm1 : m / q ^ m.factorization q ≠ 0 := (Nat.ordCompl_pos q hm).ne'
  have ho1 : Odd (m / q ^ m.factorization q) := ho.of_dvd_nat (Nat.ordCompl_dvd m q)
  have hf1 := Nat.factorization_ordCompl m q
  obtain ⟨t, ht, dt⟩ := reverse_bound_odd _ ho1 (by
    intro p hp hpd
    have hpm : p ∣ m := hpd.trans (Nat.ordCompl_dvd m q)
    have hpos := (hp.factorization_pos_of_dvd hm1 hpd).ne'
    rw [hf1] at hpos ⊢
    by_cases h1 : p = q
    · subst h1; simp at hpos
    · rw [Finsupp.erase_ne h1]; exact hodd p hp hpm)
  obtain ⟨u, hu, -, -, du⟩ := pp_odd hqp (ho.of_dvd_nat hqd) (hodd q hqp hqd)
  have hkey : 4 * usigma m ∣ (u * t) * σ 1 m := by
    rw [hσ1, hu1]
    convert Nat.mul_dvd_mul (du hq7) dt using 1 <;> ring
  have hkeyM : 4 * M * usigma m ∣ (u * t) * (M * σ 1 m) := by
    have := Nat.mul_dvd_mul_left M hkey
    convert this using 1 <;> ring
  rw [hMeq] at hkeyM
  have hL : M + 1 = 2 * (2 * (M / 4) + 1) := by omega
  rw [hL] at hkeyM
  have h2dvd : 2 ∣ u * t * (2 * (M / 4) + 1) := by
    have hpos : 0 < 2 * usigma m := by have := usigma_pos ho.pos; omega
    have h1 : 2 * (2 * usigma m) ∣ (u * t * (2 * (M / 4) + 1)) * (2 * usigma m) := by
      have hMpos : 1 ≤ M := by omega
      have hdiv2 : 2 * (2 * usigma m) ∣ 4 * M * usigma m := ⟨M, by ring⟩
      have hkeyM' : 4 * M * usigma m ∣ (u * t * (2 * (M / 4) + 1)) * (2 * usigma m) := by
        rwa [show u * t * (2 * (2 * (M / 4) + 1) * usigma m) =
          (u * t * (2 * (M / 4) + 1)) * (2 * usigma m) by ring] at hkeyM
      exact dvd_trans hdiv2 hkeyM'
    exact Nat.dvd_of_mul_dvd_mul_right hpos h1
  have hodd_rhs : Odd (u * t * (2 * (M / 4) + 1)) :=
    (hu.mul ht).mul ⟨M / 4, rfl⟩
  exact (Nat.not_even_iff_odd.mpr hodd_rhs) (even_iff_two_dvd.mpr h2dvd)

private theorem no_gain_even {m M q r : ℕ} (ho : Odd m) (hMmod : M % 4 = 1)
    (hMeq : M * σ 1 m = (M + 1) * usigma m)
    (hq3 : m.factorization q % 8 = 3)
    (hr : r.Prime) (hrm : r ∣ m) (her : Even (m.factorization r))
    (hnoS : ∀ s : ℕ, s ≠ q → m.factorization s % 4 ≠ 3) : False := by
  have hm : m ≠ 0 := ho.pos.ne'
  have hqz : m.factorization q ≠ 0 := by omega
  have hqm : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hqz
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hqd := Nat.dvd_of_mem_primeFactors hqm
  have hrq : r ≠ q := by intro h; subst h; obtain ⟨c, hc⟩ := her; omega
  have hrz : m.factorization r ≠ 0 := (hr.factorization_pos_of_dvd hm hrm).ne'
  obtain ⟨hσ1, hu1⟩ := peel hm hqp hqz
  have hm1 : m / q ^ m.factorization q ≠ 0 := (Nat.ordCompl_pos q hm).ne'
  have ho1 : Odd (m / q ^ m.factorization q) := ho.of_dvd_nat (Nat.ordCompl_dvd m q)
  have hf1 := Nat.factorization_ordCompl m q
  have hr1 : (m / q ^ m.factorization q).factorization r = m.factorization r := by
    rw [hf1, Finsupp.erase_ne hrq]
  have hrz1 : (m / q ^ m.factorization q).factorization r ≠ 0 := by rw [hr1]; exact hrz
  obtain ⟨hσ2, hu2⟩ := peel hm1 hr hrz1
  have ho2 : Odd (m / q ^ m.factorization q / r ^ (m / q ^ m.factorization q).factorization r) :=
    ho1.of_dvd_nat (Nat.ordCompl_dvd _ r)
  have hf2 := Nat.factorization_ordCompl (m / q ^ m.factorization q) r
  obtain ⟨t, ht, dt⟩ := product_bound_no_three _ ho2 (by
    intro s
    rw [hf2]
    by_cases h1 : s = r
    · subst h1; simp
    · rw [Finsupp.erase_ne h1, hf1]
      by_cases h2 : s = q
      · subst h2; simp
      · rw [Finsupp.erase_ne h2]; exact hnoS s h2)
  obtain ⟨u, hu, du⟩ := pp_three_mod8 hqp (ho.of_dvd_nat hqd) hq3
  obtain ⟨v, hv, dv⟩ := pp_even hr (ho.of_dvd_nat hrm) (hr1.symm ▸ her)
  have hkey : 2 * σ 1 m ∣ 2 * (u * v * t) * usigma m := by
    rw [hσ1, hσ2, hu1, hu2]
    convert Nat.mul_dvd_mul (Nat.mul_dvd_mul du dv) dt using 1 <;> ring
  have hkey1 : σ 1 m ∣ (u * v * t) * usigma m := by
    have : 2 * σ 1 m ∣ 2 * ((u * v * t) * usigma m) := by convert hkey using 1; ring
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) this
  have hkeyM : M * σ 1 m ∣ (M * u * v * t) * usigma m := by
    have := Nat.mul_dvd_mul_left M hkey1
    convert this using 1; ring
  rw [hMeq] at hkeyM
  have hL : M + 1 = 2 * (2 * (M / 4) + 1) := by omega
  have h2dvd : 2 ∣ M * u * v * t := by
    have hpos : 0 < usigma m := usigma_pos ho.pos
    have h2 : 2 * usigma m ∣ (M * u * v * t) * usigma m :=
      dvd_trans ⟨2 * (M / 4) + 1, by rw [hL]; ring⟩ hkeyM
    exact Nat.dvd_of_mul_dvd_mul_right hpos h2
  have hodd_rhs : Odd (M * u * v * t) :=
    (((Odd.mul ⟨2 * (M / 4), by omega⟩ hu).mul hv).mul ht)
  exact (Nat.not_even_iff_odd.mpr hodd_rhs) (even_iff_two_dvd.mpr h2dvd)

private theorem no_double_all_odd {m M q s : ℕ} (ho : Odd m) (hMmod : M % 4 = 1)
    (hMeq : M * σ 1 m = (M + 1) * usigma m)
    (hodd : ∀ p : ℕ, p.Prime → p ∣ m → Odd (m.factorization p))
    (hq3 : m.factorization q % 4 = 3) (hsq : s ≠ q) (hs3 : m.factorization s % 4 = 3) : False := by
  have hm : m ≠ 0 := ho.pos.ne'
  have hqz : m.factorization q ≠ 0 := by omega
  have hsz : m.factorization s ≠ 0 := by omega
  have hqm : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hqz
  have hsm : s ∈ m.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hsz
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hqd := Nat.dvd_of_mem_primeFactors hqm
  have hsp := Nat.prime_of_mem_primeFactors hsm
  have hsd := Nat.dvd_of_mem_primeFactors hsm
  obtain ⟨hσ1, hu1⟩ := peel hm hqp hqz
  have hm1 : m / q ^ m.factorization q ≠ 0 := (Nat.ordCompl_pos q hm).ne'
  have ho1 : Odd (m / q ^ m.factorization q) := ho.of_dvd_nat (Nat.ordCompl_dvd m q)
  have hf1 := Nat.factorization_ordCompl m q
  have hs1 : (m / q ^ m.factorization q).factorization s = m.factorization s := by
    rw [hf1, Finsupp.erase_ne hsq]
  have hsz1 : (m / q ^ m.factorization q).factorization s ≠ 0 := by rw [hs1]; exact hsz
  obtain ⟨hσ2, hu2⟩ := peel hm1 hsp hsz1
  have hm2 : m / q ^ m.factorization q / s ^ (m / q ^ m.factorization q).factorization s ≠ 0 :=
    (Nat.ordCompl_pos s hm1).ne'
  have ho2 : Odd (m / q ^ m.factorization q / s ^ (m / q ^ m.factorization q).factorization s) :=
    ho1.of_dvd_nat (Nat.ordCompl_dvd _ s)
  have hf2 := Nat.factorization_ordCompl (m / q ^ m.factorization q) s
  obtain ⟨t, ht, dt⟩ := reverse_bound_odd _ ho2 (by
    intro p hp hpd
    have hpm : p ∣ m := (hpd.trans (Nat.ordCompl_dvd _ s)).trans (Nat.ordCompl_dvd m q)
    have hpos := (hp.factorization_pos_of_dvd hm2 hpd).ne'
    rw [hf2] at hpos ⊢
    by_cases h1 : p = s
    · subst h1; simp at hpos
    · rw [Finsupp.erase_ne h1, hf1] at hpos ⊢
      by_cases h2 : p = q
      · subst h2; simp at hpos
      · rw [Finsupp.erase_ne h2]; exact hodd p hp hpm)
  obtain ⟨u, hu, -, du, -⟩ := pp_odd hqp (ho.of_dvd_nat hqd) (hodd q hqp hqd)
  obtain ⟨v, hv, -, dv, -⟩ := pp_odd hsp (ho.of_dvd_nat hsd) (hs1.symm ▸ hodd s hsp hsd)
  have hkey : 4 * usigma m ∣ (u * v * t) * σ 1 m := by
    rw [hσ1, hσ2, hu1, hu2]
    convert Nat.mul_dvd_mul (Nat.mul_dvd_mul (du hq3) (dv (hs1.symm ▸ hs3))) dt using 1 <;> ring
  have hkeyM : 4 * M * usigma m ∣ (u * v * t) * (M * σ 1 m) := by
    have := Nat.mul_dvd_mul_left M hkey
    convert this using 1 <;> ring
  rw [hMeq] at hkeyM
  have hL : M + 1 = 2 * (2 * (M / 4) + 1) := by omega
  rw [hL] at hkeyM
  have h2dvd : 2 ∣ u * v * t * (2 * (M / 4) + 1) := by
    have hpos : 0 < 2 * usigma m := by have := usigma_pos ho.pos; omega
    have h1 : 2 * (2 * usigma m) ∣ (u * v * t * (2 * (M / 4) + 1)) * (2 * usigma m) := by
      have hdiv2 : 2 * (2 * usigma m) ∣ 4 * M * usigma m := ⟨M, by ring⟩
      have hkeyM' : 4 * M * usigma m ∣ (u * v * t * (2 * (M / 4) + 1)) * (2 * usigma m) := by
        rwa [show u * v * t * (2 * (2 * (M / 4) + 1) * usigma m) =
          (u * v * t * (2 * (M / 4) + 1)) * (2 * usigma m) by ring] at hkeyM
      exact dvd_trans hdiv2 hkeyM'
    exact Nat.dvd_of_mul_dvd_mul_right hpos h1
  have hodd_rhs : Odd (u * v * t * (2 * (M / 4) + 1)) :=
    ((hu.mul hv).mul ht).mul ⟨M / 4, rfl⟩
  exact (Nat.not_even_iff_odd.mpr hodd_rhs) (even_iff_two_dvd.mpr h2dvd)

/-- Pure-odd `v_q % 8 = 3` case: every other prime divides `m` to an exponent `≡ 1 mod 4`, at least
one other prime has exponent `≥ 5`, all primes of exponent `≥ 2` are `≥ (2^k - 1) / 3`, and
`q ≥ (2^k - 1) / 3 + 2`. -/
def H1 : Prop := ∀ m k q : ℕ, Odd m → 4 ≤ k → Even k →
  let M := (2 ^ k - 1) / 3
  M * σ 1 m = (M + 1) * usigma m → M ∣ usigma m → M + 1 ∣ σ 1 m →
  q.Prime → q ∣ m → m.factorization q % 8 = 3 → M + 2 ≤ q →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  (∀ p : ℕ, p.Prime → p ∣ m → 2 ≤ m.factorization p → M ≤ p) →
  (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ q ∧ 5 ≤ m.factorization p) → False

/-- Mixed `v_q % 8 = 3` case: some prime `r` has even exponent and a second prime `s ≠ q` has
exponent `≡ 3 mod 4`, with all primes of exponent `≥ 2` at least `(2^k - 1) / 3` and `q, s ≥ M + 2`. -/
def H2 : Prop := ∀ m k q r s : ℕ, Odd m → 4 ≤ k → Even k →
  let M := (2 ^ k - 1) / 3
  M * σ 1 m = (M + 1) * usigma m → M ∣ usigma m → M + 1 ∣ σ 1 m →
  q.Prime → q ∣ m → m.factorization q % 8 = 3 → M + 2 ≤ q →
  r.Prime → r ∣ m → Even (m.factorization r) →
  s.Prime → s ∣ m → s ≠ q → m.factorization s % 4 = 3 → M + 2 ≤ s →
  (∀ p : ℕ, p.Prime → p ∣ m → 2 ≤ m.factorization p → M ≤ p) → False

/-- High-exponent `v_q % 8 = 7` case: 2-adic balance forces a prime `r` with even exponent, with
all primes of exponent `≥ 2` at least `(2^k - 1) / 3` and `q ≥ M + 2`. -/
def H3 : Prop := ∀ m k q r : ℕ, Odd m → 4 ≤ k → Even k →
  let M := (2 ^ k - 1) / 3
  M * σ 1 m = (M + 1) * usigma m → M ∣ usigma m → M + 1 ∣ σ 1 m →
  q.Prime → q ∣ m → m.factorization q % 8 = 7 → M + 2 ≤ q →
  r.Prime → r ∣ m → Even (m.factorization r) →
  (∀ p : ℕ, p.Prime → p ∣ m → 2 ≤ m.factorization p → M ≤ p) → False

theorem main : H1 → H2 → H3 → OMA.R_OeisA63880_mod_216_of_a_R1_H2_R1.H1 := by
  intro hPure hMixed hSeven m k ho hk4 hke heq
  obtain ⟨hM5, hMmod, _, hMeq, hMdvd, hM1dvd⟩ := mersenne_even_facts ho hk4 hke heq
  set M := (2 ^ k - 1) / 3
  have hM0 : 0 < M := by omega
  obtain ⟨q, hqp, hqd, hqmod4⟩ := exists_mod4_three ho hMmod hMeq
  have hq3 : 3 ≤ m.factorization q := by omega
  have hqge : M + 2 ≤ q := q_ge_M_add_two ho hM0 hMmod hMeq hqp hqd hq3
  have hpge : ∀ p : ℕ, p.Prime → p ∣ m → 2 ≤ m.factorization p → M ≤ p :=
    fun p hp hpd he2 => prime_ge_M ho hM0 hMeq hp hpd he2
  by_cases hE : ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ Even (m.factorization r)
  · obtain ⟨r, hrp, hrd, her⟩ := hE
    by_cases hq8 : m.factorization q % 8 = 7
    · exact hSeven m k q r ho hk4 hke hMeq hMdvd hM1dvd hqp hqd hq8 hqge hrp hrd her hpge
    · have hq8_3 : m.factorization q % 8 = 3 := by omega
      by_cases hS : ∃ s : ℕ, s ≠ q ∧ m.factorization s % 4 = 3
      · obtain ⟨s, hsq, hs4⟩ := hS
        have hsz : m.factorization s ≠ 0 := by omega
        have hsm : s ∈ m.primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hsz
        have hsp := Nat.prime_of_mem_primeFactors hsm
        have hsd := Nat.dvd_of_mem_primeFactors hsm
        have hsge : M + 2 ≤ s := q_ge_M_add_two ho hM0 hMmod hMeq hsp hsd (by omega)
        exact hMixed m k q r s ho hk4 hke hMeq hMdvd hM1dvd hqp hqd hq8_3 hqge
          hrp hrd her hsp hsd hsq hs4 hsge hpge
      · exact no_gain_even ho hMmod hMeq hq8_3 hrp hrd her (fun s hsq hs4 => hS ⟨s, hsq, hs4⟩)
  · have hodd : ∀ p : ℕ, p.Prime → p ∣ m → Odd (m.factorization p) := fun p hp hpd =>
      Nat.not_even_iff_odd.mp (fun he => hE ⟨p, hp, hpd, he⟩)
    by_cases hq8 : m.factorization q % 8 = 7
    · exact no_seven_all_odd ho hMmod hMeq hodd hq8
    · have hq8_3 : m.factorization q % 8 = 3 := by omega
      have hother1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1 := by
        intro p hp hpd hpq
        by_contra hne1
        have h3 : m.factorization p % 4 = 3 := by
          obtain ⟨c, hc⟩ := hodd p hp hpd; omega
        exact no_double_all_odd ho hMmod hMeq hodd hqmod4 hpq h3
      have hcard2 := two_le_powerful_card ho hM0 hMeq hqp hqd hq3
      have hex2 : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ q ∧ 5 ≤ m.factorization p := by
        let S := m.primeFactors.filter (fun p => 2 ≤ m.factorization p)
        have hne : (S.erase q).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : S ⊆ {q} := by
            intro x hx
            by_contra hxq
            have hxne : x ≠ q := by simpa using hxq
            have : x ∈ S.erase q := Finset.mem_erase.mpr ⟨hxne, hx⟩
            rw [hemp] at this; exact Finset.notMem_empty x this
          have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
          dsimp [S] at hle1; omega
        obtain ⟨p, hp⟩ := hne
        have hpq : p ≠ q := (Finset.mem_erase.mp hp).1
        have hpS : p ∈ S := Finset.mem_of_mem_erase hp
        have hpm := (Finset.mem_filter.mp hpS).1
        have hp2 := (Finset.mem_filter.mp hpS).2
        have hpp := Nat.prime_of_mem_primeFactors hpm
        have hpd := Nat.dvd_of_mem_primeFactors hpm
        have hpmod := hother1 p hpp hpd hpq
        exact ⟨p, hpp, hpd, hpq, by omega⟩
      exact hPure m k q ho hk4 hke hMeq hMdvd hM1dvd hqp hqd hq8_3 hqge hother1 hpge hex2

end OMA.R_OeisA63880_mod_216_of_a_R1_H2_R1_H1_R1
