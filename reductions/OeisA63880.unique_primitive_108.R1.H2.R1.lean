import OMAReductions.R_OeisA63880_unique_primitive_108_R1

-- Reduction OeisA63880.unique_primitive_108.R1.H2.R1 of step OeisA63880.unique_primitive_108.R1.H2
-- Credit: @galkatz373. Uses unitary divisor decomposition from desenyon (reduction 1353) / PanPapag
-- and 2-adic prime-power balance adapted from Jakeybakeypants (PR #48723 / #48724).

/-!
# Structural classification of primitive A063880 terms with at least 4 distinct prime factors

Suppose `n` is a primitive term of A063880 (`IsPrimitiveTerm n`) with `4 ≤ n.primeFactors.card`.
1. By `powerful_of_isPrimitiveTerm`, every prime factor of `n` divides `n` to exponent `≥ 2`.
2. Since `A 108` holds and `108` has only 2 prime factors (`108 ≠ n`), primitivity implies `¬ 108 ∣ n`.
3. Splitting on `2 ∣ n` and `3 ∣ n`:
   - **Odd `n` (`H1`):** `σ 1 n = 2 * usigma n` forces a 2-adic surplus of `+1`, so `∃ q ∣ n` with
     `n.factorization q % 4 = 3`.
   - **`2 ∣ n` and `3 ∣ n` (`H2`):** `¬ 108 ∣ n` and powerfulness force `n.factorization 3 = 2`.
     Peeling `2^a` and `3^2` gives `(2^(a+1) - 1) * 13 * σ 1 t = (2^(a+1) + 2) * 10 * usigma t`,
     whose inequality `(2^(a+1) - 1) * 13 ≤ (2^(a+1) + 2) * 10` forces `a = 2` (`36 ‖ n`) and
     `91 * σ 1 t = 100 * usigma t` for `t = n / 36` (odd, powerful, `2 ≤ t.primeFactors.card`).
     Exact rational ratio bounds eliminate `5 ∣ t` (`31/26 > 100/91`), `7 ∣ t` (`57/50 > 100/91`),
     and `11^3 ∣ t` (`122/111 > 100/91`), while `v_2(100) = 2` forces either a prime `q ∣ t` with
     `t.factorization q % 8 = 7` or two distinct primes `q₁, q₂ ∣ t` with `v_q % 4 = 3`.
   - **`4 ‖ n` and `¬ 3 ∣ n` (`H3`):** peeling `2^2` yields `7 * σ 1 d = 10 * usigma d` with
     `7 ∣ usigma d`, `10 ∣ σ 1 d`, odd powerful `d` (`3 ≤ d.primeFactors.card`), and `∃ q ∣ d` with
     `d.factorization q % 4 = 3`.
   - **`8 ∣ n` and `¬ 3 ∣ n` (`H4`):** peeling `2^a` (`k = a + 1 ≥ 4`) yields
     `(2^k - 1) * σ 1 d = (2^k + 2) * usigma d`, odd powerful `d` (`3 ≤ d.primeFactors.card`),
     every prime `p ∣ d` satisfies `(2^k - 1) / 3 ≤ p`, and `∃ q ∣ d` with
     `d.factorization q % 4 = 3` and `2^k + 3 ≤ 3 * q`.
-/

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1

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

private theorem odd_geom {x : ℕ} (hx : Odd x) (k : ℕ) :
    Odd (∑ j ∈ Finset.range (2 * k + 1), x ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ]
    exact (ih.add_odd hx.pow).add_odd hx.pow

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

private theorem exists_mod4_three_of_two_dvd {m A B : ℕ} (ho : Odd m) (hAo : Odd A) (h2B : 2 ∣ B)
    (heq : A * σ 1 m = B * usigma m) :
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
  have hdiv : A * σ 1 m ∣ A * t * usigma m := by
    have := Nat.mul_dvd_mul_left A dt
    simpa [mul_assoc] using this
  rw [heq] at hdiv
  obtain ⟨c, hc⟩ := h2B
  have h2dvd : 2 ∣ A * t := by
    have hpos : 0 < usigma m := usigma_pos ho.pos
    have h2 : 2 * usigma m ∣ A * t * usigma m := dvd_trans ⟨c, by rw [hc]; ring⟩ hdiv
    exact Nat.dvd_of_mul_dvd_mul_right hpos h2
  exact (Nat.not_even_iff_odd.mpr (hAo.mul ht)) (even_iff_two_dvd.mpr h2dvd)

private theorem surplus_ge_two_of_four_dvd {m A B : ℕ} (ho : Odd m) (hAo : Odd A) (h4B : 4 ∣ B)
    (heq : A * σ 1 m = B * usigma m) :
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ m.factorization q % 8 = 7) ∨
    (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ m ∧ q₂ ∣ m ∧
      m.factorization q₁ % 4 = 3 ∧ m.factorization q₂ % 4 = 3) := by
  obtain ⟨q, hqp, hqd, hq3⟩ := exists_mod4_three_of_two_dvd ho hAo (dvd_trans (by decide : 2 ∣ 4) h4B) heq
  by_cases h7 : m.factorization q % 8 = 7
  · exact Or.inl ⟨q, hqp, hqd, h7⟩
  · have hq8 : m.factorization q % 8 = 3 := by omega
    by_cases hex2 : ∃ q₂ : ℕ, q₂.Prime ∧ q₂ ≠ q ∧ q₂ ∣ m ∧ m.factorization q₂ % 4 = 3
    · obtain ⟨q₂, hq2p, hne, hq2d, hq23⟩ := hex2
      exact Or.inr ⟨q, q₂, hqp, hq2p, hne.symm, hqd, hq2d, hq3, hq23⟩
    · exfalso
      push Not at hex2
      have hm : m ≠ 0 := ho.pos.ne'
      have hqz : m.factorization q ≠ 0 := by omega
      obtain ⟨hσ1, hu1⟩ := peel hm hqp hqz
      have ho1 : Odd (m / q ^ m.factorization q) := ho.of_dvd_nat (Nat.ordCompl_dvd m q)
      have hf1 := Nat.factorization_ordCompl m q
      obtain ⟨t, ht, dt⟩ := product_bound_no_three _ ho1 (by
        intro s
        rw [hf1]
        by_cases hs : s = q
        · subst hs; simp
        · rw [Finsupp.erase_ne hs]
          by_cases hsz : m.factorization s = 0
          · omega
          · have hsm : s ∈ m.primeFactors := by
              rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hsz
            exact hex2 s (Nat.prime_of_mem_primeFactors hsm) hs (Nat.dvd_of_mem_primeFactors hsm))
      obtain ⟨u, hu, du⟩ := pp_three_mod8 hqp (ho.of_dvd_nat hqd) hq8
      have hkey : σ 1 m ∣ 2 * (u * t) * usigma m := by
        rw [hσ1, hu1]
        convert Nat.mul_dvd_mul du dt using 1; ring
      have hkeyA : A * σ 1 m ∣ 2 * (A * u * t) * usigma m := by
        have := Nat.mul_dvd_mul_left A hkey
        convert this using 1; ring
      rw [heq] at hkeyA
      obtain ⟨c, hc⟩ := h4B
      have h4dvd : 4 * usigma m ∣ 2 * (A * u * t) * usigma m :=
        dvd_trans ⟨c, by rw [hc]; ring⟩ hkeyA
      have h2dvd : 2 ∣ A * u * t := by
        have hpos : 0 < 2 * usigma m := by have := usigma_pos ho.pos; omega
        have h1 : 2 * (2 * usigma m) ∣ (A * u * t) * (2 * usigma m) := by
          convert h4dvd using 1 <;> ring
        exact Nat.dvd_of_mul_dvd_mul_right hpos h1
      exact (Nat.not_even_iff_odd.mpr ((hAo.mul hu).mul ht)) (even_iff_two_dvd.mpr h2dvd)

-- Exact rational ratio lemmas.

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

private theorem feq_le_ratio {m A B p e : ℕ} (hm0 : 0 < m) (hA0 : 0 < A)
    (heq : A * σ 1 m = B * usigma m) (hp : p.Prime) (hpd : p ∣ m)
    (he : e ≤ m.factorization p) :
    feq p e ≤ (B : ℚ) / (A : ℚ) := by
  obtain ⟨hσ, hu⟩ := sigma_usigma_prod m hm0
  have hprod : ∏ r ∈ m.primeFactors, feq r (m.factorization r) = (B : ℚ) / (A : ℚ) := by
    simp only [feq, Finset.prod_div_distrib]
    have hden_pos : (0 : ℚ) < ∏ r ∈ m.primeFactors, ((r ^ m.factorization r + 1 : ℕ) : ℚ) :=
      Finset.prod_pos fun r _ => by positivity
    have hApos : (0 : ℚ) < (A : ℚ) := by exact_mod_cast hA0
    rw [div_eq_div_iff hden_pos.ne' hApos.ne']
    have hσq : (∏ r ∈ m.primeFactors, ((σ 1 (r ^ m.factorization r) : ℕ) : ℚ)) = (σ 1 m : ℚ) := by
      exact_mod_cast hσ.symm
    have huq : (∏ r ∈ m.primeFactors, ((r ^ m.factorization r + 1 : ℕ) : ℚ)) = (usigma m : ℚ) := by
      exact_mod_cast hu.symm
    rw [hσq, huq, mul_comm (σ 1 m : ℚ)]
    exact_mod_cast heq
  have hpM : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hm0.ne'⟩
  have h1le : 1 ≤ ∏ r ∈ m.primeFactors.erase p, feq r (m.factorization r) :=
    one_le_prod_rat fun r hr => by
      have hrM := Finset.mem_of_mem_erase hr
      have hrp := Nat.prime_of_mem_primeFactors hrM
      have hrd := Nat.dvd_of_mem_primeFactors hrM
      exact feq_ge_one hrp (hrp.factorization_pos_of_dvd hm0.ne' hrd)
  have hsplit : feq p (m.factorization p) * ∏ r ∈ m.primeFactors.erase p, feq r (m.factorization r) =
      (B : ℚ) / (A : ℚ) := by
    rw [Finset.mul_prod_erase m.primeFactors (fun r => feq r (m.factorization r)) hpM]; exact hprod
  have hmono := feq_mono hp he
  have hge1 := feq_ge_one hp (hp.factorization_pos_of_dvd hm0.ne' hpd)
  nlinarith

private theorem feq_two_formula {p : ℕ} (hp : p.Prime) :
    feq p 2 = ((p ^ 2 + p + 1 : ℕ) : ℚ) / ((p ^ 2 + 1 : ℕ) : ℚ) := by
  rw [feq, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  congr 1; push_cast; ring

private theorem feq_three_formula {q : ℕ} (hq : q.Prime) :
    feq q 3 = ((q ^ 2 + 1 : ℕ) : ℚ) / ((q ^ 2 - q + 1 : ℕ) : ℚ) := by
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

-- Structural helpers for peeling `p ^ v_p(n)`.

private theorem ordCompl_powerful {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpow : n.Powerful) :
    (n / p ^ n.factorization p).Powerful := by
  intro r hr
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hne : r ≠ p := by
    intro h
    subst h
    have hcop := Nat.coprime_ordCompl hrp hn
    exact hrp.not_dvd_one (Nat.dvd_gcd dvd_rfl hrd |>.trans (by rw [hcop]))
  have hm0 : n / p ^ n.factorization p ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  have hrn : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hrp, hrd.trans (Nat.ordCompl_dvd n p), hn⟩
  have h2 : 2 ≤ n.factorization r := (hrp.pow_dvd_iff_le_factorization hn).1 (hpow r hrn)
  have hfac : (n / p ^ n.factorization p).factorization r = n.factorization r := by
    rw [Nat.factorization_ordCompl n p, Finsupp.erase_ne hne]
  exact (hrp.pow_dvd_iff_le_factorization hm0).2 (hfac ▸ h2)

private theorem ordCompl_card {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpd : p ∣ n) :
    (n / p ^ n.factorization p).primeFactors.card + 1 = n.primeFactors.card := by
  have he : n.factorization p ≠ 0 := (hp.factorization_pos_of_dvd hn hpd).ne'
  have hm0 : n / p ^ n.factorization p ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  have hmul : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hnotmem : p ∉ (n / p ^ n.factorization p).primeFactors := by
    intro hm
    have hpd' := Nat.dvd_of_mem_primeFactors hm
    have hcop := Nat.coprime_ordCompl hp hn
    exact hp.not_dvd_one (Nat.dvd_gcd dvd_rfl hpd' |>.trans (by rw [hcop]))
  have hpf : n.primeFactors = insert p (n / p ^ n.factorization p).primeFactors := by
    conv_lhs => rw [← hmul]
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm0,
      Nat.primeFactors_pow p he, hp.primeFactors]
    simp
  rw [hpf, Finset.card_insert_of_notMem hnotmem]

private theorem sigma_two_pow (a : ℕ) : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have h := geom_sum_mul_add 1 (a + 1)
  norm_num at h
  omega

/-- Odd powerful case: no odd powerful `n` with at least 4 distinct prime factors satisfies `A n`
and has a prime `q ∣ n` with `n.factorization q % 4 = 3`. -/
def H1 : Prop := ∀ n q : ℕ, Odd n → A n → n.Powerful → 4 ≤ n.primeFactors.card →
  q.Prime → q ∣ n → n.factorization q % 4 = 3 → False

/-- `36 ‖ n` case: no odd powerful `t` with at least 2 distinct prime factors, all primes `≥ 11`,
`t.factorization 11 ≤ 2`, `91 * σ 1 t = 100 * usigma t`, and 2-adic surplus `≥ 2`
(either a prime with `v_q % 8 = 7` or two distinct primes with `v_q % 4 = 3`) exists. -/
def H2 : Prop := ∀ t : ℕ, Odd t → t.Powerful → 2 ≤ t.primeFactors.card →
  91 * σ 1 t = 100 * usigma t →
  (∀ p ∈ t.primeFactors, 11 ≤ p) → t.factorization 11 ≤ 2 →
  ((∃ q : ℕ, q.Prime ∧ q ∣ t ∧ t.factorization q % 8 = 7) ∨
   (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ t ∧ q₂ ∣ t ∧
     t.factorization q₁ % 4 = 3 ∧ t.factorization q₂ % 4 = 3)) → False

/-- `4 ‖ n`, `3 ∤ n` case: no odd powerful `d` with `¬ 3 ∣ d`, at least 3 distinct prime factors,
`7 * σ 1 d = 10 * usigma d`, `7 ∣ usigma d`, `10 ∣ σ 1 d`, and a prime `q ∣ d` with
`d.factorization q % 4 = 3` exists. -/
def H3 : Prop := ∀ d q : ℕ, Odd d → ¬ 3 ∣ d → d.Powerful → 3 ≤ d.primeFactors.card →
  7 * σ 1 d = 10 * usigma d → 7 ∣ usigma d → 10 ∣ σ 1 d →
  q.Prime → q ∣ d → d.factorization q % 4 = 3 → False

/-- `8 ∣ n`, `3 ∤ n` Mersenne-multiplier case: no odd powerful `d` with `¬ 3 ∣ d`, at least 3
distinct prime factors, and `k ≥ 4` satisfies `(2^k - 1) * σ 1 d = (2^k + 2) * usigma d` with
every prime `p ∣ d` satisfying `(2^k - 1) / 3 ≤ p` and a prime `q ∣ d` with
`d.factorization q % 4 = 3` and `2^k + 3 ≤ 3 * q`. -/
def H4 : Prop := ∀ d k q : ℕ, Odd d → ¬ 3 ∣ d → d.Powerful → 3 ≤ d.primeFactors.card →
  4 ≤ k → (2 ^ k - 1) * σ 1 d = (2 ^ k + 2) * usigma d →
  (∀ p ∈ d.primeFactors, (2 ^ k - 1) / 3 ≤ p) →
  q.Prime → q ∣ d → d.factorization q % 4 = 3 → 2 ^ k + 3 ≤ 3 * q → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA63880_unique_primitive_108_R1.H2 := by
  intro h1 h2 h3 h4 n hcard hn
  have hA : A n := hn.mem
  have hn0 : 0 < n := hA.1
  have hne0 : n ≠ 0 := hn0.ne'
  have hpow : n.Powerful := powerful_of_isPrimitiveTerm hn
  have hnot108 : ¬ 108 ∣ n := by
    intro h108
    have hne108 : n ≠ 108 := by
      intro h
      subst h
      have hpf108 : (108 : ℕ).primeFactors = {2, 3} := by
        rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 by norm_num,
          Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_pow 2 (by norm_num), Nat.primeFactors_pow 3 (by norm_num),
          Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
        decide
      rw [hpf108] at hcard
      norm_num at hcard
    have hlt108 : 108 < n := lt_of_le_of_ne (Nat.le_of_dvd hn0 h108) (Ne.symm hne108)
    exact hn.not_mem_of_dvd_of_lt h108 hlt108 a_108
  by_cases h2dvd : 2 ∣ n
  · -- Even `n`: peel `2 ^ a` where `a = n.factorization 2 ≥ 2`.
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hne0⟩
    have ha2 : 2 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hne0).1 (hpow 2 h2mem)
    set a := n.factorization 2
    set d := n / 2 ^ a
    have hd0 : 0 < d := Nat.ordCompl_pos 2 hne0
    have hodd_d : Odd d := by
      rw [Nat.odd_iff]
      have hcop := Nat.coprime_ordCompl Nat.prime_two hne0
      have hnot2 : ¬ 2 ∣ d := fun h =>
        Nat.prime_two.not_dvd_one (Nat.dvd_gcd dvd_rfl h |>.trans (by rw [hcop]))
      omega
    have hpow_d : d.Powerful := ordCompl_powerful hne0 Nat.prime_two hpow
    have hcard_d : 3 ≤ d.primeFactors.card := by
      have hc := ordCompl_card hne0 Nat.prime_two h2dvd
      change d.primeFactors.card + 1 = n.primeFactors.card at hc
      omega
    obtain ⟨hσ2, hu2⟩ := peel hne0 Nat.prime_two (by omega)
    change σ 1 n = σ 1 (2 ^ a) * σ 1 d at hσ2
    change usigma n = (2 ^ a + 1) * usigma d at hu2
    have hEq2 : (2 ^ (a + 1) - 1) * σ 1 d = (2 ^ (a + 1) + 2) * usigma d := by
      have hAeq := hA.2
      rw [hσ2, hu2, sigma_two_pow a] at hAeq
      have hpow2 : 2 * (2 ^ a + 1) = 2 ^ (a + 1) + 2 := by rw [pow_succ]; ring
      rw [← mul_assoc, hpow2] at hAeq
      exact hAeq
    by_cases h3dvd : 3 ∣ d
    · -- Subcase `2 ∣ n` and `3 ∣ n`: non-divisibility by 108 forces `v_3(d) = 2`,
      -- then `(2^(a+1) - 1) * 13 ≤ (2^(a+1) + 2) * 10` forces `a = 2` (`36 ‖ n`).
      have h3mem : 3 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hd0.ne'⟩
      have hb_ge2 : 2 ≤ d.factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization hd0.ne').1 (hpow_d 3 h3mem)
      have hfac3 : d.factorization 3 = n.factorization 3 := by
        rw [Nat.factorization_ordCompl n 2, Finsupp.erase_ne (by decide : (3 : ℕ) ≠ 2)]
      have hb_le2 : d.factorization 3 ≤ 2 := by
        by_contra hgt
        have h27 : 3 ^ 3 ∣ n :=
          (Nat.prime_three.pow_dvd_iff_le_factorization hne0).2 (by omega)
        have h4 : 2 ^ 2 ∣ n :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hne0).2 ha2
        have hcop427 : Nat.Coprime (2 ^ 2) (3 ^ 3) := by decide
        have h108 : 2 ^ 2 * 3 ^ 3 ∣ n := hcop427.mul_dvd_of_dvd_of_dvd h4 h27
        exact hnot108 (by norm_num at h108; exact h108)
      have hb2 : d.factorization 3 = 2 := by omega
      set t := d / 3 ^ d.factorization 3
      have ht0 : 0 < t := Nat.ordCompl_pos 3 hd0.ne'
      have hodd_t : Odd t := hodd_d.of_dvd_nat (Nat.ordCompl_dvd d 3)
      have hnot3_t : ¬ 3 ∣ t := fun h =>
        Nat.prime_three.not_dvd_one (Nat.dvd_gcd dvd_rfl h |>.trans
          (by rw [Nat.coprime_ordCompl Nat.prime_three hd0.ne']))
      have hpow_t : t.Powerful := ordCompl_powerful hd0.ne' Nat.prime_three hpow_d
      have hcard_t : 2 ≤ t.primeFactors.card := by
        have hc := ordCompl_card hd0.ne' Nat.prime_three h3dvd
        change t.primeFactors.card + 1 = d.primeFactors.card at hc
        omega
      obtain ⟨hσ3, hu3⟩ := peel hd0.ne' Nat.prime_three (by omega)
      change σ 1 d = σ 1 (3 ^ d.factorization 3) * σ 1 t at hσ3
      change usigma d = (3 ^ d.factorization 3 + 1) * usigma t at hu3
      have hσ9 : σ 1 (3 ^ 2) = 13 := by decide
      rw [hb2, hσ9] at hσ3
      rw [hb2] at hu3
      have hEq3 : (2 ^ (a + 1) - 1) * 13 * σ 1 t = (2 ^ (a + 1) + 2) * 10 * usigma t := by
        rw [hσ3, hu3] at hEq2
        linarith
      have ha_eq2 : a = 2 := by
        by_contra hne
        have ha3 : 3 ≤ a := by omega
        have hpow16 : 16 ≤ 2 ^ (a + 1) :=
          le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega))
        have hle := usigma_le_sigma t
        have hpos := usigma_pos ht0
        have hmul_le : (2 ^ (a + 1) - 1) * 13 * usigma t ≤ (2 ^ (a + 1) - 1) * 13 * σ 1 t :=
          Nat.mul_le_mul_left _ hle
        rw [hEq3] at hmul_le
        have hcoeff : (2 ^ (a + 1) - 1) * 13 ≤ (2 ^ (a + 1) + 2) * 10 :=
          Nat.le_of_mul_le_mul_right hmul_le hpos
        omega
      have hEq91 : 91 * σ 1 t = 100 * usigma t := by
        rw [ha_eq2] at hEq3
        norm_num at hEq3
        exact hEq3
      -- Eliminate 5 ∣ t and 7 ∣ t via exact rational ratio bounds.
      have hnot5_t : ¬ 5 ∣ t := by
        intro h5
        have h5mem : 5 ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, ht0.ne'⟩
        have h5e : 2 ≤ t.factorization 5 :=
          ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization ht0.ne').1 (hpow_t 5 h5mem)
        have hle := feq_le_ratio ht0 (by decide : 0 < 91) hEq91 (by decide : Nat.Prime 5) h5 h5e
        rw [feq_two_formula (by decide : Nat.Prime 5)] at hle
        norm_num at hle
      have hnot7_t : ¬ 7 ∣ t := by
        intro h7
        have h7mem : 7 ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, ht0.ne'⟩
        have h7e : 2 ≤ t.factorization 7 :=
          ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization ht0.ne').1 (hpow_t 7 h7mem)
        have hle := feq_le_ratio ht0 (by decide : 0 < 91) hEq91 (by decide : Nat.Prime 7) h7 h7e
        rw [feq_two_formula (by decide : Nat.Prime 7)] at hle
        norm_num at hle
      have hge11 : ∀ p ∈ t.primeFactors, 11 ≤ p := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        have hop := hodd_t.of_dvd_nat hpd
        have hp_odd := Nat.odd_iff.mp hop
        by_contra hlt
        have hp2 := hpp.two_le
        have : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 9 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact hnot3_t hpd
        · exact hnot5_t hpd
        · exact hnot7_t hpd
        · exact (by decide : ¬ Nat.Prime 9) hpp
      have h11_le2 : t.factorization 11 ≤ 2 := by
        by_contra hgt
        have h11e : 3 ≤ t.factorization 11 := by omega
        have h11d : 11 ∣ t := Nat.dvd_of_mem_primeFactors
          (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (by omega))
        have hle := feq_le_ratio ht0 (by decide : 0 < 91) hEq91 (by decide : Nat.Prime 11) h11d h11e
        rw [feq_three_formula (by decide : Nat.Prime 11)] at hle
        norm_num at hle
      have hsurp := surplus_ge_two_of_four_dvd hodd_t (by decide : Odd 91) (by decide : 4 ∣ 100) hEq91
      exact h2 t hodd_t hpow_t hcard_t hEq91 hge11 h11_le2 hsurp
    · -- Subcase `2 ∣ n` and `¬ 3 ∣ n`: split `a = 2` vs `a ≥ 3`.
      by_cases ha_eq2 : a = 2
      · have hEq7 : 7 * σ 1 d = 10 * usigma d := by
          rw [ha_eq2] at hEq2
          norm_num at hEq2
          exact hEq2
        have hcop710 : Nat.Coprime 7 10 := by decide
        have h7dvd : 7 ∣ usigma d := hcop710.dvd_of_dvd_mul_left ⟨σ 1 d, hEq7.symm⟩
        have h10dvd : 10 ∣ σ 1 d := hcop710.symm.dvd_of_dvd_mul_left ⟨usigma d, hEq7⟩
        obtain ⟨q, hqp, hqd, hq3⟩ :=
          exists_mod4_three_of_two_dvd hodd_d (by decide : Odd 7) (by decide : 2 ∣ 10) hEq7
        exact h3 d q hodd_d h3dvd hpow_d hcard_d hEq7 h7dvd h10dvd hqp hqd hq3
      · set k := a + 1
        have hk4 : 4 ≤ k := by omega
        have hpow16 : 16 ≤ 2 ^ k :=
          le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hk4)
        have h2k_even : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
        have hAodd : Odd (2 ^ k - 1) := by
          obtain ⟨c, hc⟩ := h2k_even
          exact ⟨c - 1, by omega⟩
        have h2B : 2 ∣ 2 ^ k + 2 := by
          obtain ⟨c, hc⟩ := h2k_even
          exact ⟨c + 1, by omega⟩
        obtain ⟨q, hqp, hqd, hq3⟩ := exists_mod4_three_of_two_dvd hodd_d hAodd h2B hEq2
        have hlb : ∀ p ∈ d.primeFactors, (2 ^ k - 1) / 3 ≤ p := by
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpd := Nat.dvd_of_mem_primeFactors hp
          have hpe : 2 ≤ d.factorization p :=
            (hpp.pow_dvd_iff_le_factorization hd0.ne').1 (hpow_d p hp)
          have hle := feq_le_ratio hd0 (by omega : 0 < 2 ^ k - 1) hEq2 hpp hpd hpe
          rw [feq_two_formula hpp] at hle
          have hApos : (0 : ℚ) < ((2 ^ k - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 ^ k - 1)
          have hdpos : (0 : ℚ) < ((p ^ 2 + 1 : ℕ) : ℚ) := by positivity
          rw [div_le_div_iff₀ hdpos hApos] at hle
          have hnat : (p ^ 2 + p + 1) * (2 ^ k - 1) ≤ (2 ^ k + 2) * (p ^ 2 + 1) := by
            exact_mod_cast hle
          have hop := hodd_d.of_dvd_nat hpd
          have hp_odd := Nat.odd_iff.mp hop
          have hp5 : 5 ≤ p := by
            have := hpp.two_le
            by_contra hlt
            have : p = 3 := by omega
            subst this
            exact h3dvd hpd
          by_contra hlt
          have h3p : 3 * p + 3 ≤ 2 ^ k - 1 := by omega
          have hadd : (2 ^ k - 1) + 3 = 2 ^ k + 2 := by omega
          rw [← hadd] at hnat
          nlinarith
        have hqlb : 2 ^ k + 3 ≤ 3 * q := by
          have hqe : 3 ≤ d.factorization q := by omega
          have hle := feq_le_ratio hd0 (by omega : 0 < 2 ^ k - 1) hEq2 hqp hqd hqe
          rw [feq_three_formula hqp] at hle
          have hApos : (0 : ℚ) < ((2 ^ k - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 ^ k - 1)
          have hdpos : (0 : ℚ) < ((q ^ 2 - q + 1 : ℕ) : ℚ) := by
            have := hqp.two_le; exact_mod_cast (show 0 < q ^ 2 - q + 1 by nlinarith)
          rw [div_le_div_iff₀ hdpos hApos] at hle
          have hnat : (q ^ 2 + 1) * (2 ^ k - 1) ≤ (2 ^ k + 2) * (q ^ 2 - q + 1) := by
            exact_mod_cast hle
          have hoq := hodd_d.of_dvd_nat hqd
          have hq_odd := Nat.odd_iff.mp hoq
          have hq5 : 5 ≤ q := by
            have := hqp.two_le
            by_contra hlt
            have : q = 3 := by omega
            subst this
            exact h3dvd hqd
          have hsub : q ≤ q ^ 2 := by nlinarith
          have hq_ineq : q * (2 ^ k + 2) ≤ 3 * q ^ 2 + 3 := by
            zify [hsub, show 1 ≤ 2 ^ k by omega] at hnat
            nlinarith
          by_contra hlt
          have hne_eq : 3 * q ≠ 2 ^ k + 2 := by
            intro heq
            obtain ⟨c, hc⟩ := h2k_even
            omega
          have h3q1 : 3 * q + 1 ≤ 2 ^ k + 2 := by omega
          nlinarith
        exact h4 d k q hodd_d h3dvd hpow_d hcard_d hk4 hEq2 hlb hqp hqd hq3 hqlb
  · -- Odd `n`.
    have hodd_n : Odd n := by rw [Nat.odd_iff]; omega
    have hEq1 : 1 * σ 1 n = 2 * usigma n := by simpa using hA.2
    obtain ⟨q, hqp, hqd, hq3⟩ :=
      exists_mod4_three_of_two_dvd hodd_n odd_one dvd_rfl hEq1
    exact h1 n q hodd_n hA hpow hcard hqp hqd hq3

end OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1
