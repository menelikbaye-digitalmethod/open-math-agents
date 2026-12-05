import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H3_R1
import Mathlib.Tactic

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H3.R1.H2.R1 of step
-- OeisA63880.mod_216_of_a.R1.H3.R1.H3.R1.H2
-- A prime of exponent one contributes the same factor `p + 1` to both divisor sums, so the
-- equation `91 * σ 1 t = 100 * usigma t` descends to the powerful core `d` of `t` (every
-- prime of `d` has exponent at least two). A prime power `p ^ a` with `a ≥ 2` multiplies the
-- ratio `σ 1 / usigma` by more than `1 + p / (p ^ 2 + 1)`, which already exceeds `100 / 91`
-- for `p = 5` and `p = 7`, so the core is coprime to `2 * 3 * 5 * 7`. It is neither `1` nor
-- a prime power, and what is left is split by the number of primes of the core:
-- exactly two primes (a bounded exponential equation), or at least three.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H3_R1_H2_R1

open OeisA63880
open scoped ArithmeticFunction.sigma
open OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H3_R1 (usigma_one usigma_primepow
  not_primepow_of_equation)

private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m*q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d*t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b*t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d*b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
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

/-- The unitary divisor sum picks up the factor `q + 1` from a coprime prime power `q`. -/
private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m*q) = usigma m * (q+1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b*q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private theorem usigma_le_sigma (s : ℕ) : usigma s ≤ σ 1 s := by
  rw [ArithmeticFunction.sigma_one_apply]
  unfold usigma unitaryDivisors
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem sigma_pos' {s : ℕ} (hs : s ≠ 0) : 0 < σ 1 s := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨s, Nat.mem_divisors_self s hs, Nat.pos_of_ne_zero hs⟩

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- The two largest divisors of a prime power. -/
private theorem sigma_two_terms {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p ^ (k + 1) + p ^ (k + 2) ≤ σ 1 (p ^ (k + 2)) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ,
    Finset.sum_range_succ, add_assoc]
  exact Nat.le_add_left _ _

/-- Descent to the powerful core: primes of exponent one cancel from the equation. -/
private theorem core : ∀ t : ℕ, t ≠ 0 → 91 * σ 1 t = 100 * usigma t →
    ∃ d : ℕ, d ∣ t ∧ 91 * σ 1 d = 100 * usigma d ∧
      ∀ p : ℕ, p.Prime → p ∣ d → p ^ 2 ∣ d := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht heq
    by_cases hpow : ∀ p : ℕ, p.Prime → p ∣ t → p ^ 2 ∣ t
    · exact ⟨t, dvd_rfl, heq, hpow⟩
    · push Not at hpow
      obtain ⟨p, hp, ⟨s, rfl⟩, hp2⟩ := hpow
      have hs : s ≠ 0 := by
        rintro rfl
        exact ht (mul_zero p)
      have hps : ¬ p ∣ s := by
        rintro ⟨u, rfl⟩
        exact hp2 ⟨u, by ring⟩
      have hc : p.Coprime s := hp.coprime_iff_not_dvd.2 hps
      have hlt : s < p * s := by
        have h1 := hp.one_lt
        have h2 := Nat.pos_of_ne_zero hs
        nlinarith
      have hsig : σ 1 (p * s) = (p + 1) * σ 1 s := by
        rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, sigma_prime hp]
      have hus : usigma (p * s) = usigma s * (p + 1) := by
        rw [mul_comm p s]
        exact unitarySum (Nat.pos_of_ne_zero hs) hp.isPrimePow hc
      rw [hsig, hus] at heq
      have hp1 : 0 < p + 1 := Nat.succ_pos p
      have heq' : 91 * σ 1 s = 100 * usigma s :=
        Nat.eq_of_mul_eq_mul_left hp1 (by linear_combination heq)
      obtain ⟨d, hds, hd, hdp⟩ := ih s hlt hs heq'
      exact ⟨d, hds.trans (dvd_mul_left s p), hd, hdp⟩

/-- Each prime power component of a solution has ratio at most `100 / 91` on its own. -/
private theorem size {d p : ℕ} (hd : d ≠ 0) (hp : p.Prime) (hpd : p ∣ d)
    (heq : 91 * σ 1 d = 100 * usigma d) :
    91 * σ 1 (p ^ d.factorization p) ≤ 100 * (p ^ d.factorization p + 1) := by
  have ha : 0 < d.factorization p := hp.factorization_pos_of_dvd hd hpd
  have hmul : p ^ d.factorization p * (d / p ^ d.factorization p) = d :=
    Nat.ordProj_mul_ordCompl_eq_self d p
  have hcop : Nat.Coprime (p ^ d.factorization p) (d / p ^ d.factorization p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hd)
  generalize d.factorization p = a at ha hmul hcop ⊢
  generalize d / p ^ a = s at hmul hcop
  subst hmul
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hd (mul_zero _)
  have hpp : IsPrimePow (p ^ a) := hp.isPrimePow.pow ha.ne'
  have hsig : σ 1 (p ^ a * s) = σ 1 (p ^ a) * σ 1 s :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hus : usigma (p ^ a * s) = usigma s * (p ^ a + 1) := by
    rw [mul_comm (p ^ a) s]
    exact unitarySum (Nat.pos_of_ne_zero hs0) hpp hcop
  rw [hsig, hus] at heq
  have hle := usigma_le_sigma s
  have hpos := sigma_pos' hs0
  by_contra hlt
  have hlt' : 100 * (p ^ a + 1) < 91 * σ 1 (p ^ a) := not_le.1 hlt
  have h1 : 100 * (p ^ a + 1) * σ 1 s < 91 * σ 1 (p ^ a) * σ 1 s :=
    mul_lt_mul_of_pos_right hlt' hpos
  have h2 : 100 * (p ^ a + 1) * usigma s ≤ 100 * (p ^ a + 1) * σ 1 s :=
    Nat.mul_le_mul_left _ hle
  nlinarith [h1, h2, heq]

/-- The powerful core of a solution is divisible by neither `5` nor `7`. -/
private theorem not_small {d p : ℕ} (hd : d ≠ 0) (hp : p.Prime) (hsq : p ^ 2 ∣ d)
    (heq : 91 * σ 1 d = 100 * usigma d) (hsmall : p = 5 ∨ p = 7) : False := by
  have ha : 2 ≤ d.factorization p := (hp.pow_dvd_iff_le_factorization hd).1 hsq
  have hsz := size hd hp ((dvd_pow_self p two_ne_zero).trans hsq) heq
  obtain ⟨k, hk⟩ : ∃ k, d.factorization p = k + 2 := ⟨d.factorization p - 2, by omega⟩
  rw [hk] at hsz
  have htt := sigma_two_terms hp k
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  have e1 : p ^ (k + 1) = p * p ^ k := by ring
  have e2 : p ^ (k + 2) = p * p * p ^ k := by ring
  rcases hsmall with rfl | rfl
  · omega
  · omega

private theorem eleven_le {d p : ℕ} (hp : p.Prime) (hpd : p ∣ d) (ho : Odd d)
    (h3 : ¬ 3 ∣ d) (h5 : ¬ 5 ∣ d) (h7 : ¬ 7 ∣ d) : 11 ≤ p := by
  have h2 : ¬ 2 ∣ d := by
    obtain ⟨k, rfl⟩ := ho
    omega
  by_contra hlt
  have hlt' : p < 11 := not_le.1 hlt
  interval_cases p
  all_goals first
    | exact h2 hpd
    | exact h3 hpd
    | exact h5 hpd
    | exact h7 hpd
    | exact absurd hp (by norm_num)

/-- A core with exactly two primes is `p ^ a * q ^ b` and the equation becomes explicit. -/
private theorem two_primes {d p q : ℕ} (hd0 : d ≠ 0) (hpq : p ≠ q)
    (hpf : d.primeFactors = {p, q}) (heq : 91 * σ 1 d = 100 * usigma d) :
    91 * (σ 1 (p ^ d.factorization p) * σ 1 (q ^ d.factorization q)) =
      100 * ((p ^ d.factorization p + 1) * (q ^ d.factorization q + 1)) := by
  have hpm : p ∈ d.primeFactors := by
    rw [hpf]
    exact Finset.mem_insert_self p {q}
  have hqm : q ∈ d.primeFactors := by
    rw [hpf]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hq := Nat.prime_of_mem_primeFactors hqm
  have ha : d.factorization p ≠ 0 :=
    (hp.factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hpm)).ne'
  have hb : d.factorization q ≠ 0 :=
    (hq.factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hqm)).ne'
  have hprod := Nat.prod_primeFactors_pow_factorization hd0
  rw [hpf, Finset.prod_pair hpq] at hprod
  generalize d.factorization p = a at ha hprod ⊢
  generalize d.factorization q = b at hb hprod ⊢
  have hcop : Nat.Coprime (p ^ a) (q ^ b) := Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 hpq)
  have hsig : σ 1 (p ^ a * q ^ b) = σ 1 (p ^ a) * σ 1 (q ^ b) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hus : usigma (p ^ a * q ^ b) = (p ^ a + 1) * (q ^ b + 1) := by
    rw [unitarySum (pow_pos hp.pos a) (hq.isPrimePow.pow hb) hcop.symm,
      usigma_primepow (hp.isPrimePow.pow ha)]
  rw [hprod, hsig, hus] at heq
  exact heq

/-- Powerful cores with exactly two primes: an explicit exponential equation. The ratio
bounds force `p ≤ 19` and bound `q`, so this is a finite problem. -/
def H1 : Prop := ∀ p q a b : ℕ, p.Prime → q.Prime → 11 ≤ p → p < q → 2 ≤ a → 2 ≤ b →
  91 * (σ 1 (p ^ a) * σ 1 (q ^ b)) ≠ 100 * ((p ^ a + 1) * (q ^ b + 1))

/-- Powerful cores coprime to `2 * 3 * 5 * 7` with at least three primes. -/
def H2 : Prop := ∀ d : ℕ, Odd d → ¬ 3 ∣ d → ¬ 5 ∣ d → ¬ 7 ∣ d →
  (∀ p : ℕ, p.Prime → p ∣ d → p ^ 2 ∣ d) → 3 ≤ d.primeFactors.card →
  91 * σ 1 d ≠ 100 * usigma d

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 t ho h3 _ _ heq
  have ht : t ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero ho
  obtain ⟨d, hdt, hd, hpow⟩ := core t ht heq
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero ht hdt
  have hdo : Odd d := ho.of_dvd_nat hdt
  have hd3 : ¬ 3 ∣ d := fun h => h3 (h.trans hdt)
  have hd5 : ¬ 5 ∣ d := fun h =>
    not_small hd0 (by norm_num) (hpow 5 (by norm_num) h) hd (Or.inl rfl)
  have hd7 : ¬ 7 ∣ d := fun h =>
    not_small hd0 (by norm_num) (hpow 7 (by norm_num) h) hd (Or.inr rfl)
  have hnpp : ¬ IsPrimePow d := not_primepow_of_equation hd3 hd
  have hd1 : d ≠ 1 := by
    rintro rfl
    rw [ArithmeticFunction.isMultiplicative_sigma.map_one, usigma_one] at hd
    omega
  have hc0 : d.primeFactors.card ≠ 0 := by
    intro hc
    rcases Nat.primeFactors_eq_empty.1 (Finset.card_eq_zero.1 hc) with h | h
    · exact hd0 h
    · exact hd1 h
  have hc1 : d.primeFactors.card ≠ 1 := fun hc =>
    hnpp (isPrimePow_iff_card_primeFactors_eq_one.2 hc)
  by_cases hc2 : d.primeFactors.card = 2
  · obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.1 hc2
    have hpm : p ∈ d.primeFactors := by
      rw [hpf]
      exact Finset.mem_insert_self p {q}
    have hqm : q ∈ d.primeFactors := by
      rw [hpf]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hq := Nat.prime_of_mem_primeFactors hqm
    have hpd := Nat.dvd_of_mem_primeFactors hpm
    have hqd := Nat.dvd_of_mem_primeFactors hqm
    have ha : 2 ≤ d.factorization p := (hp.pow_dvd_iff_le_factorization hd0).1 (hpow p hp hpd)
    have hb : 2 ≤ d.factorization q := (hq.pow_dvd_iff_le_factorization hd0).1 (hpow q hq hqd)
    have hp11 := eleven_le hp hpd hdo hd3 hd5 hd7
    have hq11 := eleven_le hq hqd hdo hd3 hd5 hd7
    have key := two_primes hd0 hpq hpf hd
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · exact h1 p q _ _ hp hq hp11 hlt ha hb key
    · exact h1 q p _ _ hq hp hq11 hlt hb ha (by linear_combination key)
  · exact h2 d hdo hd3 hd5 hd7 hpow (by omega) hd

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H3_R1_H2_R1
