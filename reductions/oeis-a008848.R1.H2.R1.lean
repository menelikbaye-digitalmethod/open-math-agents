import OMAReductions.R_oeis_a008848_R1
import Mathlib

/-!
# A008848, conjecture (2): squares x with sigma(x) a square prime power

Target (step `oeis-a008848.R1.H2`): if `x > 0` is a square, `sigma(x)` is a square and `sigma(x)`
is a prime power, then `x = 81` or `x = 400` (`sigma(81) = 11^2`, `sigma(400) = 31^2`).

Proved here, with no hypothesis (the multiplicative part of the problem):

* Write `x = prod p^(2 e_p)` (every exponent is even since `x` is a square) and
  `sigma(x) = q^m` with `q` prime. By multiplicativity `sigma(x) = prod sigma(p^(2 e_p))`, so each
  factor is a power `q^(a_p)` with `a_p >= 1`, and `m` is even because `sigma(x)` is a square.
* If some `a_p >= 2` is even, H3 gives `p^(2 e_p) = 3^4`, hence `q = 11`; then every other prime
  `r` of `x` would need `sigma(r^(2 e_r)) = 11`, which is impossible, so `x = 81`.
  An odd `a_p >= 3` is excluded by H1 (with H4 supplying the primality of `2 e_p + 1`).
* Otherwise every factor equals `q`, so `sigma(x) = q^(number of primes of x)`; that number is `m`,
  even and positive, hence at least 2. Any two primes `p < r` of `x` then satisfy
  `sigma(p^(2 e_p)) = sigma(r^(2 e_r)) = q`, and H2 (with H4) forces
  `(p^(2 e_p), r^(2 e_r)) = (2^4, 5^2)`. A third prime is impossible, so `x = 2^4 * 5^2 = 400`.

Hypotheses (statements about the repunits `sigma(p^(2e)) = 1 + p + ... + p^(2e)` with prime base
`p` and odd length `2e + 1 >= 3`):

* `H4` (elementary): a repunit of this kind that is a prime power has prime length `2e + 1`.
  Proof sketch: if `q ∣ 2e + 1` then `R_q(p)` divides the repunit, Fermat gives `q ∣ p - 1`, and
  lifting the exponent gives `R_q(p) = q < 1 + p`; if `2e + 1 = u v` with `u, v >= 2` then
  `R_(uv)(p) = R_u(p) R_v(p^u)` forces `q ∣ v`.
* `H1` (Nagell-Ljunggren equation `(x^n - 1)/(x - 1) = y^k` with odd `k >= 3`, prime base, prime
  `y`, prime length `n`): no solution. The Nagell-Ljunggren conjecture predicts that the only
  solutions with `k >= 2` are `121 = 11^2`, `400 = 20^2` and `343 = 7^3` (bases 3, 7, 18); none has
  a prime base and odd `k`. Open in general; the literature on special cases is not checked here.
* `H2` (Goormaghtigh equation `(x^M - 1)/(x - 1) = (y^N - 1)/(y - 1)` with prime bases, odd prime
  lengths and prime common value): the only solution is `31 = 1 + 2 + 4 + 8 + 16 = 1 + 5 + 25`.
  Goormaghtigh's conjecture predicts that the only nontrivial solutions are `31` and
  `8191 = (90^3 - 1)/89`, which has a composite base. Open in general.
* `H3` (Ljunggren's theorem, square case, prime base and prime-power value):
  `1 + p + ... + p^(2e) = q^(2b)` only for `p = 3`, `e = 2`. This is a special case of the step
  `oeis-a008848.R1.H1`, proved on main by a Pell descent, restated in the form used here.

H2 is implied by the target step (take `x = p^(2e) r^(2f)`); H1 is not implied by it but is a
special case of the Nagell-Ljunggren conjecture. A direct search finds no counterexample to H1,
H2, H3 for primes `p < 20000` and values below `10^24`.
-/
namespace OMA.R_oeis_a008848_R1_H2_R1

open OMA.S_oeis_a008848 ArithmeticFunction

/-- Nagell-Ljunggren, odd exponent: `sigma(p^(2e)) = 1 + p + ... + p^(2e)` is never `q^a` with
`q` prime and `a >= 3` odd (prime base `p`, `e >= 1`). -/
def H1 : Prop :=
  ∀ p q e a : ℕ, p.Prime → q.Prime → 1 ≤ e → (2 * e + 1).Prime → 3 ≤ a → Odd a →
    sigma 1 (p ^ (2 * e)) ≠ q ^ a

/-- Goormaghtigh with prime bases, odd lengths and prime common value: if
`sigma(p^(2e)) = sigma(r^(2f)) = q` with primes `p < r` and `q`, then this is
`1 + 2 + 4 + 8 + 16 = 1 + 5 + 25 = 31`. -/
def H2 : Prop :=
  ∀ p r e f q : ℕ, p.Prime → r.Prime → q.Prime → p < r → 1 ≤ e → 1 ≤ f →
    (2 * e + 1).Prime → (2 * f + 1).Prime →
    sigma 1 (p ^ (2 * e)) = q → sigma 1 (r ^ (2 * f)) = q →
    p = 2 ∧ e = 2 ∧ r = 5 ∧ f = 1

/-- Ljunggren's square case for a prime base and a prime-power value:
`sigma(p^(2e)) = q^(2b)` (`p`, `q` prime, `e, b >= 1`) only for `p^(2e) = 3^4`. -/
def H3 : Prop :=
  ∀ p q e b : ℕ, p.Prime → q.Prime → 1 ≤ e → 1 ≤ b →
    sigma 1 (p ^ (2 * e)) = q ^ (2 * b) → p = 3 ∧ e = 2

/-- Repunits that are prime powers have prime length: if `p`, `q` are primes, `e >= 1` and
`sigma(p^(2e)) = 1 + p + ... + p^(2e) = q^a`, then `2e + 1` is prime. -/
def H4 : Prop :=
  ∀ p q e a : ℕ, p.Prime → q.Prime → 1 ≤ e →
    sigma 1 (p ^ (2 * e)) = q ^ a → (2 * e + 1).Prime

-- Elementary lemmas used by the reduction.

theorem sigma_prime_pow_eq {p k : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i :=
  sigma_one_apply_prime_pow hp

theorem sigma_ge_of_le {p k j : ℕ} (hp : p.Prime) (hjk : j ≤ k) :
    ∑ i ∈ Finset.range (j + 1), p ^ i ≤ sigma 1 (p ^ k) := by
  rw [sigma_prime_pow_eq hp]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hjk))

theorem one_add_le_sigma {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    1 + p ≤ sigma 1 (p ^ k) := by
  have h := sigma_ge_of_le (j := 1) hp hk
  simp [Finset.sum_range_succ] at h
  omega

theorem sigma_sq_ne_eleven {r f : ℕ} (hr : r.Prime) (hf : 1 ≤ f) :
    sigma 1 (r ^ (2 * f)) ≠ 11 := by
  have hr2 : 2 ≤ r := hr.two_le
  intro h
  rcases Nat.lt_or_ge f 2 with hf2 | hf2
  · have hf1 : f = 1 := by omega
    subst hf1
    rw [sigma_prime_pow_eq hr] at h
    simp [Finset.sum_range_succ] at h
    have hr3 : r ≤ 3 := by nlinarith
    interval_cases r <;> omega
  · have h5 := sigma_ge_of_le (j := 4) hr (show 4 ≤ 2 * f by omega)
    simp [Finset.sum_range_succ] at h5
    have : 2 ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left hr2 4
    nlinarith

theorem sigma_81 : sigma 1 (3 ^ (2 * 2)) = 121 := by decide

theorem eq_of_pow_eq_121 {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (h : q ^ a = 121) : q = 11 := by
  have hdvd : q ∣ 11 ^ 2 := by
    rw [show (11 : ℕ) ^ 2 = 121 by norm_num, ← h]
    exact dvd_pow_self q (by omega)
  exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdvd)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008848_R1.H2 := by
  intro h1 h2 h3 h4 x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨⟨hx0, ⟨s, hs⟩, ⟨t, ht⟩⟩, hpp⟩ := hx
  obtain ⟨q, m, hqP, hm, hqm⟩ := hpp
  have hq : q.Prime := Nat.prime_iff.mpr hqP
  have hq2 : 2 ≤ q := hq.two_le
  have hxne : x ≠ 0 := by omega
  have hsne : s ≠ 0 := by
    rintro rfl
    simp at hs
    omega
  -- every exponent of `x` is even
  have hfac : ∀ p, x.factorization p = 2 * s.factorization p := by
    intro p
    rw [hs, Nat.factorization_mul hsne hsne]
    simp [two_mul]
  -- `sigma` of `x` as a product over the primes of `x`
  have hprod : sigma 1 x = ∏ p ∈ x.primeFactors, sigma 1 (p ^ (x.factorization p)) := by
    rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hxne]
    rw [Finsupp.prod, Nat.support_factorization]
  have hxprod : x = ∏ p ∈ x.primeFactors, p ^ (x.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hxne]
    rw [Finsupp.prod, Nat.support_factorization]
  -- the half exponents are positive on the primes of `x`
  have hepos : ∀ p ∈ x.primeFactors, 1 ≤ s.factorization p := by
    intro p hp
    obtain ⟨hpP, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    have := hpP.factorization_pos_of_dvd hxne hpd
    rw [hfac p] at this
    omega
  -- `m` is even
  have hmeven : Even m := by
    have htne : t ≠ 0 := by
      rintro rfl
      simp at ht
      rw [ht] at hqm
      exact absurd hqm (pow_ne_zero _ (by omega))
    have h := congrArg (fun n => n.factorization q) (hqm.trans ht)
    simp only [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul htne htne, Finsupp.add_apply] at h
    exact ⟨t.factorization q, h⟩
  -- each factor is a positive power of `q`
  have hfactor : ∀ p ∈ x.primeFactors,
      ∃ a, 1 ≤ a ∧ sigma 1 (p ^ (2 * s.factorization p)) = q ^ a := by
    intro p hp
    have hpP := (Nat.mem_primeFactors.mp hp).1
    have hdvd : sigma 1 (p ^ (x.factorization p)) ∣ q ^ m := by
      rw [hqm, hprod]
      exact Finset.dvd_prod_of_mem _ hp
    rw [hfac p] at hdvd
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hq).1 hdvd
    refine ⟨a, ?_, ha⟩
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at ha
    have := one_add_le_sigma hpP (show 1 ≤ 2 * s.factorization p by
      have := hepos p hp
      omega)
    have := hpP.two_le
    omega
  -- claim A: each factor is `q`, or it is `sigma(3^4) = 11^2`
  have hA : ∀ p ∈ x.primeFactors, sigma 1 (p ^ (2 * s.factorization p)) = q ∨
      (p = 3 ∧ s.factorization p = 2 ∧ q = 11) := by
    intro p hp
    have hpP := (Nat.mem_primeFactors.mp hp).1
    have he := hepos p hp
    obtain ⟨a, ha1, ha⟩ := hfactor p hp
    rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · left
      rw [ha, show a = 1 by omega, pow_one]
    · right
      rcases Nat.even_or_odd a with ⟨b, hb⟩ | hodd
      · have hb1 : 1 ≤ b := by omega
        have hsq : sigma 1 (p ^ (2 * s.factorization p)) = q ^ (2 * b) := by
          rw [ha, hb, two_mul]
        obtain ⟨hp3, he2⟩ := h3 p q (s.factorization p) b hpP hq he hb1 hsq
        refine ⟨hp3, he2, ?_⟩
        rw [he2, hp3, sigma_81] at ha
        exact eq_of_pow_eq_121 hq ha1 ha.symm
      · exact absurd ha (h1 p q (s.factorization p) a hpP hq he
          (h4 p q (s.factorization p) a hpP hq he ha)
          (by obtain ⟨c, hc⟩ := hodd; omega) hodd)
  by_cases hB : ∃ p ∈ x.primeFactors, sigma 1 (p ^ (2 * s.factorization p)) ≠ q
  · -- some factor is `11^2`: then `x = 81`
    obtain ⟨p, hp, hpne⟩ := hB
    obtain ⟨hp3, he2, hq11⟩ := (hA p hp).resolve_left hpne
    subst hp3
    have hS : x.primeFactors = {3} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hp, ?_⟩
      intro r hr
      rcases hA r hr with h | ⟨hr3, -, -⟩
      · rw [hq11] at h
        exact absurd h (sigma_sq_ne_eleven (Nat.mem_primeFactors.mp hr).1 (hepos r hr))
      · exact hr3
    left
    rw [hxprod, hS, Finset.prod_singleton, hfac, he2]
    norm_num
  · -- every factor is `q`: then `x = 400`
    push Not at hB
    have hcard : (x.primeFactors).card = m := by
      have hpow : sigma 1 x = q ^ (x.primeFactors).card := by
        rw [hprod, ← Finset.prod_const]
        refine Finset.prod_congr rfl ?_
        intro p hp
        rw [hfac p]
        exact hB p hp
      exact Nat.pow_right_injective hq2 (hpow.symm.trans hqm.symm)
    have hcard2 : 1 < (x.primeFactors).card := by
      obtain ⟨c, hc⟩ := hmeven
      omega
    obtain ⟨p, hp, r, hr, hpr⟩ := Finset.one_lt_card.mp hcard2
    -- the pair lemma from H2
    have hpair : ∀ u ∈ x.primeFactors, ∀ v ∈ x.primeFactors, u < v →
        u = 2 ∧ s.factorization u = 2 ∧ v = 5 ∧ s.factorization v = 1 := by
      intro u hu v hv huv
      have hu1 : sigma 1 (u ^ (2 * s.factorization u)) = q ^ 1 := by rw [pow_one]; exact hB u hu
      have hv1 : sigma 1 (v ^ (2 * s.factorization v)) = q ^ 1 := by rw [pow_one]; exact hB v hv
      exact h2 u v (s.factorization u) (s.factorization v) q (Nat.mem_primeFactors.mp hu).1
        (Nat.mem_primeFactors.mp hv).1 hq huv (hepos u hu) (hepos v hv)
        (h4 u q _ 1 (Nat.mem_primeFactors.mp hu).1 hq (hepos u hu) hu1)
        (h4 v q _ 1 (Nat.mem_primeFactors.mp hv).1 hq (hepos v hv) hv1) (hB u hu) (hB v hv)
    have h25 : 2 ∈ x.primeFactors ∧ 5 ∈ x.primeFactors ∧ s.factorization 2 = 2 ∧
        s.factorization 5 = 1 := by
      rcases Nat.lt_or_gt_of_ne hpr with hlt | hlt
      · obtain ⟨rfl, h1', rfl, h2'⟩ := hpair p hp r hr hlt
        exact ⟨hp, hr, h1', h2'⟩
      · obtain ⟨rfl, h1', rfl, h2'⟩ := hpair r hr p hp hlt
        exact ⟨hr, hp, h1', h2'⟩
    obtain ⟨h2m, h5m, he2, he5⟩ := h25
    have hS : x.primeFactors = {2, 5} := by
      apply Finset.Subset.antisymm
      · intro u hu
        have hu2 : 2 ≤ u := (Nat.mem_primeFactors.mp hu).1.two_le
        rcases Nat.lt_or_ge 2 u with h2u | h2u
        · obtain ⟨-, -, rfl, -⟩ := hpair 2 h2m u hu h2u
          simp
        · have : u = 2 := by omega
          simp [this]
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact h2m
        · exact h5m
    right
    rw [hxprod, hS, Finset.prod_pair (by norm_num), hfac, hfac, he2, he5]
    norm_num

end OMA.R_oeis_a008848_R1_H2_R1
