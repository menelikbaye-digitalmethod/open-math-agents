import OMAReductions.R_oeis_a228947_R1_H3_R1

-- Reduction oeis-a228947.R1.H3.R1.H1.R1 of step oeis-a228947.R1.H3.R1.H1
-- Credit: @yavarb

/-!
# A228947, step R1.H3.R1.H1 (3 ∣ m): the primes ≡ 1 (mod 3) with exponent ≡ 1 (mod 3)

The step asks that `σ(m^2) ≠ m^2 + φ(m^2)` for odd `m` with at least four prime factors, `3 ∣ m`, and a prime
factor `≡ 1 (mod 3)`. Let `F` be the set of prime factors `p ≡ 1 (mod 3)` with `v_p(m) ≡ 1 (mod 3)`. Proved below:
* `AuxW7.rhs_nine_dvd`: the right side `m^2 + m φ(m)` is divisible by `9` (`9 ∣ m^2`, and `3 ∣ m`, `3 ∣ φ(m)`);
* `AuxW4.sigma_sq_mod_three_pow`: if `F` is empty, `σ(m^2) ≡ 2^c ≢ 0 (mod 3)`, so the equation fails;
* `AuxW8.sigma_sq_split`, `AuxW9.ordCompl_facts`, `AuxW6.geom_one_mod_nine`: if `F = {p}` with `e = v_p(m)`, then
  `σ(m^2) = σ(p^(2e)) σ(r^2)` with `σ(p^(2e)) ≡ 2e + 1 (mod 9)` (as `3 ∣ 2e + 1`) and `3 ∤ σ(r^2)`, so
  `9 ∣ σ(m^2)` forces `9 ∣ 2e + 1`, that is `e ≡ 4 (mod 9)`.
What is left:
* `H1`: `F` has at least two elements;
* `H2`: `F = {p}` and `v_p(m) ≡ 4 (mod 9)`.
Lemmas written by Qwen 3.8 Flash workers, orchestrated by Claude Code (claude-opus-5-5).
-/

namespace OMA.R_oeis_a228947_R1_H3_R1_H1_R1

def H1 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → 3 ∣ m →
    2 ≤ (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1)).card →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → 3 ∣ m →
    (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1)).card = 1 →
    (∃ p ∈ m.primeFactors, p % 3 = 1 ∧ m.factorization p % 9 = 4) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

namespace AuxW4
open ArithmeticFunction

lemma two_pow_mod_three (k : ℕ) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h1 h2 h2 <;> omega

/-- `1 + p + ⋯ + p^(2k) ≡ 1 (mod 3)` when `p ≡ 0` or `p ≡ 2 (mod 3)`. -/
lemma geom_even_mod_three {p : ℕ} (hp : p % 3 = 0 ∨ p % 3 = 2) (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i) % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
    rcases hp with hp | hp
    · have h1 : p ^ (2 * k + 1) % 3 = 0 := by
        rw [Nat.pow_mod, hp]
        simp
      have h2' : p ^ (2 * k + 2) % 3 = 0 := by
        rw [Nat.pow_mod, hp]
        simp
      omega
    · have h1 : p ^ (2 * k + 1) % 3 = 2 := by
        rw [Nat.pow_mod, hp, two_pow_mod_three, if_neg (by omega)]
      have h2' : p ^ (2 * k + 2) % 3 = 1 := by
        rw [Nat.pow_mod, hp, two_pow_mod_three, if_pos (by omega)]
      omega

/-- `1 + p + ⋯ + p^(n-1) ≡ n (mod 3)` when `p ≡ 1 (mod 3)`. -/
lemma geom_one_mod_three {p : ℕ} (hp : p % 3 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 3 = n % 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [Nat.one_pow]
    omega

lemma sigma_sq_mod_three_pow (m : ℕ) (hm : m ≠ 0)
    (h : ∀ p ∈ m.primeFactors, p % 3 = 1 → m.factorization p % 3 ≠ 1) :
    ArithmeticFunction.sigma 1 (m ^ 2) % 3 =
      2 ^ (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 2)).card % 3 := by
  classical
  have h2 : (2 : ℕ) ≠ 0 := by omega
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hex : ∀ p ∈ m.primeFactors, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p hp
    rw [Nat.factorization_pow]
    simp
  have hfac : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun p hp => congr_arg (sigma 1) ?_)
    rw [hex p hp]
  have key : ∀ p ∈ m.primeFactors,
      sigma 1 (p ^ (2 * m.factorization p)) % 3 =
        if p % 3 = 1 ∧ m.factorization p % 3 = 2 then 2 else 1 := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have ht : m.factorization p % 3 = 0 ∨ m.factorization p % 3 = 1 ∨
        m.factorization p % 3 = 2 := by omega
    rw [sigma_one_apply_prime_pow hp']
    by_cases h1 : p % 3 = 1
    · rcases ht with ht | ht | ht
      · have hif : (if p % 3 = 1 ∧ m.factorization p % 3 = 2 then (2 : ℕ) else 1) = 1 := by
          rw [if_neg (by intro hh; omega)]
        rw [geom_one_mod_three h1, hif]
        omega
      · exact absurd ht (h p hp h1)
      · have hif : (if p % 3 = 1 ∧ m.factorization p % 3 = 2 then (2 : ℕ) else 1) = 2 :=
          if_pos ⟨h1, ht⟩
        rw [geom_one_mod_three h1, hif]
        omega
    · have hpm : p % 3 = 0 ∨ p % 3 = 2 := by
        have := Nat.mod_lt p (by omega : 0 < 3)
        omega
      rcases ht with ht | ht | ht <;>
        { have hif : (if p % 3 = 1 ∧ m.factorization p % 3 = 2 then (2 : ℕ) else 1) = 1 := by
            rw [if_neg (by intro hh; exact h1 hh.1)]
          rw [geom_even_mod_three hpm, hif] }
  have hprod : (∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) % 3) =
      2 ^ (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 2)).card := by
    rw [Finset.prod_congr rfl (fun p hp => key p hp)]
    rw [Finset.prod_ite, Finset.prod_const]
    simp
  rw [hfac, Finset.prod_nat_mod, hprod]
end AuxW4

namespace AuxW6
/-- For `p ≡ 1 (mod 3)`, `1 + p + ⋯ + p^(3k-1) ≡ 3k (mod 9)`. -/
lemma geom_one_mod_nine {p : ℕ} (hp : p % 3 = 1) (k : ℕ) :
    (∑ i ∈ Finset.range (3 * k), p ^ i) % 9 = (3 * k) % 9 := by
  have hp9 : p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by
    have hlt : p % 9 < 9 := Nat.mod_lt p (by decide)
    have h : p % 9 % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd p (by decide : (3 : ℕ) ∣ 9)]
      exact hp
    omega
  have hsum3 : (1 + p + p ^ 2) % 9 = 3 := by
    rw [Nat.add_mod (1 + p) (p ^ 2) 9, Nat.add_mod 1 p 9, Nat.pow_mod p 2 9]
    rcases hp9 with h | h | h
    · rw [h]
    · rw [h]
    · rw [h]
  have hmul3 : ∀ n : ℕ, (p ^ n * (1 + p + p ^ 2)) % 9 = 3 := by
    intro n
    have ha : (p ^ n * (1 + p + p ^ 2)) % 9 = (p ^ n % 9 * ((1 + p + p ^ 2) % 9)) % 9 :=
      Nat.mul_mod _ _ _
    have hb : p ^ n % 3 = 1 := by
      rw [Nat.pow_mod, hp]
      simp
    have hc : p ^ n % 9 % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd (p ^ n) (by decide : (3 : ℕ) ∣ 9), hb]
    rw [ha, hsum3]
    have hlt : p ^ n % 9 < 9 := Nat.mod_lt _ (by decide)
    omega
  induction k with
  | zero => simp
  | succ k ih =>
    have hS : (∑ i ∈ Finset.range (3 * (k + 1)), p ^ i)
        = (∑ i ∈ Finset.range (3 * k), p ^ i) + (p ^ (3 * k) + p ^ (3 * k + 1)
          + p ^ (3 * k + 2)) := by
      rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    have h3 : (p ^ (3 * k) + p ^ (3 * k + 1) + p ^ (3 * k + 2)) % 9 = 3 := by
      have hf : p ^ (3 * k) + p ^ (3 * k + 1) + p ^ (3 * k + 2)
          = p ^ (3 * k) * (1 + p + p ^ 2) := by
        rw [show p ^ (3 * k + 1) = p ^ (3 * k) * p by rw [pow_add, pow_one],
          show p ^ (3 * k + 2) = p ^ (3 * k) * p ^ 2 by rw [pow_add]]
        ring
      rw [hf]
      exact hmul3 (3 * k)
    rw [hS, Nat.add_mod, ih, h3]
    omega
end AuxW6

namespace AuxW7
open ArithmeticFunction

/-- `φ(m^2) = m φ(m)`. -/
lemma totient_sq (m : ℕ) : Nat.totient (m ^ 2) = m * Nat.totient m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    simp
  have key := Nat.totient_gcd_mul_totient_mul m m
  rw [Nat.gcd_self] at key
  have hpos : 0 < Nat.totient m := Nat.totient_pos.2 h
  rw [sq]
  have : Nat.totient m * Nat.totient (m * m) = Nat.totient m * (m * Nat.totient m) := by
    rw [key]
    ring
  exact Nat.eq_of_mul_eq_mul_left hpos this

lemma rhs_nine_dvd {m : ℕ} (h3 : 3 ∣ m) (hex : ∃ p ∈ m.primeFactors, p % 3 = 1) :
    9 ∣ m ^ 2 + Nat.totient (m ^ 2) := by
  obtain ⟨p, hp, hp1⟩ := hex
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hphi : 3 ∣ Nat.totient p := by
    rw [Nat.totient_prime hp']
    have : p % 3 = 1 := hp1
    have h : p - 1 = 3 * (p / 3) := by
      have := Nat.div_add_mod p 3
      omega
    rw [h]
    exact ⟨p / 3, rfl⟩
  have hphim : 3 ∣ Nat.totient m := Nat.dvd_trans hphi (Nat.totient_dvd_of_dvd hpdm)
  have h9m2 : 9 ∣ m ^ 2 := by
    have h9 : (9 : ℕ) = 3 * 3 := by decide
    have hm2 : m ^ 2 = m * m := by ring
    rw [hm2, h9]
    exact mul_dvd_mul h3 h3
  have h9phi : 9 ∣ Nat.totient (m ^ 2) := by
    rw [totient_sq, show (9 : ℕ) = 3 * 3 from by decide]
    exact mul_dvd_mul h3 hphim
  exact dvd_add h9m2 h9phi
end AuxW7

namespace AuxW8
open ArithmeticFunction Nat

lemma sigma_sq_split {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    ArithmeticFunction.sigma 1 (m ^ 2) = ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p)) *
      ArithmeticFunction.sigma 1 ((m / p ^ m.factorization p) ^ 2) := by
  let e := m.factorization p
  let r := m / p ^ e
  have hdecomp : p ^ e * r = m := ordProj_mul_ordCompl_eq_self m p
  have hcr : Nat.Coprime (p ^ e) r := by
    have := Nat.coprime_ordCompl hp hm
    simpa [e, r] using Nat.Coprime.pow_left e this
  have hcr2 : Nat.Coprime (p ^ (2 * e)) (r ^ 2) := by
    rw [mul_comm, pow_mul]
    exact Nat.Coprime.pow 2 2 hcr
  have hsq : m ^ 2 = p ^ (2 * e) * r ^ 2 := by
    rw [← hdecomp, mul_pow, ← pow_mul, mul_comm e 2]
  rw [hsq, isMultiplicative_sigma.map_mul_of_coprime hcr2]
end AuxW8

namespace AuxW9
open Nat

lemma ordCompl_facts {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    m / p ^ m.factorization p ≠ 0 ∧ ∀ q ∈ (m / p ^ m.factorization p).primeFactors,
      q ∈ m.primeFactors ∧ q ≠ p ∧ (m / p ^ m.factorization p).factorization q = m.factorization q := by
  classical
  have hr0 : m / p ^ m.factorization p ≠ 0 := by
    have := Nat.ordCompl_pos p hm
    omega
  refine ⟨hr0, fun q hq => ?_⟩
  have hqr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hdvr : q ∣ m / p ^ m.factorization p := Nat.dvd_of_mem_primeFactors hq
  have hdvm : q ∣ m := dvd_trans hdvr (Nat.ordCompl_dvd m p)
  have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqr, hdvm, hm⟩
  have hqp : q ≠ p := by
    intro h
    rw [h] at hdvr
    exact Nat.not_dvd_ordCompl hp hm hdvr
  have hexp : (m / p ^ m.factorization p).factorization q = m.factorization q := by
    rw [Nat.factorization_ordCompl]
    exact Finsupp.erase_ne hqp
  exact ⟨hqm, hqp, hexp⟩
end AuxW9

theorem main_of_lemmas1
    (two_pow_mod_three : ∀ k : ℕ, 2 ^ k % 3 = if k % 2 = 0 then 1 else 2)
    (geom_one_mod_nine : ∀ {p : ℕ}, p % 3 = 1 → ∀ k : ℕ,
      (∑ i ∈ Finset.range (3 * k), p ^ i) % 9 = (3 * k) % 9)
    (rhs_nine_dvd : ∀ {m : ℕ}, 3 ∣ m → (∃ p ∈ m.primeFactors, p % 3 = 1) →
      9 ∣ m ^ 2 + Nat.totient (m ^ 2))
    (sigma_sq_mod_three_pow : ∀ m : ℕ, m ≠ 0 →
      (∀ p ∈ m.primeFactors, p % 3 = 1 → m.factorization p % 3 ≠ 1) →
      ArithmeticFunction.sigma 1 (m ^ 2) % 3 =
        2 ^ (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 2)).card % 3)
    (sigma_sq_split : ∀ {m p : ℕ}, p.Prime → m ≠ 0 →
      ArithmeticFunction.sigma 1 (m ^ 2) = ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p)) *
        ArithmeticFunction.sigma 1 ((m / p ^ m.factorization p) ^ 2))
    (ordCompl_facts : ∀ {m p : ℕ}, p.Prime → m ≠ 0 →
      m / p ^ m.factorization p ≠ 0 ∧ ∀ q ∈ (m / p ^ m.factorization p).primeFactors,
        q ∈ m.primeFactors ∧ q ≠ p ∧ (m / p ^ m.factorization p).factorization q = m.factorization q) :
    H1 → H2 → OMA.R_oeis_a228947_R1_H3_R1.H1 := by
  intro t1 t2 m hodd hcard h3 hex
  intro heq
  have hm : m ≠ 0 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have h9 : 9 ∣ ArithmeticFunction.sigma 1 (m ^ 2) := by
    have := rhs_nine_dvd h3 hex
    rwa [← heq] at this
  have hsig3 : ArithmeticFunction.sigma 1 (m ^ 2) % 3 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_trans (by decide : (3 : ℕ) ∣ 9) h9
  by_cases hF0 : (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1)).card = 0
  · -- Case F empty: sigma ≡ 2^k mod 3, never 0.
    have hFe : m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1) = ∅ :=
      Finset.card_eq_zero.mp hF0
    have hcond : ∀ p ∈ m.primeFactors, p % 3 = 1 → m.factorization p % 3 ≠ 1 := by
      intro p hp hp1 h2
      have hmem : p ∈ m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1) :=
        Finset.mem_filter.mpr ⟨hp, hp1, h2⟩
      rw [hFe] at hmem
      exact absurd hmem (Finset.notMem_empty p)
    have hne : ArithmeticFunction.sigma 1 (m ^ 2) % 3 ≠ 0 := by
      have h := sigma_sq_mod_three_pow m hm hcond
      rw [two_pow_mod_three] at h
      split_ifs at h <;> omega
    exact hne hsig3
  · by_cases hF1 : (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1)).card = 1
    · -- Case F = {p}
      obtain ⟨p, hpF⟩ : ∃ p, m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1) = {p} :=
        Finset.card_eq_one.mp hF1
      have hpF' : p ∈ m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1) := by
        rw [hpF]
        simp
      obtain ⟨hpM, hp1, hp2⟩ := Finset.mem_filter.mp hpF'
      by_cases hpe : m.factorization p % 9 = 4
      · refine t2 m hodd hcard h3 hF1 ⟨p, hpM, hp1, hpe⟩ heq
      · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpM
        have h3e : 3 ∣ 2 * m.factorization p + 1 := by
          have h5 : m.factorization p % 3 = 1 := hp2
          omega
        obtain ⟨kk, hkk⟩ : ∃ kk, 2 * m.factorization p + 1 = 3 * kk := h3e
        obtain ⟨hr_ne, hqr⟩ := ordCompl_facts hpr hm
        have hcond_r : ∀ q ∈ (m / p ^ m.factorization p).primeFactors,
            q % 3 = 1 → (m / p ^ m.factorization p).factorization q % 3 ≠ 1 := by
          intro q hq hq1 hq2
          obtain ⟨hqM, hqne, hqeq⟩ := hqr q hq
          have hmem : q ∈ m.primeFactors.filter (fun q => q % 3 = 1 ∧ m.factorization q % 3 = 1) :=
            Finset.mem_filter.mpr ⟨hqM, hq1, by rw [← hqeq]; exact hq2⟩
          rw [hpF] at hmem
          simp at hmem
          exact hqne hmem
        have hB3 : ArithmeticFunction.sigma 1 ((m / p ^ m.factorization p) ^ 2) % 3 ≠ 0 := by
          have h := sigma_sq_mod_three_pow (m / p ^ m.factorization p) hr_ne hcond_r
          rw [two_pow_mod_three] at h
          split_ifs at h <;> omega
        have hAm : ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p)) % 9 =
            (2 * m.factorization p + 1) % 9 := by
          rw [ArithmeticFunction.sigma_one_apply_prime_pow hpr, hkk, geom_one_mod_nine hp1 kk]
        have hA3 : 3 ∣ ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p)) := by
          rw [Nat.dvd_iff_mod_eq_zero]
          have h6 : (ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p))) % 3 =
              ((2 * m.factorization p + 1) % 9) % 3 := by
            rw [← Nat.mod_mod_of_dvd _ (by decide : (3 : ℕ) ∣ 9), hAm]
          rw [h6]
          have h5 : m.factorization p % 3 = 1 := hp2
          omega
        have hA9 : ¬ 9 ∣ ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p)) := by
          intro h
          rw [Nat.dvd_iff_mod_eq_zero] at h
          rw [hAm] at h
          have hd : 9 ∣ 2 * m.factorization p + 1 := Nat.dvd_of_mod_eq_zero h
          have h7 : m.factorization p % 9 = 4 := by omega
          exact hpe h7
        have hAB9 : ¬ 9 ∣ ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p)) *
            ArithmeticFunction.sigma 1 ((m / p ^ m.factorization p) ^ 2) := by
          intro h
          obtain ⟨a, ha⟩ : ∃ a, ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p)) = 3 * a := hA3
          rw [ha] at h
          obtain ⟨t, ht⟩ : ∃ t, 3 * a * ArithmeticFunction.sigma 1
              ((m / p ^ m.factorization p) ^ 2) = 9 * t := h
          have hcanc : a * ArithmeticFunction.sigma 1 ((m / p ^ m.factorization p) ^ 2) = 3 * t := by
            have h1 : 3 * (a * ArithmeticFunction.sigma 1
                ((m / p ^ m.factorization p) ^ 2)) = 3 * (3 * t) := by
              rw [← Nat.mul_assoc, ht]
              ring
            exact Nat.eq_of_mul_eq_mul_left (by decide : (0 : ℕ) < 3) h1
          have h3ab : 3 ∣ a * ArithmeticFunction.sigma 1 ((m / p ^ m.factorization p) ^ 2) :=
            ⟨t, hcanc⟩
          have h3a : ¬ 3 ∣ a := by
            intro ⟨s, hs⟩
            exact hA9 ⟨s, by rw [ha, hs]; ring⟩
          rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3ab with h' | h'
          · exact h3a h'
          · exact hB3 (Nat.dvd_iff_mod_eq_zero.mp h')
        have hsplit : ArithmeticFunction.sigma 1 (m ^ 2) =
            ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p)) *
              ArithmeticFunction.sigma 1 ((m / p ^ m.factorization p) ^ 2) :=
          sigma_sq_split hpr hm
        rw [hsplit] at h9
        exact hAB9 h9
    · -- Case card >= 2: apply t1.
      have hF2 : 2 ≤ (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1)).card := by
        omega
      exact t1 m hodd hcard h3 hF2 heq

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R1.H1 :=
  main_of_lemmas1 OMA.R_oeis_a228947_R1_H3_R1.two_pow_mod_three AuxW6.geom_one_mod_nine AuxW7.rhs_nine_dvd AuxW4.sigma_sq_mod_three_pow AuxW8.sigma_sq_split AuxW9.ordCompl_facts

end OMA.R_oeis_a228947_R1_H3_R1_H1_R1
