import OMAReductions.R_oeis_a228947_R1_H3_R1

-- Reduction oeis-a228947.R1.H3.R1.H2.R1 of step oeis-a228947.R1.H3.R1.H2
-- Credit: @yavarb

/-!
# A228947, step R1.H3.R1.H2 (3 ∤ m): exponents of the primes ≡ 1 (mod 3)

The step asks that `σ(m^2) ≠ m^2 + φ(m^2)` for odd `m` with at least four prime factors, `3 ∤ m`, and a prime
factor `≡ 1 (mod 3)`. Proved below, modulo `3`:
* `AuxW2.rhs_mod_three`: the right side is `≡ 1 (mod 3)`, since `3 ∣ p - 1 ∣ φ(m)` and `m^2 ≡ 1`;
* `AuxW1.three_dvd_sigma_sq`: a prime `p ≡ 1 (mod 3)` with `v_p(m) ≡ 1 (mod 3)` gives `3 ∣ σ(p^(2 v_p(m))) ∣ σ(m^2)`,
  so the equation fails (this covers Iannucci's squarefree case);
* `AuxW4.sigma_sq_mod_three_pow`: otherwise `σ(m^2) ≡ 2^c (mod 3)`, with `c` the number of primes `p ≡ 1 (mod 3)`
  with `v_p(m) ≡ 2 (mod 3)`, so `c` must be even.
What is left:
* `H1`: every prime factor `p ≡ 1 (mod 3)` has `v_p(m) ≡ 0 (mod 3)`;
* `H2`: none has `v_p(m) ≡ 1`, and an even, nonzero number have `v_p(m) ≡ 2 (mod 3)`.
Lemmas written by Qwen 3.8 Flash workers, orchestrated by Claude Code (claude-opus-5-5).
-/

namespace OMA.R_oeis_a228947_R1_H3_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → ¬ 3 ∣ m →
    (∃ p ∈ m.primeFactors, p % 3 = 1) →
    (∀ p ∈ m.primeFactors, p % 3 = 1 → m.factorization p % 3 = 0) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → ¬ 3 ∣ m →
    (∀ p ∈ m.primeFactors, p % 3 = 1 → m.factorization p % 3 ≠ 1) →
    (∃ p ∈ m.primeFactors, p % 3 = 1 ∧ m.factorization p % 3 = 2) →
    Even (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 2)).card →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

namespace AuxW1
open ArithmeticFunction Nat

lemma geom_one_mod_three {p : ℕ} (hp : p % 3 = 1) (n : ℕ) : (∑ i ∈ Finset.range n, p ^ i) % 3 = n % 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [Nat.one_pow]
    omega

lemma three_dvd_sigma_sq {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hp3 : p % 3 = 1)
    (he : m.factorization p % 3 = 1) : 3 ∣ ArithmeticFunction.sigma 1 (m ^ 2) := by
  let e := m.factorization p
  let r := ordCompl[p] m
  have hdecomp : p ^ e * r = m := ordProj_mul_ordCompl_eq_self m p
  have hcr : Nat.Coprime (p ^ e) r := by
    have := Nat.coprime_ordCompl hp hm
    simpa [e, r] using Nat.Coprime.pow_left e this
  have hcr2 : Nat.Coprime (p ^ (2 * e)) (r ^ 2) := by
    rw [mul_comm, pow_mul]
    exact Nat.Coprime.pow 2 2 hcr
  have hsq : m ^ 2 = p ^ (2 * e) * r ^ 2 := by
    rw [← hdecomp, mul_pow, ← pow_mul, mul_comm e 2]
  have hmod : (sigma 1 (p ^ (2 * e))) % 3 = 0 := by
    rw [sigma_one_apply_prime_pow hp, geom_one_mod_three hp3]
    have : (2 * e + 1) % 3 = 0 := by
      have := congrArg (· % 3) he
      omega
    omega
  have hmul : sigma 1 (p ^ (2 * e) * r ^ 2) = sigma 1 (p ^ (2 * e)) * sigma 1 (r ^ 2) :=
    isMultiplicative_sigma.map_mul_of_coprime hcr2
  rw [hsq, hmul]
  exact dvd_mul_of_dvd_left (dvd_of_mod_eq_zero hmod) _
end AuxW1

namespace AuxW2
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

lemma geom_one_mod_three {p : ℕ} (hp : p % 3 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 3 = n % 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [Nat.one_pow]
    omega

lemma rhs_mod_three {m : ℕ} (h3 : ¬ 3 ∣ m) (hex : ∃ p ∈ m.primeFactors, p % 3 = 1) :
    (m ^ 2 + Nat.totient (m ^ 2)) % 3 = 1 := by
  rcases hex with ⟨p, hp, hpm⟩
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨k, rfl⟩ : ∃ k, p = 3 * k + 1 := ⟨p / 3, by omega⟩
  have hphi : 3 ∣ Nat.totient (3 * k + 1) := by
    rw [Nat.totient_prime hp']
    omega
  have hphi_m : 3 ∣ Nat.totient m := Nat.dvd_trans hphi (Nat.totient_dvd_of_dvd hpdm)
  have hphi2 : 3 ∣ Nat.totient (m ^ 2) := by
    rw [totient_sq]
    exact dvd_mul_of_dvd_right hphi_m m
  have hm1 : m % 3 = 1 ∨ m % 3 = 2 := by
    have := Nat.mod_lt m (by omega : 0 < 3)
    have h0 : m % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hm2 : m ^ 2 % 3 = 1 := by
    rcases hm1 with h | h
    · rw [Nat.pow_mod, h]
    · rw [Nat.pow_mod, h]
  rw [Nat.add_mod, hm2, Nat.mod_eq_zero_of_dvd hphi2]
end AuxW2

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

theorem main_of_lemmas
    (two_pow_mod_three : ∀ k : ℕ, 2 ^ k % 3 = if k % 2 = 0 then 1 else 2)
    (three_dvd_sigma_sq : ∀ {m p : ℕ}, m ≠ 0 → p.Prime → p % 3 = 1 → m.factorization p % 3 = 1 →
      3 ∣ ArithmeticFunction.sigma 1 (m ^ 2))
    (rhs_mod_three : ∀ {m : ℕ}, ¬ 3 ∣ m → (∃ p ∈ m.primeFactors, p % 3 = 1) →
      (m ^ 2 + Nat.totient (m ^ 2)) % 3 = 1)
    (sigma_sq_mod_three_pow : ∀ m : ℕ, m ≠ 0 →
      (∀ p ∈ m.primeFactors, p % 3 = 1 → m.factorization p % 3 ≠ 1) →
      ArithmeticFunction.sigma 1 (m ^ 2) % 3 =
        2 ^ (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 2)).card % 3) :
    H1 → H2 → OMA.R_oeis_a228947_R1_H3_R1.H2 := by
  intro h1 h2
  intro m hodd hcard h3 hex
  intro heq
  have hm : m ≠ 0 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  -- Case split: is there a prime ≡ 1 [MOD 3] with exponent ≡ 1 [MOD 3]?
  by_cases hA : ∃ p ∈ m.primeFactors, p % 3 = 1 ∧ m.factorization p % 3 = 1
  · -- Case A: 3 divides sigma, but sigma = m^2 + phi(m^2) ≡ 1 [MOD 3].
    obtain ⟨p, hp, hp1, hp2⟩ := hA
    have hdvd : 3 ∣ ArithmeticFunction.sigma 1 (m ^ 2) :=
      three_dvd_sigma_sq hm (Nat.prime_of_mem_primeFactors hp) hp1 hp2
    rw [Nat.dvd_iff_mod_eq_zero] at hdvd
    have hrhs : (m ^ 2 + Nat.totient (m ^ 2)) % 3 = 1 := rhs_mod_three h3 ⟨p, hp, hp1⟩
    rw [← heq] at hrhs
    omega
  · push Not at hA
    -- Case split: is there a prime ≡ 1 [MOD 3] with exponent ≡ 2 [MOD 3]?
    by_cases hB : ∃ p ∈ m.primeFactors, p % 3 = 1 ∧ m.factorization p % 3 = 2
    · -- Case B: the count c of such primes is forced even, since sigma ≡ 1 [MOD 3].
      obtain ⟨p, hp, hp1, hp2⟩ := hB
      let c := (m.primeFactors.filter (fun q => q % 3 = 1 ∧ m.factorization q % 3 = 2)).card
      have hpow : (1 : ℕ) = 2 ^ c % 3 := by
        have hsig : ArithmeticFunction.sigma 1 (m ^ 2) % 3 = 2 ^ c % 3 :=
          sigma_sq_mod_three_pow m hm hA
        have hrhs : (m ^ 2 + Nat.totient (m ^ 2)) % 3 = 1 := rhs_mod_three h3 ⟨p, hp, hp1⟩
        rw [heq, hrhs] at hsig
        exact hsig
      have hc2 : c % 2 = 0 := by
        by_contra hc0
        have ht := two_pow_mod_three c
        rw [if_neg hc0] at ht
        exact absurd (hpow.trans ht) (by decide)
      refine h2 m hodd hcard h3 hA ⟨p, hp, hp1, hp2⟩ ?_ heq
      exact Nat.even_iff.mpr hc2
    · -- Case C: all exponents of primes ≡ 1 [MOD 3] are ≡ 0 [MOD 3].
      have h0 : ∀ p ∈ m.primeFactors, p % 3 = 1 → m.factorization p % 3 = 0 := by
        intro p hp hp1
        have hne := hA p hp hp1
        have hne2 : m.factorization p % 3 ≠ 2 := by
          intro h2p
          exact hB ⟨p, hp, hp1, h2p⟩
        have hlt : m.factorization p % 3 < 3 := Nat.mod_lt _ (by decide)
        omega
      exact h1 m hodd hcard h3 hex h0 heq

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R1.H2 :=
  main_of_lemmas OMA.R_oeis_a228947_R1_H3_R1.two_pow_mod_three AuxW1.three_dvd_sigma_sq AuxW2.rhs_mod_three AuxW4.sigma_sq_mod_three_pow

end OMA.R_oeis_a228947_R1_H3_R1_H2_R1
