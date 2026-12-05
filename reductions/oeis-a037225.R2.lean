import OMAStatements.S_oeis_a037225

/-!
# Reduction oeis-a037225.R2 of A037225: `a(n) = phi(2n + 1)`

The entry records two conjectures of Alain Rocchelli:

* if `2n + 1` is composite then `phi(2n + 1)` does not divide `2n`;
* `phi(2n + 1) != n` for every `n`.

The first one is exactly Lehmer's totient problem (`phi(m) | m - 1` for a
composite odd `m`); the second one asks for `2 * phi(m) = m - 1` with
`m = 2n + 1`, a Lehmer-type equation that is still open.

This reduction separates the two conjectures and narrows the equality one.
The first hypothesis is the divisibility conjecture.  The second one is the
equality conjecture restricted to squarefree `m = 2n + 1` with `m` not `3 (mod 4)`
(i.e. `m = 1 (mod 4)`, since `m` is odd) and **at least three distinct prime
factors**.

The new proved part is the complement of that restriction: if `m` is
squarefree with at most two distinct prime factors then `2 * phi(m) != m - 1`
(and hence `phi(m) != (m - 1)/2 = n`).  With one prime factor `m = p` this
would read `2(p - 1) = p - 1`, forcing `p = 1`.  With two prime factors
`m = p * q` (`p != q` primes) it would read `2(p - 1)(q - 1) = p q - 1`,
which is equivalent to `(p - 2)(q - 2) = 1`, forcing `p = q = 3`.

The remaining open core is: squarefree `m = 2n + 1` with `m = 1 (mod 4)` and at
least three distinct prime factors (in fact a prime-factor count argument
shows that `3 | m` is impossible for any solution, and that any solution with
`3` not dividing `m` needs at least seven distinct prime factors; that
counting argument is not formalised here).
-/

namespace OMA.R_oeis_a037225_R2


/-- A prime whose square divides `m` divides `phi(m)`. -/
lemma prime_dvd_totient_of_sq_dvd {p m : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ m) :
    p ∣ m.totient := by
  have hdvd : (p ^ 2).totient ∣ m.totient := Nat.totient_dvd_of_dvd h
  have hpφ : p ∣ (p ^ 2).totient := by
    have hh := Nat.totient_prime_pow_succ hp 1
    have hp2 : p ^ (1 + 1) = p ^ 2 := by norm_num
    rw [hp2] at hh
    rw [hh]
    simpa using dvd_mul_right p (p - 1)
  exact hpφ.trans hdvd

/-- A divisor of both `2n + 1` and `2n` divides `1`. -/
lemma dvd_one_of_dvd_succ {p n : ℕ} (hpm : p ∣ 2 * n + 1) (hp2n : p ∣ 2 * n) :
    p ∣ 1 := by
  have h := Nat.dvd_sub hpm hp2n
  have h1 : 2 * n + 1 - 2 * n = 1 := by omega
  rwa [h1] at h

/-- `H1`: the divisibility conjecture: for composite `2n + 1` the totient does
not divide `2n`.  (Lehmer's totient problem.) -/
def H1 : Prop :=
  ∀ n : ℕ, (∃ d : ℕ, d ∣ 2 * n + 1 ∧ 1 < d ∧ d < 2 * n + 1) →
    ¬ (2 * n + 1).totient ∣ 2 * n

/-- `H2`: the equality conjecture in the remaining case: `m = 2n + 1` is
squarefree, `m ≡ 1 (mod 4)`, and `m` has at least three distinct prime
factors. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree (2 * n + 1) → (2 * n + 1) % 4 ≠ 3 →
    3 ≤ (2 * n + 1).primeFactors.card → (2 * n + 1).totient ≠ n

/-- Euler's product formula for the totient, when `m` is squarefree. -/
lemma totient_eq_prod_of_squarefree {m : ℕ} (hm : Squarefree m) :
    m.totient = ∏ p ∈ m.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hm,
    Nat.div_self (Nat.pos_of_ne_zero hm.ne_zero), one_mul]

/-- Squarefree `m` with at most two distinct prime factors satisfies
`2 * phi(m) ≠ m - 1`. -/
lemma two_mul_totient_ne_sub_one_of_card_le_two {m : ℕ} (hm : Squarefree m)
    (hm1 : 1 < m) (hcard : m.primeFactors.card ≤ 2) : 2 * m.totient ≠ m - 1 := by
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hm
  rcases Nat.eq_zero_or_pos m.primeFactors.card with h0 | hpos
  · -- no prime factors: m = 1
    have h : m.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    rw [← hprod, h] at hm1
    simp at hm1
  · have hcases : m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by omega
    rcases hcases with hc | hc
    · -- exactly one prime factor: m = p
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      have hpmem : p ∈ m.primeFactors := by rw [hp]; simp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
      have hm_eq : m = p := by rw [← hprod, hp]; simp
      rw [hm_eq, Nat.totient_prime hpp]
      intro heq
      have := hpp.two_le
      omega
    · -- exactly two prime factors: m = p * q
      obtain ⟨p, q, hpq, hp⟩ := Finset.card_eq_two.mp hc
      have hpmem : p ∈ m.primeFactors := by rw [hp]; simp
      have hqmem : q ∈ m.primeFactors := by rw [hp]; simp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
      have hqq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
      have hm_eq : m = p * q := by rw [← hprod, hp]; exact Finset.prod_pair hpq
      have ht : m.totient = (p - 1) * (q - 1) := by
        rw [totient_eq_prod_of_squarefree hm, hp]
        exact Finset.prod_pair hpq
      rw [ht, hm_eq]
      intro heq
      have hp2 : 2 ≤ p := hpp.two_le
      have hq2 : 2 ≤ q := hqq.two_le
      rcases hpp.eq_two_or_odd with hp2' | hpodd
      · subst hp2'
        omega
      rcases hqq.eq_two_or_odd with hq2' | hqodd
      · subst hq2'
        omega
      -- both primes are odd, so p, q ≥ 3 and p ≠ q
      have hp3 : 3 ≤ p := by omega
      have hq3 : 3 ≤ q := by omega
      have hcast : (2 : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) - 1) = (p : ℤ) * (q : ℤ) - 1 := by
        have h := heq
        have h1 : 1 ≤ p := by omega
        have h2 : 1 ≤ q := by omega
        have hpq1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hpp.ne_zero hqq.ne_zero)
        zify [h1, h2, hpq1] at h
        simpa only [mul_assoc] using h
      have hfac : ((p : ℤ) - 2) * ((q : ℤ) - 2) = 1 := by nlinarith
      have hpz : (3 : ℤ) ≤ p := by exact_mod_cast hp3
      have hqz : (3 : ℤ) ≤ q := by exact_mod_cast hq3
      have hpqz : (p : ℤ) ≠ q := by exact_mod_cast hpq
      rcases lt_or_gt_of_ne hpqz with hlt | hgt
      · have : (4 : ℤ) ≤ q := by omega
        nlinarith [hfac]
      · have : (4 : ℤ) ≤ p := by omega
        nlinarith [hfac]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037225.main := by
  intro h1 h2
  constructor
  · intro n hcomp
    simpa [OMA.S_oeis_a037225.a] using h1 n hcomp
  · intro n
    change (2 * n + 1).totient ≠ n
    by_cases hsq : Squarefree (2 * n + 1)
    · by_cases hmod3 : (2 * n + 1) % 4 = 3
      · -- `phi` is even but `n` is odd here
        intro heq
        have h2m : 2 < 2 * n + 1 := by omega
        have heven := Nat.totient_even h2m
        rw [heq] at heven
        have hd := Nat.div_add_mod (2 * n + 1) 4
        rw [hmod3] at hd
        have hnodd : n = 2 * ((2 * n + 1) / 4) + 1 := by omega
        obtain ⟨c, hc⟩ := heven
        omega
      · by_cases hcard : (2 * n + 1).primeFactors.card ≤ 2
        · rcases n with _ | k
          · simp
          · have hm1 : 1 < 2 * (k + 1) + 1 := by omega
            intro heq
            have htwo : 2 * (2 * (k + 1) + 1).totient = (2 * (k + 1) + 1) - 1 := by
              rw [heq]
              omega
            exact two_mul_totient_ne_sub_one_of_card_le_two hsq hm1 hcard htwo
        · exact h2 n hsq hmod3 (Nat.succ_le_of_lt (not_le.mp hcard))
    · have hnsq : ¬ Squarefree (2 * n + 1) := hsq
      obtain ⟨p, hpp, hsqdvd⟩ : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 * n + 1 := by
        by_contra hc
        apply hnsq
        rw [Nat.squarefree_iff_prime_squarefree]
        intro x hx hdvd
        exact hc ⟨x, hx, by simpa [pow_two] using hdvd⟩
      intro heq
      have hpφ : p ∣ (2 * n + 1).totient := prime_dvd_totient_of_sq_dvd hpp hsqdvd
      rw [heq] at hpφ
      have hp2n : p ∣ 2 * n := by
        have h2 := dvd_mul_of_dvd_right hpφ 2
        simpa [mul_comm] using h2
      have hpm : p ∣ 2 * n + 1 := (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hsqdvd
      exact hpp.not_dvd_one (dvd_one_of_dvd_succ hpm hp2n)

end OMA.R_oeis_a037225_R2
