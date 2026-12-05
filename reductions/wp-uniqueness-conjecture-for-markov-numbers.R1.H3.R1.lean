import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1

-- Reduction wp-uniqueness-conjecture-for-markov-numbers.R1.H3.R1 of step
-- wp-uniqueness-conjecture-for-markov-numbers.R1.H3 (the composite core of the Markov
-- uniqueness conjecture: c not divisible by 4, at least two odd prime factors, all = 1 mod 4).
-- Credit: @7fff-zip

/-!
# Markov uniqueness when `3c - 2` or `3c + 2` is a prime power (Zhang's congruences)

For a normalized Markov triple `(a, b, c)` the Markov equation gives the two exact identities

  `(b - a)^2 + c^2 = a b (3c - 2)`   and   `(a + b)^2 + c^2 = a b (3c + 2)`.

Proved here, with no hypothesis (`unique_of_three_mul_sub_two`): if `c` is odd and `3c - 2` is a
prime power `q^k`, then `c` is the largest entry of only one normalized triple. Proof: for two
triples with differences `d = b - a` and `d' = b' - a'`, `q^k` divides `d^2 + c^2` and
`d'^2 + c^2`, hence `(d - d')(d + d')`. The prime `q` is odd and does not divide `c` (it divides
`3c - 2`), so it cannot divide both `d - d'` and `d + d'`; thus `q^k` divides one of them. As
`0 <= d, d' < c` and `q^k = 3c - 2 > 2c - 2`, this forces `d = d'`. Then `ab = a'b'` from the
first identity, and `a (a + d) = a' (a' + d)` gives `a = a'`, `b = b'`.

The statement is the odd `3c - 2` case of the theorem of Y. Zhang, Congruence and uniqueness of
certain Markoff numbers, Acta Arith. 128 (2007), 295-301 (arXiv:math/0612620), which extends a
result of Baragar. The proof here is self-contained; it was not compared line by line with the
paper.

Left as hypotheses:

* `H1` (Zhang's `3c + 2` case): if `c` is odd and `3c + 2` is a prime power, the triple is
  unique. The same argument with `s = a + b` in place of `d`, using the second identity and the
  bound `a + b <= c` (valid for `c >= 2`). It is proved separately as the step `R1.H3.R1.H1`.
* `H2` (the remaining core): the domain of `R1.H3` without the Markov numbers `c` that are odd
  with `3c - 2` or `3c + 2` a prime power. Among the 199 Markov numbers from `5` to `10^14`, 145
  lie in the domain of `R1.H3`: 20 are settled by this file (the first is `985`,
  `3c - 2 = 2953`), 26 by `H1` (the first is `75025`, `3c + 2 = 225077`), and 99 remain in `H2`
  (the first is `610`). Zhang's paper also treats even `c` with `3c - 2` equal to 4 times, or
  `3c + 2` equal to 8 times, a prime power; 11 of the 99 are of that kind (7 and 4), and they are
  not removed from `H2` here. `H2` is the open Markov uniqueness conjecture (Frobenius 1913)
  restricted to a smaller set of numbers.
-/

namespace OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers (IsNormalizedMarkovTriple)

/-- Zhang (2007), the `3c + 2` case: for odd `c` with `3c + 2` a prime power, the normalized
Markov triple with largest entry `c` is unique. -/
def H1 : Prop :=
  ∀ a b c a' b' : ℕ,
    IsNormalizedMarkovTriple a b c →
    IsNormalizedMarkovTriple a' b' c →
    Odd c → IsPrimePow (3 * c + 2) →
    a = a' ∧ b = b'

/-- The remaining composite core: the domain of `R1.H3` without the odd `c` for which `3c - 2` or
`3c + 2` is a prime power. -/
def H2 : Prop :=
  ∀ a b c a' b' : ℕ,
    IsNormalizedMarkovTriple a b c →
    IsNormalizedMarkovTriple a' b' c →
    c % 4 ≠ 0 → 2 ≤ (c.primeFactors.erase 2).card →
    (∀ p ∈ c.primeFactors, p ≠ 2 → p % 4 = 1) →
    ¬ (Odd c ∧ (IsPrimePow (3 * c - 2) ∨ IsPrimePow (3 * c + 2))) →
    a = a' ∧ b = b'
-- Lemmas proved in this file (no hypothesis is used).

/-- `(b - a)^2 + c^2 = a b (3c - 2)` for a Markov triple. -/
theorem markov_sub_identity {a b c : ℕ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) :
    ((b : ℤ) - a) ^ 2 + (c : ℤ) ^ 2 = (a : ℤ) * b * (3 * c - 2) := by
  have h' : ((a : ℤ)) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (a : ℤ) * b * c := by
    exact_mod_cast h
  linear_combination h'

/-- `(a + b)^2 + c^2 = a b (3c + 2)` for a Markov triple. -/
theorem markov_add_identity {a b c : ℕ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) :
    ((a : ℤ) + b) ^ 2 + (c : ℤ) ^ 2 = (a : ℤ) * b * (3 * c + 2) := by
  have h' : ((a : ℤ)) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (a : ℤ) * b * c := by
    exact_mod_cast h
  linear_combination h'

/-- Square roots of `-c^2` modulo an odd prime power `q^k` with `q` not dividing `c` agree up to
sign: if `q^k` divides `x^2 + c^2` and `y^2 + c^2`, it divides `x - y` or `x + y`. -/
theorem prime_pow_dvd_sub_or_add {q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hk : 0 < k)
    {x y c : ℤ} (hx : (q : ℤ) ^ k ∣ x ^ 2 + c ^ 2) (hy : (q : ℤ) ^ k ∣ y ^ 2 + c ^ 2)
    (hc : ¬ (q : ℤ) ∣ c) : (q : ℤ) ^ k ∣ x - y ∨ (q : ℤ) ^ k ∣ x + y := by
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hprod : (q : ℤ) ^ k ∣ (x - y) * (x + y) := by
    have : (x - y) * (x + y) = (x ^ 2 + c ^ 2) - (y ^ 2 + c ^ 2) := by ring
    rw [this]
    exact dvd_sub hx hy
  have hqx : (q : ℤ) ∣ x ^ 2 + c ^ 2 := (dvd_pow_self (q : ℤ) hk.ne').trans hx
  -- `q` cannot divide both factors
  have hnot : ¬ ((q : ℤ) ∣ x - y ∧ (q : ℤ) ∣ x + y) := by
    rintro ⟨h1, h2⟩
    have h2x : (q : ℤ) ∣ 2 * x := by
      have : 2 * x = (x - y) + (x + y) := by ring
      rw [this]; exact dvd_add h1 h2
    have hqx' : (q : ℤ) ∣ x := by
      rcases hqZ.dvd_or_dvd h2x with h | h
      · exfalso
        have h' : q ∣ 2 := by exact_mod_cast h
        have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h'
        exact hq2 this
      · exact h
    have hc2 : (q : ℤ) ∣ c ^ 2 := by
      have : c ^ 2 = (x ^ 2 + c ^ 2) - x * x := by ring
      rw [this]
      exact dvd_sub hqx (dvd_mul_of_dvd_left hqx' x)
    exact hc (hqZ.dvd_of_dvd_pow hc2)
  by_cases h1 : (q : ℤ) ∣ x - y
  · have h2 : ¬ (q : ℤ) ∣ x + y := fun h2 => hnot ⟨h1, h2⟩
    have hcop : IsCoprime ((q : ℤ) ^ k) (x + y) :=
      ((Prime.coprime_iff_not_dvd hqZ).mpr h2).pow_left
    exact Or.inl (hcop.dvd_of_dvd_mul_right hprod)
  · have hcop : IsCoprime ((q : ℤ) ^ k) (x - y) :=
      ((Prime.coprime_iff_not_dvd hqZ).mpr h1).pow_left
    exact Or.inr (hcop.dvd_of_dvd_mul_left hprod)

/-- If `N = q^k` is a prime power equal to `3c ∓ 2` with `c` odd, then `q` is odd and does not
divide `c`. -/
theorem prime_facts {q k c : ℕ} (hq : q.Prime) (hk : 0 < k) (hodd : Odd c) (N : ℤ)
    (hN : (q : ℤ) ^ k = N) (hNc : N = 3 * c - 2 ∨ N = 3 * c + 2) :
    q ≠ 2 ∧ ¬ (q : ℤ) ∣ (c : ℤ) := by
  have hqN : (q : ℤ) ∣ N := hN ▸ dvd_pow_self (q : ℤ) hk.ne'
  obtain ⟨m, hm⟩ := hodd
  constructor
  · rintro rfl
    obtain ⟨t, ht⟩ := hqN
    rcases hNc with h | h <;> (rw [h, hm] at ht; push_cast at ht; omega)
  · intro hqc
    have h2 : (q : ℤ) ∣ 2 := by
      rcases hNc with h | h
      · have : (2 : ℤ) = 3 * c - N := by rw [h]; ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hqc 3) hqN
      · have : (2 : ℤ) = N - 3 * c := by rw [h]; ring
        rw [this]; exact dvd_sub hqN (dvd_mul_of_dvd_right hqc 3)
    have h2' : q ∣ 2 := by exact_mod_cast h2
    have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2'
    subst hq2
    obtain ⟨t, ht⟩ := hqc
    rw [hm] at ht; push_cast at ht; omega

/-- From `b - a = b' - a'` and `a b = a' b'` (all positive) follows `a = a'` and `b = b'`. -/
theorem eq_of_sub_eq_of_mul_eq {a b a' b' : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hd : (b : ℤ) - a = (b' : ℤ) - a') (hm : (a : ℤ) * b = (a' : ℤ) * b') : a = a' ∧ b = b' := by
  have hfac : ((a : ℤ) - a') * ((a : ℤ) + a' + ((b : ℤ) - a)) = 0 := by
    have hb' : (b' : ℤ) = (b : ℤ) - a + a' := by linarith
    rw [hb'] at hm
    linear_combination hm
  have hpos : (0 : ℤ) < (a : ℤ) + a' + ((b : ℤ) - a) := by
    have : (a : ℤ) ≤ b := by exact_mod_cast hab
    have : (0 : ℤ) < a := by exact_mod_cast ha
    linarith
  rcases mul_eq_zero.mp hfac with h | h
  · have haa : (a : ℤ) = a' := by linarith
    have hbb : (b : ℤ) = b' := by linarith
    exact ⟨by exact_mod_cast haa, by exact_mod_cast hbb⟩
  · linarith

/-- **Zhang's `3c - 2` case.** If `c` is odd and `3c - 2` is a prime power, then `c` is the largest
entry of a unique normalized Markov triple. -/
theorem unique_of_three_mul_sub_two {a b c a' b' : ℕ}
    (ht : IsNormalizedMarkovTriple a b c) (ht' : IsNormalizedMarkovTriple a' b' c)
    (hodd : Odd c) (hpp : IsPrimePow (3 * c - 2)) : a = a' ∧ b = b' := by
  obtain ⟨ha, hab, hbc, heq⟩ := ht
  obtain ⟨ha', hab', hbc', heq'⟩ := ht'
  obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff _).mp hpp
  have hc1 : 1 ≤ c := le_trans ha (le_trans hab hbc)
  have hN : (q : ℤ) ^ k = 3 * (c : ℤ) - 2 := by
    have : ((q ^ k : ℕ) : ℤ) = ((3 * c - 2 : ℕ) : ℤ) := by rw [hqk]
    push_cast [show 2 ≤ 3 * c by omega] at this
    exact this
  obtain ⟨hq2, hqc⟩ := prime_facts hq hk hodd _ hN (Or.inl rfl)
  have e1 := markov_sub_identity heq
  have e2 := markov_sub_identity heq'
  have hx : (q : ℤ) ^ k ∣ ((b : ℤ) - a) ^ 2 + (c : ℤ) ^ 2 := by
    rw [e1, hN]; exact dvd_mul_left _ _
  have hy : (q : ℤ) ^ k ∣ ((b' : ℤ) - a') ^ 2 + (c : ℤ) ^ 2 := by
    rw [e2, hN]; exact dvd_mul_left _ _
  have hab1 : (a : ℤ) ≤ b := by exact_mod_cast hab
  have hab1' : (a' : ℤ) ≤ b' := by exact_mod_cast hab'
  have hbc1 : (b : ℤ) ≤ c := by exact_mod_cast hbc
  have hbc1' : (b' : ℤ) ≤ c := by exact_mod_cast hbc'
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have ha1' : (1 : ℤ) ≤ a' := by exact_mod_cast ha'
  have hdd : (b : ℤ) - a = (b' : ℤ) - a' := by
    rcases prime_pow_dvd_sub_or_add hq hq2 hk hx hy hqc with h | h
    · have h0 : ((b : ℤ) - a) - ((b' : ℤ) - a') = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h
        rw [hN, abs_lt]
        constructor <;> linarith
      linarith
    · have h0 : ((b : ℤ) - a) + ((b' : ℤ) - a') = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h
        rw [hN, abs_lt]
        constructor <;> linarith
      linarith
  have hmul : (a : ℤ) * b = (a' : ℤ) * b' := by
    have hNpos : (0 : ℤ) < 3 * (c : ℤ) - 2 := by
      have : (1 : ℤ) ≤ c := by exact_mod_cast hc1
      linarith
    have : (a : ℤ) * b * (3 * c - 2) = (a' : ℤ) * b' * (3 * c - 2) := by
      rw [← e1, ← e2, hdd]
    exact mul_right_cancel₀ hNpos.ne' this
  exact eq_of_sub_eq_of_mul_eq ha hab hdd hmul

theorem main : H1 → H2 → OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.H3 := by
  intro h1 h2 a b c a' b' ht ht' h4 hcard hmod
  by_cases hcase : Odd c ∧ (IsPrimePow (3 * c - 2) ∨ IsPrimePow (3 * c + 2))
  · obtain ⟨hodd, hsub | hadd⟩ := hcase
    · exact unique_of_three_mul_sub_two ht ht' hodd hsub
    · exact h1 a b c a' b' ht ht' hodd hadd
  · exact h2 a b c a' b' ht ht' h4 hcard hmod hcase

end OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1
