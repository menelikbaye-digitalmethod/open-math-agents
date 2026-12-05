import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1.H4
-- Credit: @proxical

/-!
Split the bound on the dyadic exponent by its divisibility by 3 and 9.
In the divisible phases, fixed divisors of the dyadic component force primes
into the repeated support through the identity for the sum of unitary divisors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H4_R1

/-- Bound the exponent in the two residue classes where the factor 241 is not forced. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (n q : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let s := padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ≤ S.card → 17 ∈ S → n.factorization 3 = 1 →
    Even (n.factorization 17) → n.primeFactors.card % 2 = 1 →
    q ∈ n.primeFactors → q % 9 = 5 → n.factorization q = 1 →
    (∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) →
    (∀ p, p.Prime → p % 3 = 2 → p ∣ 2 ^ a + 1 → p = q ∨ p ∈ S) →
    (q ∣ 2 ^ a + 1 → ¬ q ∣ a) →
    (∀ k, 17 ^ k ∣ a → k ≤ S.card) →
    (∀ c k : ℕ, c.Prime → c ≠ 2 → c % 3 = 2 → c ∣ 17 ^ (2 ^ s) + 1 →
      c ^ k ∣ n.factorization 17 / 2 ^ s → k < S.card) →
    (∀ u ∈ ([(1, 29), (4, 1801601), (7, 3329), (11, 52556480513), (12, 4169729),
      (13, 65537), (24, 167772161)] : List (ℕ × ℕ)), s = u.1 → u.2 ∈ S) →
    (∀ u ∈ ([(11, 353), (19, 1217), (41, 13121), (59, 1889), (85, 1361)] :
      List (ℕ × ℕ)), u.1 ∣ a → u.2 ∈ S) →
    (a % 24 = 4 ∨ a % 24 = 20) → a ≤ A

/-- Bound the exponent in the first 3-divisible phase when 241 is repeated. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (n q : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let s := padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ≤ S.card → 17 ∈ S → n.factorization 3 = 1 →
    Even (n.factorization 17) → n.primeFactors.card % 2 = 1 →
    q ∈ n.primeFactors → q % 9 = 5 → n.factorization q = 1 →
    (∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) →
    (∀ p, p.Prime → p % 3 = 2 → p ∣ 2 ^ a + 1 → p = q ∨ p ∈ S) →
    (q ∣ 2 ^ a + 1 → ¬ q ∣ a) →
    (∀ k, 17 ^ k ∣ a → k ≤ S.card) →
    (∀ c k : ℕ, c.Prime → c ≠ 2 → c % 3 = 2 → c ∣ 17 ^ (2 ^ s) + 1 →
      c ^ k ∣ n.factorization 17 / 2 ^ s → k < S.card) →
    (∀ u ∈ ([(1, 29), (4, 1801601), (7, 3329), (11, 52556480513), (12, 4169729),
      (13, 65537), (24, 167772161)] : List (ℕ × ℕ)), s = u.1 → u.2 ∈ S) →
    (∀ u ∈ ([(11, 353), (19, 1217), (41, 13121), (59, 1889), (85, 1361)] :
      List (ℕ × ℕ)), u.1 ∣ a → u.2 ∈ S) →
    (a % 72 = 12 ∨ a % 72 = 60) → 241 ∈ S → a ≤ A

/-- Bound the exponent in the same phase when the simple factor 241 forces 11 to repeat. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ (n q : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let s := padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ≤ S.card → 17 ∈ S → n.factorization 3 = 1 →
    Even (n.factorization 17) → n.primeFactors.card % 2 = 1 →
    q ∈ n.primeFactors → q % 9 = 5 → n.factorization q = 1 →
    (∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) →
    (∀ p, p.Prime → p % 3 = 2 → p ∣ 2 ^ a + 1 → p = q ∨ p ∈ S) →
    (q ∣ 2 ^ a + 1 → ¬ q ∣ a) →
    (∀ k, 17 ^ k ∣ a → k ≤ S.card) →
    (∀ c k : ℕ, c.Prime → c ≠ 2 → c % 3 = 2 → c ∣ 17 ^ (2 ^ s) + 1 →
      c ^ k ∣ n.factorization 17 / 2 ^ s → k < S.card) →
    (∀ u ∈ ([(1, 29), (4, 1801601), (7, 3329), (11, 52556480513), (12, 4169729),
      (13, 65537), (24, 167772161)] : List (ℕ × ℕ)), s = u.1 → u.2 ∈ S) →
    (∀ u ∈ ([(11, 353), (19, 1217), (41, 13121), (59, 1889), (85, 1361)] :
      List (ℕ × ℕ)), u.1 ∣ a → u.2 ∈ S) →
    (a % 72 = 12 ∨ a % 72 = 60) →
    241 ∈ n.primeFactors → n.factorization 241 = 1 → 11 ∈ S → a ≤ A

/-- Bound the exponent in the 9-divisible phase, with two disjoint sets of forced repeated primes. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ (n q : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let s := padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ≤ S.card → 17 ∈ S → n.factorization 3 = 1 →
    Even (n.factorization 17) → n.primeFactors.card % 2 = 1 →
    q ∈ n.primeFactors → q % 9 = 5 → n.factorization q = 1 →
    (∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) →
    (∀ p, p.Prime → p % 3 = 2 → p ∣ 2 ^ a + 1 → p = q ∨ p ∈ S) →
    (q ∣ 2 ^ a + 1 → ¬ q ∣ a) →
    (∀ k, 17 ^ k ∣ a → k ≤ S.card) →
    (∀ c k : ℕ, c.Prime → c ≠ 2 → c % 3 = 2 → c ∣ 17 ^ (2 ^ s) + 1 →
      c ^ k ∣ n.factorization 17 / 2 ^ s → k < S.card) →
    (∀ u ∈ ([(1, 29), (4, 1801601), (7, 3329), (11, 52556480513), (12, 4169729),
      (13, 65537), (24, 167772161)] : List (ℕ × ℕ)), s = u.1 → u.2 ∈ S) →
    (∀ u ∈ ([(11, 353), (19, 1217), (41, 13121), (59, 1889), (85, 1361)] :
      List (ℕ × ℕ)), u.1 ∣ a → u.2 ∈ S) →
    a % 72 = 36 →
    241 ∈ n.primeFactors → 433 ∈ n.primeFactors → 38737 ∈ n.primeFactors →
    (241 ∈ S ∨ (n.factorization 241 = 1 ∧ 11 ∈ S)) →
    (433 ∈ S ∨ 38737 ∈ S ∨ 7 ∈ S) → a ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src fact2_eq fact_pos le_fact_of_sq two_src)

private lemma seed_prime {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : padicValNat 2 n % (2 * d) = d)
    (hd : p ∣ 1 + 2 ^ d) : p ∈ n.primeFactors := by
  have hm : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hsrc : p ∣ 1 + 2 ^ n.factorization 2 := by
    rw [fact2_eq]
    exact hd.trans (one_add_pow_dvd_of_odd_mul ha)
  exact Nat.mem_primeFactors.mpr
    ⟨hp, dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src hn hm hsrc), hn.2.ne'⟩

private lemma repeated_of_exponent {n p : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (kernel : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (h : 2 ≤ n.factorization p) : p ∈ S :=
  (kernel p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn).mpr h⟩

private lemma simple_of_not_repeated {n p : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (kernel : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hs : p ∉ S) :
    n.factorization p = 1 := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hl := fact_pos hp
  by_contra h
  exact hs (repeated_of_exponent hn kernel hp' hp2 (by omega))

private lemma first_repeated {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hp : 241 ∈ n.primeFactors) :
    241 ∈ S ∨ (n.factorization 241 = 1 ∧ 11 ∈ S) := by
  by_cases hs : 241 ∈ S
  · exact Or.inl hs
  have he := simple_of_not_repeated hn.2.ne' kernel hp (by decide) hs
  have hd : 11 * 11 ∣ 1 + 241 ^ n.factorization 241 := by rw [he]; decide
  exact Or.inr ⟨he, repeated_of_exponent hn.2.ne' kernel (by decide) (by decide)
    (le_fact_of_sq hn.2.ne' (by decide) (by decide) (dvd_two_mul_of_src hn hp hd))⟩

private lemma second_repeated {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hp : 433 ∈ n.primeFactors) (hr : 38737 ∈ n.primeFactors) :
    433 ∈ S ∨ 38737 ∈ S ∨ 7 ∈ S := by
  by_cases hs : 433 ∈ S
  · exact Or.inl hs
  by_cases ht : 38737 ∈ S
  · exact Or.inr (Or.inl ht)
  have h1 := simple_of_not_repeated hn.2.ne' kernel hp (by decide) hs
  have h2 := simple_of_not_repeated hn.2.ne' kernel hr (by decide) ht
  have hd1 : 7 ∣ 1 + 433 ^ n.factorization 433 := by rw [h1]; decide
  have hd2 : 7 ∣ 1 + 38737 ^ n.factorization 38737 := by rw [h2]; decide
  exact Or.inr (Or.inr (repeated_of_exponent hn.2.ne' kernel (by decide) (by decide)
    (le_fact_of_sq hn.2.ne' (by decide) (by decide) (two_src hn hp hr (by decide) hd1 hd2))))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1.H4 := by
  rintro ⟨A, low⟩ ⟨B, midRep⟩ ⟨C, midSimple⟩ ⟨D, high⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n q S a s hn kernel size mem17 exp3 phase even parity mq mq9 eq1 unique cover once
    layers oddLayers phases factors
  change padicValNat 2 n % 8 = 4 at phase
  change padicValNat 2 n ≤ _
  by_cases h3 : 3 ∣ padicValNat 2 n
  · have seed : padicValNat 2 n % (2 * 12) = 12 := by omega
    have p241 : 241 ∈ n.primeFactors :=
      seed_prime (d := 12) hn (by norm_num) (by decide) seed (by norm_num)
    have first := first_repeated hn kernel p241
    by_cases h9 : 9 ∣ padicValNat 2 n
    · have hphase : padicValNat 2 n % 72 = 36 := by omega
      have p433 : 433 ∈ n.primeFactors :=
        seed_prime (d := 36) hn (by norm_num) (by decide) hphase (by norm_num)
      have p38737 : 38737 ∈ n.primeFactors :=
        seed_prime (d := 36) hn (by norm_num) (by decide) hphase (by norm_num)
      exact (high n q S hn kernel size mem17 exp3 even parity mq mq9 eq1 unique cover once
        layers oddLayers phases factors hphase p241 p433 p38737 first
        (second_repeated hn kernel p433 p38737)).trans
          ((le_max_right C D).trans (le_max_right _ _))
    · have hphase : padicValNat 2 n % 72 = 12 ∨ padicValNat 2 n % 72 = 60 := by omega
      rcases first with mem241 | ⟨simple241, mem11⟩
      · exact (midRep n q S hn kernel size mem17 exp3 even parity mq mq9 eq1 unique cover once
          layers oddLayers phases factors hphase mem241).trans
            ((le_max_right A B).trans (le_max_left _ _))
      · exact (midSimple n q S hn kernel size mem17 exp3 even parity mq mq9 eq1 unique cover once
          layers oddLayers phases factors hphase p241 simple241 mem11).trans
            ((le_max_left C D).trans (le_max_right _ _))
  · have hphase : padicValNat 2 n % 24 = 4 ∨ padicValNat 2 n % 24 = 20 := by omega
    exact (low n q S hn kernel size mem17 exp3 even parity mq mq9 eq1 unique cover once
      layers oddLayers phases factors hphase).trans
        ((le_max_left A B).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H4_R1
