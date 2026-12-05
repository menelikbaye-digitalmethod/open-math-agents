import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H2
-- Credit: @m-miyawaki-m

/-!
# The dyadic branch `a = 2^r`: Fermat divisors and charge counts

In this branch `2^a + 1 = F_r` is a Fermat number, and the sieve of the ancestor is vacuous
(no listed `d ≤ 157` is an odd-cofactor divisor of `2^r` with `r ≥ 7`), so the only usable
structure is arithmetic. We extract three invariants, each provable from elementary facts:

- `H1` (Euler–Lucas order lemma): every prime divisor `q` of `2^(2^r) + 1` satisfies
  `2^(r+1) ∣ q - 1`, since `2` has multiplicative order exactly `2^(r+1)` modulo `q`.
- `H2` (Fermat divisors are simple components): for a unitary perfect `n` with the ternary kernel
  and `a = v₂(n)` even and positive, every prime `q ∣ 2^a + 1` divides `n`, exceeds `3`
  (as `2^a + 1 ≡ 2 mod 3`) and occurs to the first power.
- `H3` (charge counts of the stripped balance): if
  `(2^a+1)·256·∏(p+1) = 2^(a+1)·243·∏p` over primes `p > 3` with `a` even and positive, then
  `Σ v₂(p+1) + 7 = a` and `Σ v₃(p+1) = 5`.
- `H4`: the remaining upper bound, now under the extra hypotheses that every prime factor of
  `2^a + 1` is a simple prime factor `q > 3` of `n` with `2a ∣ q - 1`, and that the stripped
  balance (provided by the ancestor's `SevenComponents.stripped`) holds over a prime set `P` with
  exact dyadic charge `a - 7` and ternary charge `5`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1

/-- Prime divisors of a Fermat number `2^(2^r)+1` are `1 mod 2^(r+1)`. -/
def H1 : Prop :=
  ∀ r q : ℕ, q.Prime → q ∣ 2 ^ (2 ^ r) + 1 → 2 ^ (r + 1) ∣ q - 1

/-- For even positive dyadic exponent, every prime factor of `2^a+1` is a simple prime factor of
`n` larger than `3`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    Even (padicValNat 2 n) → 0 < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      q ∣ n ∧ 3 < q ∧ n.factorization q = 1

/-- The dyadic and ternary charges of the stripped balance. -/
def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ 3 < p) → 0 < a → Even a →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∑ p ∈ P, padicValNat 2 (p + 1)) + 7 = a ∧ (∑ p ∈ P, padicValNat 3 (p + 1)) = 5

/-- The remaining bound in the Fermat branch, with Fermat divisors and charges recorded. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∃ r : ℕ, 7 ≤ r ∧ padicValNat 2 n = 2 ^ r) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      q ∣ n ∧ 3 < q ∧ n.factorization q = 1 ∧ 2 * padicValNat 2 n ∣ q - 1) →
    (∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ)) ∧
      (2 ^ padicValNat 2 n + 1) * 256 * (∏ p ∈ P, (p + 1)) =
        2 ^ (padicValNat 2 n + 1) * 243 * (∏ p ∈ P, p) ∧
      (∑ p ∈ P, padicValNat 2 (p + 1)) + 7 = padicValNat 2 n ∧
      (∑ p ∈ P, padicValNat 3 (p + 1)) = 5) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1.H2 := by
  rintro h1 h2 h3 ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n perfect rep seven sieve pow
  obtain ⟨r, hr, ha⟩ := pow
  have even : Even (padicValNat 2 n) := by
    rw [ha]; exact (Nat.even_pow' (by omega)).mpr even_two
  have pos : 0 < padicValNat 2 n := by rw [ha]; positivity
  have fermat : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      q ∣ n ∧ 3 < q ∧ n.factorization q = 1 ∧ 2 * padicValNat 2 n ∣ q - 1 := by
    intro q hq hd
    obtain ⟨d1, d2, d3⟩ := h2 n perfect rep even pos q hq hd
    refine ⟨d1, d2, d3, ?_⟩
    have o := h1 r q hq (by rw [← ha]; exact hd)
    rwa [pow_succ, ← ha, mul_comm] at o
  have st := SevenComponents.stripped perfect rep seven
  dsimp only at st
  obtain ⟨P, pr, bal⟩ := st
  obtain ⟨c2, c3⟩ := h3 _ P (fun p hp => ⟨(pr p hp).1, (pr p hp).2.1⟩) pos even bal
  exact hA n perfect rep seven sieve ⟨r, hr, ha⟩ fermat ⟨P, pr, bal, c2, c3⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1
