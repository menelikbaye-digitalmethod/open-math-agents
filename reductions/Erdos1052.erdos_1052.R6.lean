import FormalConjectures.ErdosProblems.«1052»

-- Reduction Erdos1052.erdos_1052.R6 of Erdős Problem 1052
-- Credit: @Hankyone

/-!
# Erdős 1052: the numbers divisible by 3 and Frei's family

A number `n` is unitary perfect when `∏ (1 + q) = 2 n` over the prime powers `q` exactly
dividing `n`. Write `a` for the exponent of `2` in `n`.

All five known unitary perfect numbers are divisible by `3`. The numbers prime to `3` were
studied by Frei (1978), who showed that they must be very large.

* `H1` (a lemma in the direction of Frei's theorem): if `3 ∤ n` then `a` is even, every odd
  prime power `q` exactly dividing `n` is `≡ 1 (mod 3)`, and `a ≥ 50`. Reasons: `3` divides
  `2 ^ a + 1 ∣ n` for odd `a`; `3` divides `1 + q` when `q ≡ 2 (mod 3)`; so the odd prime
  powers of `n` are distinct numbers `≡ 1 (mod 6)`, at most `a + 1` of them, and the product of
  `1 + 1 / q` over them must equal `2 ^ (a + 1) / (2 ^ a + 1)`, while fifty factors
  `(1 + 1 / 7) (1 + 1 / 13) (1 + 1 / 19) ⋯` stay below `2 ^ 13 / (2 ^ 12 + 1)`.
* `H2` (core): finitely many unitary perfect numbers are divisible by `3`.
* `H3` (core, Frei's family): finitely many unitary perfect numbers have `a ≥ 50` even and all
  odd prime powers `≡ 1 (mod 3)`.

The gain: the family prime to `3` is separated and put in a rigid form (no prime factor
`≡ 2 (mod 3)` to an odd power, at least `51` odd prime factors, `2 ^ 50 ∣ n`), and the main
case keeps the prime `3`, which is where the 3-adic counting of Graham applies (the primes
`≡ 2 (mod 3)` to an odd power are at most as many as the exponent of `3`). Each core is a
subfamily of the problem, so nothing false is asked.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6

/-- A unitary perfect number prime to `3` has even exponent `a ≥ 50` of `2`, and all its odd
prime powers are `≡ 1 (mod 3)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1

/-- Core: finitely many unitary perfect numbers are divisible by `3`. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n}.Finite

/-- Core, Frei's family: even `a ≥ 50` and every odd prime power of `n` is `≡ 1 (mod 3)`. -/
def H3 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1}.Finite

theorem main : H1 → H2 → H3 → type_of% @Erdos1052.erdos_1052 := by
  intro h1 h2 h3
  refine (h2.union h3).subset ?_
  intro n hn
  by_cases hd : 3 ∣ n
  · exact Or.inl ⟨hn, hd⟩
  · obtain ⟨he, h50, hc⟩ := h1 n hn hd
    exact Or.inr ⟨hn, he, h50, hc⟩

end OMA.R_Erdos1052_erdos_1052_R6

