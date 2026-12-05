import OMAReductions.R_Erdos1052_erdos_1052_R3

-- Reduction Erdos1052.erdos_1052.R3.H2.R14 of step Erdos1052.erdos_1052.R3.H2
-- Credit: @Hankyone

/-!
# Erdős 1052, the exponent of 2: who supplies the largest prime factor

The step asks for a bound `A` on the exponent `a` of `2` in every unitary perfect number `n`,
that is every `n` with `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing `n`.

Every prime `P` dividing `n` divides the product `∏ (1 + q)`, so it divides `1 + q` for some
prime power `q` exactly dividing `n`: call `q` a supplier of `P`. For the largest prime factor
the suppliers are few.

* `H1` (a lemma, the starting point of Graham's 1989 analysis): the largest prime factor `P` of
  `n` is never supplied by a prime `p < P` dividing `n` exactly once, because `p + 1 ≤ P` is
  even and `P` is odd. So `P` divides `2 ^ a + 1`, or `P` divides `1 + r ^ e` for an odd prime
  power `r ^ e` exactly dividing `n` with `e ≥ 2`.
* `H2` (core, seed case): `a` is bounded on the unitary perfect numbers whose largest prime
  factor divides `2 ^ a + 1`. When the odd part of `n` is squarefree this is always the case,
  and the bound is Graham's theorem (`a ≤ 6`).
* `H3` (core, repeated case): `a` is bounded on the unitary perfect numbers whose largest prime
  factor divides `1 + r ^ e` for a repeated odd prime power `r ^ e` of `n`.

The gain: the step is cut along the supplier of one distinguished prime. In `H2` the largest
prime is tied to `a` (it divides `2 ^ a + 1`, so `2` has even order modulo `P` and `P ≡ 1`
modulo twice an odd-cofactor divisor of `a`). In `H3` it is tied to one repeated prime power,
and no squarefree-odd-part number occurs. Both cores follow from the step itself.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14

/-- Graham's lemma on the largest prime factor: it divides `2 ^ a + 1` or `1 + r ^ e` for a
repeated odd prime power `r ^ e` of `n`. -/
def H1 : Prop :=
  ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r

/-- Core, seed case: the largest prime factor divides `2 ^ a + 1`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n ≤ A

/-- Core, repeated case: the largest prime factor divides `1 + r ^ e` for a repeated odd prime
power `r ^ e` of `n`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → r ∈ n.primeFactors → r ≠ 2 → 2 ≤ n.factorization r →
    P ∣ 1 + r ^ n.factorization r → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨A₂, hA₂⟩ := h2
  obtain ⟨A₃, hA₃⟩ := h3
  refine ⟨max A₂ A₃, fun n hn => ?_⟩
  by_cases hne : n.primeFactors.Nonempty
  · have hP := Finset.max'_mem n.primeFactors hne
    have hmax : ∀ q ∈ n.primeFactors, q ≤ n.primeFactors.max' hne :=
      fun q hq => Finset.le_max' _ q hq
    rcases h1 n _ hn hP hmax with hseed | ⟨r, hr, hr2, hre, hrd⟩
    · exact (hA₂ n _ hn hP hmax hseed).trans (le_max_left _ _)
    · exact (hA₃ n _ r hn hP hmax hr hr2 hre hrd).trans (le_max_right _ _)
  · have hempty : n.primeFactors = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rcases Nat.primeFactors_eq_empty.mp hempty with h0 | h1'
    · subst h0; simp
    · subst h1'; simp

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14

