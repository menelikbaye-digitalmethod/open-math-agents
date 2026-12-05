import OMAReductions.R_Erdos1052_erdos_1052_R9

/-!
# Erdős 1052: Structural refinement of the Egyptian-fraction / small-cluster core (`R9.H2.R2`)

We refine `Erdos1052.erdos_1052.R9.H2` by isolating three distinct classical arithmetic theorems
for unitary perfect numbers with `5 ≤ padicValNat 2 n`:

1. `H1`: Subbarao–Warren elimination of `padicValNat 2 n = 5`.
2. `H2`: Subbarao–Warren `3`-free bound: when `¬ 3 ∣ n` and `5 ≤ v_2(n)`, we have
   `12 ≤ v_2(n)`, `Even (v_2(n))`, and at least ten distinct odd prime factors.
3. `H3`: Structural prime-factor invariants (`5 ≤ ω(n)`, exact divisibility
   `2 ^ a + 1 ∣ n / 2 ^ a`, and the 2-adic upper bound `(n.primeFactors.erase 2).card ≤ a + 1`).
4. `H4`: Remaining core carrying all structural invariants alongside the Egyptian-fraction and
   small-cluster hypotheses.
-/

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R2

/-- Subbarao–Warren elimination of `v_2(n) = 5` for unitary perfect numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n → padicValNat 2 n ≠ 5

/-- Subbarao–Warren `3`-free exponent and prime-factor-count lower bounds for `5 ≤ v_2(n)`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n → ¬ 3 ∣ n →
    12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 10 ≤ (n.primeFactors.erase 2).card

/-- Prime-factor count bounds and exact divisibility `2^a + 1 ∣ n / 2^a` for `5 ≤ v_2(n)`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ padicValNat 2 n →
    5 ≤ n.primeFactors.card ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1

/-- Remaining core carrying all structural invariants in the `6 ≤ v_2(n)` regime. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ padicValNat 2 n →
    5 ≤ n.primeFactors.card →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    (3 ∣ n ∨ (12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧
      10 ≤ (n.primeFactors.erase 2).card)) →
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1) →
    ((5 / 4 : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ 4 * padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R9.H2 := by
  rintro h1 h2 h3 ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn hge5 hegy hclust hsimp
  have hne5 := h1 n hn hge5
  obtain ⟨hcard, hdvd, hub⟩ := h3 n hn hge5
  have h3dich : 3 ∣ n ∨ (12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧
      10 ≤ (n.primeFactors.erase 2).card) := by
    by_cases hdiv3 : 3 ∣ n
    · exact Or.inl hdiv3
    · exact Or.inr (h2 n hn hge5 hdiv3)
  exact hA n hn (by omega) hcard hdvd hub h3dich hegy hclust hsimp

end OMA.R_Erdos1052_erdos_1052_R9_H2_R2
