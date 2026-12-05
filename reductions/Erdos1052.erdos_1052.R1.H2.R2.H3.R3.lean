import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2

/-!
# Odd abundancy bound 32/17, Fermat-type prime support, and large prime witness for R1.H2.R2.H3

We reduce `Erdos1052.erdos_1052.R1.H2.R2.H3` (`4 ∣ a` branch) into four steps:
- `H1`: exact rational abundancy factorization isolating `2 ^ a` together with the pinching
  lower bound `(32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ (-e_p))` (since `4 ≤ a`).
- `H2`: `(2 ^ a + 1).primeFactors` is a nonempty subset of `n.primeFactors.erase 2` of size at
  most `padicValNat 2 n + 1`.
- `H3`: `n.primeFactors.card ≤ padicValNat 2 n + 2` and existence of a prime
  `q ∈ n.primeFactors.erase 2` with `17 ≤ q` and `q ∣ 2 ^ a + 1`.
- `H4`: uniform bound `padicValNat 2 n ≤ A` given these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3

/-- Exact rational abundancy factorization isolating `2 ^ a` and odd-part lower bound `32 / 17`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

/-- Nonemptiness, containment in `n.primeFactors.erase 2`, and cardinality cap for the prime
factors of `2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    (2 ^ padicValNat 2 n + 1).primeFactors.Nonempty ∧
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ padicValNat 2 n + 1

/-- Total prime-factor count bound `n.primeFactors.card ≤ a + 2` and existence of an odd prime
factor `q ≥ 17` of `n` dividing `2 ^ a + 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors.Nonempty →
    n.primeFactors.card ≤ padicValNat 2 n + 2 ∧
    ∃ q ∈ n.primeFactors.erase 2, 17 ≤ q ∧ q ∣ 2 ^ padicValNat 2 n + 1

/-- Uniform bound on `padicValNat 2 n` in the `0 mod 4` branch given the `32 / 17` odd abundancy
lower bound, prime-support embedding of `2 ^ a + 1`, and existence of a `q ≥ 17` prime divisor. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (∃ q ∈ n.primeFactors.erase 2, 17 ≤ q ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨A, fun n hn hnsq ha1 h4a hnot3 hnot5 hq8 => ?_⟩
  obtain ⟨_, h32⟩ := h1 n hn ha1 h4a
  obtain ⟨hsub, hne, _⟩ := h2 n hn ha1
  obtain ⟨hcard, hq17⟩ := h3 n hn hq8 hsub hne
  exact hA n hn hnsq ha1 h4a hnot3 hnot5 hq8 h32 hsub hcard hq17

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3
