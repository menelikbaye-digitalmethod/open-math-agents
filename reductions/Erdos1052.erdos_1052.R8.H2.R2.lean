import OMAReductions.R_Erdos1052_erdos_1052_R8

/-!
# Erdős 1052: Structural reduction of the `4 ≤ v_2(n)` core (`R8.H2.R2`)

We refine `Erdos1052.erdos_1052.R8.H2` (`{n | IsUnitaryPerfect n ∧ 4 ≤ padicValNat 2 n}.Finite`)
using three distinct classical structural theorems on unitary perfect numbers:

1. `H1`: Wall's prime-factor count floor `5 ≤ n.primeFactors.card` whenever `4 ≤ v_2(n)`
   (since at most three odd prime powers have product `≤ (4/3)(6/5)(8/7) = 64/35 < 32/17`).
2. `H2`: Subbarao–Warren's `3`-free exponent theorem: if `4 ≤ v_2(n)` and `¬ 3 ∣ n`, then
   `12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n)`.
3. `H3`: Elimination of `v_2(n) ∈ {4, 5}` together with the exact divisibility
   `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`.
4. `H4`: Remaining core carrying all three structural invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R2

/-- Wall's lower bound `ω(n) ≥ 5` for unitary perfect numbers with `4 ≤ v_2(n)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → 5 ≤ n.primeFactors.card

/-- Subbarao–Warren bound for `3`-free unitary perfect numbers with `4 ≤ v_2(n)`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → ¬ 3 ∣ n →
    12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n)

/-- Raising the 2-adic floor to `6 ≤ v_2(n)` and isolating the exact factor `2^a + 1 ∣ n / 2^a`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    6 ≤ padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

/-- Remaining core with `6 ≤ v_2(n)`, `5 ≤ ω(n)`, `2^a + 1 ∣ n / 2^a`, and the `3`-free dichotomy. -/
def H4 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 6 ≤ padicValNat 2 n ∧ 5 ≤ n.primeFactors.card ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    (3 ∣ n ∨ (12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n)))}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R8.H2 := by
  intro h1 h2 h3 h4
  refine h4.subset ?_
  intro n ⟨hn, hge4⟩
  have hcard := h1 n hn hge4
  obtain ⟨hge6, hdvd⟩ := h3 n hn hge4
  have h3dich : 3 ∣ n ∨ (12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n)) := by
    by_cases hdiv3 : 3 ∣ n
    · exact Or.inl hdiv3
    · exact Or.inr (h2 n hn hge4 hdiv3)
  exact ⟨hn, hge6, hcard, hdvd, h3dich⟩

end OMA.R_Erdos1052_erdos_1052_R8_H2_R2
