import FormalConjectures.ErdosProblems.«312»

/-!
# Erdős Problem 312: a rational core without `exp` and with integer `K`

The target asks for `c > 0` such that for every real `K > 1`, long enough sequences with
`∑ 1/aᵢ > K` have a subsum `s ≤ 1` with `1 - e^{-cK} < s`. `H2` is the rational core: a natural
`c ≥ 1` such that for every natural `K ≥ 1`, long enough sequences with `∑ 1/aᵢ > K` have a subsum
`s ≤ 1` with `2^K (1 - s)^c < 1`. `H1` is the bridge: apply the core at `K' = ⌊K⌋ ≥ K/2`, take
logarithms to get `log(1 - s) < -K' log 2 / c ≤ -(log 2 / (2c)) K`, and use the real constant
`log 2 / (2c)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos312_erdos_312_R2

/-- Bridge: the rational core with integer `K` gives the real `exp` statement. -/
def H1 : Prop :=
  (∃ c : ℕ, 0 < c ∧ ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ (n : ℕ) (a : Fin n → ℕ), n ≥ N₀ →
      (K : ℚ) < ∑ i : Fin n, (a i : ℚ)⁻¹ →
      ∃ S : Finset (Fin n), 2 ^ K * (1 - ∑ i ∈ S, (a i : ℚ)⁻¹) ^ c < 1 ∧ ∑ i ∈ S, (a i : ℚ)⁻¹ ≤ 1) →
    ∃ (c : ℝ), 0 < c ∧
      ∀ (K : ℝ), 1 < K →
        ∃ (N₀ : ℕ),
          ∀ (n : ℕ) (a : Fin n → ℕ),
            (n ≥ N₀ ∧ (∑ i : Fin n, (a i : ℝ)⁻¹) > K) →
              ∃ (S : Finset (Fin n)),
                1 - Real.exp (-(c * K)) < (∑ i ∈ S, (a i : ℝ)⁻¹) ∧
                ∑ i ∈ S, (a i : ℝ)⁻¹ ≤ 1

/-- Rational core: subsums `s ≤ 1` with `2^K (1 - s)^c < 1` once `∑ 1/aᵢ > K` and `n` is large. -/
def H2 : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ (n : ℕ) (a : Fin n → ℕ), n ≥ N₀ →
    (K : ℚ) < ∑ i : Fin n, (a i : ℚ)⁻¹ →
    ∃ S : Finset (Fin n), 2 ^ K * (1 - ∑ i ∈ S, (a i : ℚ)⁻¹) ^ c < 1 ∧ ∑ i ∈ S, (a i : ℚ)⁻¹ ≤ 1

theorem main : H1 → H2 → type_of% @Erdos312.erdos_312 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos312_erdos_312_R2
