import FormalConjectures.ErdosProblems.«661»

-- Reduction Erdos661.erdos_661.R2 of Erdős Problem 661
-- Credit: @Oceanswave

/-!
# Dyadic-Scale Reduction of Erdős Problem 661 (Cross Distances in `ℝ²`)

Reduces Erdős Problem 661 (`minimalCrossDistances ℝ² n = o(n / √(log n))`) to dyadic scales
`n = 2 ^ k` via monotonicity and logarithmic envelope scaling:
1. `H1`: **Monotonicity & Dyadic Logarithmic Envelope** — for every `n ≥ 2` with `k = log₂ n + 1`,
   `minimalCrossDistances ℝ² n ≤ minimalCrossDistances ℝ² (2 ^ k)` and
   `2 ^ k / √k ≤ 2 * n / √(log n)`.
2. `H2`: **Dyadic-Scale Sub-Grid Cross-Distance Configurations** — for every `ε > 0`, eventually
   every power of two `2 ^ k` admits disjoint `2 ^ k`-point sets `A, B ⊆ ℝ²` with at most
   `ε * (2 ^ k / √k)` cross distances.
-/

namespace OMA.R_Erdos661_erdos_661_R2

open Filter Asymptotics EuclideanGeometry
open scoped Classical

/-- Monotonicity of `minimalCrossDistances ℝ²` and the dyadic logarithmic envelope bound
`2 ^ k / √k ≤ 2 * n / √(log n)` for `k = Nat.log 2 n + 1` (`n ≥ 2`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let k := Nat.log 2 n + 1
    Erdos661.minimalCrossDistances ℝ² n ≤ Erdos661.minimalCrossDistances ℝ² (2 ^ k) ∧
    (2 ^ k : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * (n : ℝ) / Real.sqrt (Real.log (n : ℝ))

/-- Dyadic-scale sub-grid cross-distance configurations: for every `ε > 0`, all sufficiently large
`k` admit disjoint sets `A, B ⊆ ℝ²` of size `2 ^ k` with at most `ε * (2 ^ k / √k)` distinct
cross distances. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ A B : Finset ℝ², A.card = 2 ^ k ∧ B.card = 2 ^ k ∧ Disjoint A B ∧
      ((Erdos661.crossDistanceSet A B).card : ℝ) ≤ ε * ((2 ^ k : ℝ) / Real.sqrt (k : ℝ))

theorem main : H1 → H2 → type_of% @Erdos661.erdos_661 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h2 (ε / 2) (by positivity))
  filter_upwards [eventually_ge_atTop (max 2 (2 ^ K))] with n hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnK : 2 ^ K ≤ n := (le_max_right _ _).trans hn
  let k := Nat.log 2 n + 1
  have hkK : K ≤ k := by
    have hlog : K ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) hnK
    dsimp only [k]; omega
  obtain ⟨hmono, henv⟩ := h1 n hn2
  obtain ⟨A, B, hA, hB, hdisj, hcross⟩ := hK k hkK
  have hinf : Erdos661.minimalCrossDistances ℝ² (2 ^ k) ≤ (Erdos661.crossDistanceSet A B).card :=
    Nat.sInf_le ⟨A, B, hA, hB, hdisj, rfl⟩
  have hle_nat : Erdos661.minimalCrossDistances ℝ² n ≤ (Erdos661.crossDistanceSet A B).card :=
    hmono.trans hinf
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hrhs_nonneg : 0 ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) :=
    div_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  calc (Erdos661.minimalCrossDistances ℝ² n : ℝ)
      ≤ ((Erdos661.crossDistanceSet A B).card : ℝ) := by exact_mod_cast hle_nat
    _ ≤ (ε / 2) * ((2 ^ k : ℝ) / Real.sqrt (k : ℝ)) := hcross
    _ ≤ (ε / 2) * (2 * (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left henv (by positivity)
    _ = ε * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by ring

end OMA.R_Erdos661_erdos_661_R2
