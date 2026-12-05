import OMAStatements.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems

-- Reduction opg-closing-lemma-for-diffeomorphism-dynamical-systems.R1 of step opg-closing-lemma-for-diffeomorphism-dynamical-systems
-- Credit: @Oceanswave

/-!
# Positive-Dimension, Non-Periodic, `1 ≤ order`, and Unit-Fraction Reduction for the `C^r` Closing Lemma

Applies four structural reductions to the `C^r` closing lemma on closed smooth manifolds:
1. Discharges dimension `d = 0`: every compact `0`-manifold is locally singleton (discrete) hence
   finite, so every diffeomorphism is a finite-set permutation and every point is already periodic.
2. Discharges already-periodic points `p` directly via `g = f`.
3. Normalizes the derivative approximation order to `1 ≤ order` (boosting `order = 0` to `1 ≤ r`).
4. Discretizes the tolerance `ε > 0` to unit fractions `1 / ((k : ℝ) + 1)`.
-/

open scoped ContDiff Manifold Topology
open OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems

namespace OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1

def H1 : Prop :=
  (∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euclidean d) M] [IsManifold (𝓡 d) ∞ M] [CompactSpace M], 1 ≤ d →
    ∀ r : ℕ∞, 1 ≤ r → ∀ (f : Diffeomorph (𝓡 d) (𝓡 d) M M r) (p : M), IsNonwandering f p →
      (∀ n : ℕ, 0 < n → ((f : M → M)^[n]) p ≠ p) →
      ∀ (o m : ℕ), 1 ≤ o → (o : ℕ∞) ≤ r → ∀ (s t : Fin m → M) (K : Fin m → Set (Euclidean d)),
        (∀ i, IsCompact (K i) ∧ FitsCharts d f (s i) (t i) (K i)) → ∀ k : ℕ,
          ∃ g : Diffeomorph (𝓡 d) (𝓡 d) M M r, (∃ n : ℕ, 0 < n ∧ ((g : M → M)^[n]) p = p) ∧
            ∀ i, FitsCharts d g (s i) (t i) (K i) ∧ ∀ l ≤ o, ∀ z ∈ K i,
              ‖iteratedFDeriv ℝ l (inCharts d g (s i) (t i)) z -
                iteratedFDeriv ℝ l (inCharts d f (s i) (t i)) z‖ < 1 / ((k : ℝ) + 1)) →
  (∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euclidean d) M] [IsManifold (𝓡 d) ∞ M] [CompactSpace M],
    ∀ r : ℕ∞, 1 ≤ r → ∀ (f : Diffeomorph (𝓡 d) (𝓡 d) M M r) (p : M), IsNonwandering f p →
      ∀ (o m : ℕ), (o : ℕ∞) ≤ r → ∀ (s t : Fin m → M) (K : Fin m → Set (Euclidean d)),
        (∀ i, IsCompact (K i) ∧ FitsCharts d f (s i) (t i) (K i)) → ∀ ε : ℝ, 0 < ε →
          ∃ g : Diffeomorph (𝓡 d) (𝓡 d) M M r, (∃ n : ℕ, 0 < n ∧ ((g : M → M)^[n]) p = p) ∧
            ∀ i, FitsCharts d g (s i) (t i) (K i) ∧ ∀ l ≤ o, ∀ z ∈ K i,
              ‖iteratedFDeriv ℝ l (inCharts d g (s i) (t i)) z -
                iteratedFDeriv ℝ l (inCharts d f (s i) (t i)) z‖ < ε)

def H2 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euclidean d) M] [IsManifold (𝓡 d) ∞ M] [CompactSpace M], 1 ≤ d →
    ∀ r : ℕ∞, 1 ≤ r → ∀ (f : Diffeomorph (𝓡 d) (𝓡 d) M M r) (p : M), IsNonwandering f p →
      (∀ n : ℕ, 0 < n → ((f : M → M)^[n]) p ≠ p) →
      ∀ (o m : ℕ), 1 ≤ o → (o : ℕ∞) ≤ r → ∀ (s t : Fin m → M) (K : Fin m → Set (Euclidean d)),
        (∀ i, IsCompact (K i) ∧ FitsCharts d f (s i) (t i) (K i)) → ∀ k : ℕ,
          ∃ g : Diffeomorph (𝓡 d) (𝓡 d) M M r, (∃ n : ℕ, 0 < n ∧ ((g : M → M)^[n]) p = p) ∧
            ∀ i, FitsCharts d g (s i) (t i) (K i) ∧ ∀ l ≤ o, ∀ z ∈ K i,
              ‖iteratedFDeriv ℝ l (inCharts d g (s i) (t i)) z -
                iteratedFDeriv ℝ l (inCharts d f (s i) (t i)) z‖ < 1 / ((k : ℝ) + 1)

theorem main : H1 → H2 → type_of% @OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1
