import Mathlib

/-!
# Chebyshev-like Problem for Plucker Coordinates

Source: https://mathoverflow.net/questions/311964 (Vadim Ogranovich, 2018-10-03; CC BY-SA).
Credit: @Toolbloxindex

For odd ambient dimension, take a real two-plane minimizing the maximum of its far Plucker
coordinates subject to every near Plucker coordinate being 1. The author asks, “Is it true that $\D{ij}(x_*) = \delta$, $ij \in F$, for some $\delta$?”

Conventions: The ambient dimension is `2 * d + 1` for `d : ℕ` with `0 < d`, since the ambient
space must contain a two-plane. `Fin n` represents the source labels 1 through `n` shifted down
by one. A `Finset` collects increasing pairs by testing their integer differences with
`Int.ModEq`. The near step is 1 and the far step is `d`. A feasible real two-plane is represented by a
`Matrix (Fin 2) (Fin n) ℝ` whose rows are a basis and whose ordered two-column minors give
the Plucker coordinates. The near constraints fix the common projective scale and force the
rows to be independent. `IsGreatest` on the set of real far-coordinate values expresses the
maximum. Minimality compares that maximum with the maximum of every feasible matrix. The
common value `δ` is real and may depend on the minimizer.

Not stated here: The index-set cardinality and coordinate-recovery remarks, the author's report
of a proof for `n = 5`, and existence of a minimizer.
-/

namespace OMA.S_mo_311964

/-- Increasing pairs whose difference is congruent to either sign of the given cyclic step. -/
def chordPairs (n step : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p =>
    p.1 < p.2 ∧
      (Int.ModEq (n : ℤ) ((p.2.val : ℤ) - (p.1.val : ℤ)) (step : ℤ) ∨
        Int.ModEq (n : ℤ) ((p.2.val : ℤ) - (p.1.val : ℤ)) (-(step : ℤ)))

/-- The two-column minor in the order specified by the pair. -/
def pluckerCoordinate {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin 2) (Fin n) R) (p : Fin n × Fin n) : R :=
  A 0 p.1 * A 1 p.2 - A 0 p.2 * A 1 p.1

/-- The nearest cyclic pairs all have Plucker coordinate 1. -/
def nearNormalized {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℝ) : Prop :=
  ∀ p : Fin n × Fin n, (p ∈ chordPairs n 1 → pluckerCoordinate A p = 1)

/-- The set of coordinate values at the far pairs in dimension `2 * d + 1`. -/
def farValues (d : ℕ) (A : Matrix (Fin 2) (Fin (2 * d + 1)) ℝ) : Set ℝ :=
  pluckerCoordinate A '' (↑(chordPairs (2 * d + 1) d) : Set _)

/-- The matrix is feasible and its far maximum is at most every feasible far maximum. -/
def minimizesFarMaximum (d : ℕ) (A : Matrix (Fin 2) (Fin (2 * d + 1)) ℝ) : Prop :=
  nearNormalized A ∧
    ∃ e : ℝ, IsGreatest (farValues d A) e ∧
      ∀ B : Matrix (Fin 2) (Fin (2 * d + 1)) ℝ, (nearNormalized B →
        ∀ e' : ℝ, (IsGreatest (farValues d B) e' → e ≤ e'))

theorem main :
    ∀ d : ℕ, (0 < d →
      ∀ A : Matrix (Fin 2) (Fin (2 * d + 1)) ℝ, (minimizesFarMaximum d A →
        ∃ δ : ℝ, ∀ p : Fin (2 * d + 1) × Fin (2 * d + 1),
          (p ∈ chordPairs (2 * d + 1) d → pluckerCoordinate A p = δ))) := by
  sorry

end OMA.S_mo_311964
