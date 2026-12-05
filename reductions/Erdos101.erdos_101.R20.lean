import FormalConjectures.ErdosProblems.«101»

-- Reduction Erdos101.erdos_101.R20 of Erdős Problem 101
-- Credit: @Jwolf52

/-!
# Erdős 101 through the rank of line-interpolation functions

For a finite `T ⊆ ℝ²` let `K₂(T)` be the space of functions on `T` which agree with a polynomial
of degree at most two along every four-point line of `T`. It is the kernel of a matrix with four
nonzero entries per row (third divided differences).

* `H1`: a set with `δ |S|²` four-point lines has a large core `T` of minimum degree `η |T|`, and
  every such core satisfies `dim K₂(T) ≤ 3 / η`. This uses the real field: it fails over `𝔽_p`.
* `H2`: cores for which `dim K₂(T)` stays bounded cannot be arbitrarily large.

Affine lifts of `T` preserving its four-point lines lie in `K₂(T)`, so `H1` excludes projections
of lattice sets of growing dimension, the mechanism of Solymosi and Stojaković.
-/

namespace OMA.R_Erdos101_erdos_101_R20

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Core extraction together with the rank bound `dim K₂(T) ≤ 3 / η`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ S : Finset ℝ², 1 ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃ T : Finset ℝ², T ⊆ S ∧ η * (S.card : ℝ) ≤ T.card ∧
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (T.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) ∧
      ∀ (m : ℕ) (F : Fin m → ℝ² → ℝ),
        (∀ j, ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
          Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → F j p = MvPolynomial.eval (fun i => p i) Q) →
        3 / η < m →
        ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p ∈ T, ∑ j, a j * F j p = 0

/-- Sparsity when the space of line-wise quadratic functions has bounded dimension: a set with no
five collinear points, minimum four-line degree at least `η |T|`, and `dim K₂(T) ≤ D` has bounded
size. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ D : ℝ, ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (T.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    ¬ (∀ (m : ℕ) (F : Fin m → ℝ² → ℝ),
      (∀ j, ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
        Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → F j p = MvPolynomial.eval (fun i => p i) Q) →
      D < m →
      ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p ∈ T, ∑ j, a j * F j p = 0)

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro core sparse
  apply IsLittleO.of_bound
  intro ε ep
  obtain ⟨η, hη, hcore⟩ := core ε ep
  obtain ⟨M, hsparse⟩ := sparse η hη (3 / η)
  filter_upwards [eventually_ge_atTop (max 1 ⌈(M : ℝ) / η⌉₊)] with n large
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro _ ⟨U, uc, finite, cap, rfl⟩
    have eq : ((finite.toFinset : Finset ℝ²) : Set ℝ²) = U := finite.coe_toFinset
    have sc : finite.toFinset.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
    apply Nat.le_floor
    by_contra! dense
    obtain ⟨T, hTS, hT, hdeg, hrank⟩ := hcore finite.toFinset (sc ▸ (le_max_left ..).trans large)
      (by rw [eq]; exact cap) (by rw [eq, sc]; exact dense.le)
    refine hsparse T ?_ ?_ hdeg hrank
    · rw [sc] at hT
      have h1 : (M : ℝ) / η ≤ n := Nat.ceil_le.1 ((le_max_right ..).trans large)
      rw [div_le_iff₀ hη] at h1
      have : (M : ℝ) ≤ T.card := by linarith
      exact_mod_cast this
    · refine NonCollinearFor.subset ?_ cap
      rw [← eq]
      exact_mod_cast hTS
  exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R20
