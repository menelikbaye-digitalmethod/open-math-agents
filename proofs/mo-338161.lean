import OMAStatements.S_mo_338161
import Mathlib

/-!
Proof of mo-338161. The Frobenius norm of a square matrix is the Euclidean norm of its
vectorization, so for a fixed support pattern `S` the least error `‖X M - 1‖` over `X` supported on
`S` is the distance from `vec 1` to the subspace `{vec (X M)}`, attained at the orthogonal
projection (`Submodule.starProjection_minimal`). A matrix `X` with at most `b` nonzero entries is
supported on its own support pattern, and a matrix supported on `S` has at most `|S|` nonzero
entries; minimizing over patterns gives both equivalences.
-/

open OMA.S_mo_338161
open scoped Matrix.Norms.Frobenius

theorem OMA.solution : type_of% @OMA.S_mo_338161.main := by
  intro 𝕜 _ r c _ _ _ M ib ob _ ε
  classical
  have hnorm : ∀ A : Matrix c c 𝕜, ‖A‖ = ‖matrixToEuclidean A‖ := by
    intro A
    rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    congr 1
    simp only [matrixToEuclidean, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    rw [Fintype.sum_prod_type]
    simp only [Real.rpow_two]
    rfl
  have hmul : ∀ X : Matrix c r 𝕜, mulRightLinearMap c 𝕜 M X = X * M := fun X => rfl
  have key1 : ∀ (X : Matrix c r 𝕜) (S : Finset (c × r)), X ∈ supportedMatrices S →
      patternError M S ≤ ‖X * M - 1‖ := by
    intro X S hX
    have hw : matrixToEuclidean (X * M) ∈ attainableProducts M S :=
      Submodule.mem_map.2 ⟨X, hX, by simp [hmul]⟩
    have hmin := Submodule.starProjection_minimal (U := attainableProducts M S)
      (matrixToEuclidean (1 : Matrix c c 𝕜))
    have hb : BddBelow (Set.range fun x : attainableProducts M S =>
        ‖matrixToEuclidean (1 : Matrix c c 𝕜) - (x : EuclideanSpace 𝕜 (c × c))‖) :=
      ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
    have h3 : ‖X * M - 1‖ = ‖matrixToEuclidean (1 : Matrix c c 𝕜) - matrixToEuclidean (X * M)‖ := by
      rw [hnorm, ← map_sub, ← norm_neg, ← map_neg, neg_sub]
    calc patternError M S
        = ⨅ x : attainableProducts M S,
            ‖matrixToEuclidean (1 : Matrix c c 𝕜) - (x : EuclideanSpace 𝕜 (c × c))‖ := hmin
      _ ≤ ‖matrixToEuclidean (1 : Matrix c c 𝕜) - matrixToEuclidean (X * M)‖ :=
          ciInf_le hb ⟨matrixToEuclidean (X * M), hw⟩
      _ = ‖X * M - 1‖ := h3.symm
  have key2 : ∀ S : Finset (c × r), ∃ X : Matrix c r 𝕜, X ∈ supportedMatrices S ∧ ‖X * M - 1‖ = patternError M S := by
    intro S
    have hp := Submodule.starProjection_apply_mem (attainableProducts M S)
      (matrixToEuclidean (1 : Matrix c c 𝕜))
    obtain ⟨X, hX, hXe⟩ := Submodule.mem_map.1 hp
    refine ⟨X, hX, ?_⟩
    simp only [patternError]
    rw [hnorm, ← norm_neg, ← map_neg, neg_sub, map_sub]
    congr 2
    try simpa [hmul] using hXe
  have hsupp : ∀ (X : Matrix c r 𝕜) (S : Finset (c × r)), X ∈ supportedMatrices S →
      (matrixSupport X).card ≤ S.card := by
    intro X S hX
    apply Finset.card_le_card
    intro ij hij
    simp only [matrixSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    by_contra h
    exact hij (hX ij h)
  have hself : ∀ X : Matrix c r 𝕜, X ∈ supportedMatrices (matrixSupport X) := by
    intro X ij hij
    simp only [matrixSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hij
    exact hij
  have hallow : ∀ S : Finset (c × r), S ∈ allowedPatterns ob ↔ S.card ≤ ob := by
    intro S; simp [allowedPatterns]
  have hne : (allowedPatterns (r := r) (c := c) ob).Nonempty := ⟨∅, by simp [allowedPatterns]⟩
  obtain ⟨S0, hS0, hmin0⟩ := Finset.exists_mem_eq_inf' hne (patternError M)
  have hbest : bestError M ob = patternError M S0 := by
    unfold bestError
    exact hmin0
  have hle : ∀ S ∈ allowedPatterns ob, bestError M ob ≤ patternError M S := by
    intro S hS
    unfold bestError
    exact Finset.inf'_le _ hS
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨X, hXs, hXe⟩
    exact (hle _ ((hallow _).2 hXs)).trans ((key1 X _ (hself X)).trans hXe)
  · intro h
    rw [hbest] at h
    obtain ⟨X, hX, hXe⟩ := key2 S0
    exact ⟨X, (hsupp X S0 hX).trans ((hallow S0).1 hS0), hXe ▸ h⟩
  · rintro ⟨X, hXs, hXe⟩
    exact (hle _ ((hallow _).2 hXs)).trans_lt ((key1 X _ (hself X)).trans_lt hXe)
  · intro h
    rw [hbest] at h
    obtain ⟨X, hX, hXe⟩ := key2 S0
    exact ⟨X, (hsupp X S0 hX).trans ((hallow S0).1 hS0), hXe ▸ h⟩
