import Mathlib

/-!
# Facets of the convex hull of well-separated convex bodies

Source: https://mathoverflow.net/questions/291812
Credit: @romechenko

The separation hypothesis is imposed on each partition of the entire
family. Radon's theorem bounds the size of such a family. Supporting
transversals for the selected bodies use the well-separated geometry of
Bárány, Hubard and Jerónimo (https://arxiv.org/abs/1010.6279).
-/

namespace OMA.S_mo_291812

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def hullOf {n m : ℕ} (K : Fin m → Set (Space n)) (I : Set (Fin m)) : Set (Space n) :=
  convexHull ℝ (⋃ i : I, K i.val)

def IsWellSeparated {n m : ℕ} (K : Fin m → Set (Space n)) : Prop :=
  ∀ I : Set (Fin m), Disjoint (hullOf K I) (hullOf K Iᶜ)

/-- A supporting hyperplane can be chosen to meet any prescribed n bodies
in affinely independent points. Its intersection with the full hull is
therefore an exposed face of dimension n−1. -/
theorem main :
    ∀ (n m : ℕ) (K : Fin m → Set (Space n)), 0 < n → n ≤ m →
      (∀ i : Fin m, Convex ℝ (K i) ∧ IsCompact (K i) ∧ (interior (K i)).Nonempty) →
      IsWellSeparated K →
      m ≤ n + 1 ∧
      ∀ e : Fin n ↪ Fin m,
        ∃ (L : Space n →L[ℝ] ℝ) (c : ℝ) (q : Fin n → Space n), L ≠ 0 ∧
          (∀ x ∈ hullOf K Set.univ, L x ≤ c) ∧
          (∀ i : Fin n, q i ∈ K (e i) ∧ L (q i) = c) ∧
          AffineIndependent ℝ q ∧
          Module.finrank ℝ
            (affineSpan ℝ (hullOf K Set.univ ∩ {x | L x = c})).direction = n - 1 := by
  sorry

end OMA.S_mo_291812
