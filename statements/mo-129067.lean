import Mathlib

namespace OMA.S_mo_129067

universe u

abbrev Mat (K : Type u) (n : ℕ+) := Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) K

/-- Repeat a matrix along the identity factor, with the usual row-major ordering. -/
def amplify {K : Type u} [Field K] {n : ℕ+} (k : ℕ+) (A : Mat K n) : Mat K (n * k) :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kronecker A (1 : Mat K k))

noncomputable def rankDist {K : Type u} [Field K] {n : ℕ+} (A B : Mat K n) : ℝ :=
  ((A - B).rank : ℝ) / (n : ℕ)

/-- Both left and right multiplication by this matrix preserve rank distance. -/
def TwoSidedIsometry {K : Type u} [Field K] {n : ℕ+} (U : Mat K n) : Prop :=
  ∀ A B : Mat K n, rankDist (U * A) (U * B) = rankDist A B ∧
    rankDist (A * U) (B * U) = rankDist A B

/-- The normalized rank completion is a complete topological ring containing the
compatible matrix rings as a dense union. Its idempotents realize every real
rank from zero to one, extending the rational normalized ranks at finite stages. -/
theorem main : ∀ (K : Type u) [Field K],
    (∀ (n k : ℕ+) (A B : Mat K n),
      rankDist (amplify k A) (amplify k B) = rankDist A B) ∧
    (∀ (n : ℕ+) (A : Mat K n), ∃ (V U : (Mat K n)ˣ) (d : Fin (n : ℕ) → K),
      A = V.val * Matrix.diagonal d * U.val ∧
      TwoSidedIsometry V.val ∧ TwoSidedIsometry U.val) ∧
    ∃ (C : Type u) (_ : Ring C) (_ : MetricSpace C) (_ : CompleteSpace C)
      (_ : IsTopologicalRing C) (ι : ∀ n : ℕ+, Mat K n →+* C),
      (∀ (n k : ℕ+) (A : Mat K n), ι (n * k) (amplify k A) = ι n A) ∧
      (∀ (n : ℕ+) (A B : Mat K n), dist (ι n A) (ι n B) = rankDist A B) ∧
      Dense (⋃ n : ℕ+, Set.range (ι n)) ∧
      (∀ (u : Cˣ) (x y : C), dist (u.val * x) (u.val * y) = dist x y ∧
        dist (x * u.val) (y * u.val) = dist x y) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (n : ℕ+) (A : Mat K n),
        0 < dist (ι n A) 0 ∧ dist (ι n A) 0 < ε) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ e : C, e * e = e ∧ dist e 0 = t) := by sorry

end OMA.S_mo_129067
