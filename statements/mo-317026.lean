import Mathlib

/-!
# Volumes for perfect matchings in bipartite graphs

Source: https://mathoverflow.net/questions/317026
Credit: Turbo (MathOverflow question); uses Kasteleyn signing.

For a planar graph use the signed biadjacency matrix as a linear map
on the unit cube. The volume of its image counts perfect matchings.
In a surface determinant formula, replace each determinant by the
signed volume of its own cube image and use the original coefficients.
-/

namespace OMA.S_mo_317026

open MeasureTheory

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Edges (n : ℕ) := Fin n → Fin n → Bool
abbrev Point := ℝ × ℝ

def interval : Set ℝ := Set.Icc 0 1

def HasPlanarDrawing {n : ℕ} (E : Edges n) : Prop :=
  ∃ pos : Fin n ⊕ Fin n → Point, Function.Injective pos ∧
    ∃ arc : Fin n → Fin n → ℝ → Point,
      (∀ i j, E i j = true →
        ContinuousOn (arc i j) interval ∧ Set.InjOn (arc i j) interval ∧
        arc i j 0 = pos (Sum.inl i) ∧ arc i j 1 = pos (Sum.inr j) ∧
        ∀ v, v ≠ Sum.inl i → v ≠ Sum.inr j → pos v ∉ (arc i j '' interval)) ∧
      (∀ i j k l, E i j = true → E k l = true → (i, j) ≠ (k, l) →
        Disjoint (arc i j '' Set.Ioo 0 1) (arc k l '' Set.Ioo 0 1))

noncomputable def matchingCount {n : ℕ} (E : Edges n) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // ∀ i, E i (σ i) = true}

def IsSigning {n : ℕ} (E : Edges n) (M : Mat n) : Prop :=
  ∀ i j, |M i j| = if E i j then 1 else 0

noncomputable def cubeVolume {n : ℕ} (M : Mat n) : ℝ :=
  (volume (M.mulVec '' Set.Icc (0 : Fin n → ℝ) 1)).toReal

noncomputable def orientedVolume {n : ℕ} (M : Mat n) : ℝ :=
  if 0 ≤ M.det then cubeVolume M else -cubeVolume M

theorem main :
    (∀ (n : ℕ) (E : Edges n), HasPlanarDrawing E →
      ∃ M : Mat n, IsSigning E M ∧ cubeVolume M = (matchingCount E : ℝ)) ∧
    (∀ (n k : ℕ) (E : Edges n) (M : Fin k → Mat n) (weight : Fin k → ℝ),
      (∀ i, IsSigning E (M i)) →
      (∑ i, weight i * (M i).det) = (matchingCount E : ℝ) →
      (∑ i, weight i * orientedVolume (M i)) = (matchingCount E : ℝ)) := by
  sorry

end OMA.S_mo_317026
