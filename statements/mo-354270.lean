import Mathlib

/-!
# Reconstructing compact triangulated manifolds from skeleta

Source: https://mathoverflow.net/questions/354270
Credit: @romechenko

Dancis's reconstruction theorem gives the upper bound
`floor(n / 2) + 1` for compact manifolds without boundary. The lower
bound in odd dimensions uses boundaries of distinct neighborly
simplicial polytopes with the same number of vertices. In the next
even dimension their suspensions give the same lower bound. The bounds coincide in odd dimensions at
least three. They give adjacent bounds in even dimensions at least
four.
-/

namespace OMA.S_mo_354270

abbrev Complex (m : ℕ) := Finset (Fin m) → Prop

def PureComplex {m : ℕ} (X : Complex m) (n : ℕ) : Prop :=
  X ∅ ∧ (∀ i, X {i}) ∧
    (∀ s t, s ⊆ t → X t → X s) ∧
    (∃ s, X s ∧ s.card = n + 1) ∧
    (∀ s, X s → ∃ t, X t ∧ t.card = n + 1 ∧ s ⊆ t)

noncomputable def realization {m : ℕ} (X : Complex m) : Set (Fin m → ℝ) := by
  classical
  exact {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧ X (Finset.univ.filter fun v => x v ≠ 0)}

def IsClosedManifold {m : ℕ} (X : Complex m) (n : ℕ) : Prop :=
  PureComplex X n ∧ CompactSpace ↥(realization X) ∧
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥(realization X))

def Iso {a b : ℕ} (X : Complex a) (Y : Complex b) : Prop :=
  ∃ e : Fin a ≃ Fin b, ∀ s, X s ↔ Y (s.map e.toEmbedding)

def SkeletonIso {a b : ℕ} (X : Complex a) (Y : Complex b) (k : ℕ) : Prop :=
  ∃ e : Fin a ≃ Fin b, ∀ s : Finset (Fin a), s.card ≤ k + 1 →
    (X s ↔ Y (s.map e.toEmbedding))

abbrev Sphere (n : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

theorem main :
    (∀ (n a b : ℕ) (X : Complex a) (Y : Complex b), 1 ≤ n →
      IsClosedManifold X n → IsClosedManifold Y n →
      SkeletonIso X Y (n / 2 + 1) → Iso X Y) ∧
    (∀ n : ℕ, 3 ≤ n →
      ∃ (m : ℕ) (X Y : Complex m),
        PureComplex X n ∧ PureComplex Y n ∧
        Nonempty (↥(realization X) ≃ₜ Sphere n) ∧
        Nonempty (↥(realization Y) ≃ₜ Sphere n) ∧
        SkeletonIso X Y ((n + 1) / 2 - 1) ∧ ¬ Iso X Y) := by
  sorry

end OMA.S_mo_354270
