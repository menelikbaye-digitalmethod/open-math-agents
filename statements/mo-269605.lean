import Mathlib

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Matrix

namespace OMA.S_mo_269605

abbrev Vec (n : ℕ) := Fin (n + 2) → ℝ
abbrev Tag (n : ℕ) := ((Fin (n + 2) → Bool) ⊕ Bool)
abbrev Square (n : ℕ) := Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ

def signBit (b : Bool) : ℝ := if b then 1 else -1

def vertex (n : ℕ) (L : ℝ) : Tag n → Vec n :=
  Sum.elim (fun b i => signBit (b i)) (fun b => Pi.single 0 (L * signBit b))

def body (n : ℕ) (L : ℝ) : Set (Vec n) :=
  convexHull ℝ (Set.range (vertex n L))

def admissible (n : ℕ) (L : ℝ) : Set (Square n) :=
  { T | ∀ v : Vec n, (∑ i, (v i)^2) ≤ 1 → T *ᵥ v ∈ body n L }

/-- Maximizing absolute determinant maximizes the volume of the image of the unit ball. -/
noncomputable def john (n : ℕ) (L : ℝ) (T : Square n) : Prop :=
  T ∈ admissible n L ∧ IsMaxOn (fun A : Square n => |A.det|) (admissible n L) T

def cubeTag {n : ℕ} (t : Tag n) : Prop :=
  ∃ b : Fin (n + 2) → Bool, t = Sum.inl b

noncomputable def sampleMean {Ω : Type*} (m : ℕ) (f : Ω → ℝ) (ω : Fin m → Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j, f (ω j)

/-- Coordinate sample means have the independent-sampling variance law. Two polytopes can
agree on all ordinary-vertex samples while their John volumes differ by an arbitrary factor. -/
theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : Ω → ℝ), MemLp f 2 μ → ∀ m : ℕ, 0 < m →
      (∫ ω, sampleMean m f ω ∂Measure.pi (fun _ : Fin m => μ)) = ∫ x, f x ∂μ ∧
      variance (sampleMean m f) (Measure.pi (fun _ : Fin m => μ)) = variance f μ / m) ∧
    (∀ n L, 1 < L →
      Function.Injective (vertex n L) ∧
      (body n L).extremePoints ℝ = Set.range (vertex n L) ∧
      (∀ i, ∑ t : Tag n, vertex n L t i = 0) ∧
      (∀ x ∈ body n L, -x ∈ body n L) ∧
      (∀ (T : Square n) (a : Vec n),
        (∀ v : Vec n, (∑ i, (v i)^2) ≤ 1 → a + T *ᵥ v ∈ body n L) →
        T ∈ admissible n L) ∧
      ∃ T, john n L T) ∧
    (∀ n (factor : ℝ), 1 ≤ factor → ∃ L > 1, ∀ T S,
      john n L T → john n 2 S → factor * |S.det| < |T.det|) ∧
    (∀ n m, Nat.card {ω : Fin m → Tag n // ∀ j, cubeTag (ω j)} =
      (2 ^ (n + 2)) ^ m ∧ Fintype.card (Fin m → Tag n) = (2 ^ (n + 2) + 2) ^ m ∧
      ∀ (L L' : ℝ) (ω : Fin m → Tag n), (∀ j, cubeTag (ω j)) →
        (fun j => vertex n L (ω j)) = fun j => vertex n L' (ω j)) := by
  sorry

end OMA.S_mo_269605
