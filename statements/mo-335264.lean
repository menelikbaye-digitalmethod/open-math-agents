import Mathlib

namespace OMA.S_mo_335264

abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Endpoints are included in the walk, but are not counted as extrema. -/
noncomputable def minima (h : Point → ℝ) : List Point → ℕ
  | a :: b :: c :: rest =>
    (if h b < h a ∧ h b < h c then 1 else 0) + minima h (b :: c :: rest)
  | _ => 0

/-- Vertices of an arc closed by the chord from its last point to its first. -/
def cut (x y : Point) (vertices : List Point) := x :: (vertices ++ [y])

def edges (v : List Point) := v.zip (v.rotateLeft 1)

def trace (v : List Point) : Set Point :=
  {z | ∃ e ∈ edges v, z ∈ segment ℝ e.1 e.2}

noncomputable def triangle : List Point :=
  [0, EuclideanSpace.single (0 : Fin 3) (1 : ℝ), EuclideanSpace.single (1 : Fin 3) (1 : ℝ)]

/-- A simple closed spatial polygon of nontrivial knot type. -/
def knotted (v : List Point) : Prop :=
  3 ≤ v.length ∧ v.Nodup ∧
  (∀ e ∈ edges v, ∀ f ∈ edges v, e ≠ f →
    ∀ z ∈ segment ℝ e.1 e.2, z ∈ segment ℝ f.1 f.2 →
      (z = e.1 ∨ z = e.2) ∧ (z = f.1 ∨ z = f.2)) ∧
  ¬ ∃ H : Point ≃ₜ Point, H '' trace v = trace triangle

theorem main : ∀ (h : Point →ₗ[ℝ] ℝ) (t : ℝ) (x y : Point) (lo hi : List Point),
    knotted (lo ++ hi) → ((lo ++ hi).map h).Nodup →
    x ≠ y → h x = t → h y = t →
    x ∈ openSegment ℝ (hi.getLastD x) (lo.headD x) →
    y ∈ openSegment ℝ (lo.getLastD y) (hi.headD y) →
    (∀ z ∈ lo, h z < t) → (∀ z ∈ hi, t < h z) →
    minima h (cut x y lo) = 2 →
    minima (fun z => -h z) (cut x y lo) = 1 →
    3 ≤ minima h (cut x y lo) + minima h (cut y x hi) →
    ∀ piece : List Point, (piece = cut x y lo ∨ piece = cut y x hi) →
      knotted piece → piece.length < (lo ++ hi).length := by sorry

end OMA.S_mo_335264
