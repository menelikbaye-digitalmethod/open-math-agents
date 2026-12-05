import Mathlib

/-!
# The proposed three-dimensional analogue of Vogt's theorem

Source: Sunayana Ghosh, https://mathoverflow.net/questions/110304 .
The author uses the Frenet binormal as the normal to the stated tangent
(osculating) plane. For a nonzero chord and unit binormal, the sine of the
unsigned angle to that plane is the absolute normal component of the chord
divided by its length. Thus comparing angles or testing equality compares
these absolute components: both angles are in [0,π/2] and the chord is shared.
A regular arclength curve is specified by its velocity T and orthonormal
Frenet frame, so its endpoint displacement is the integral of T. The Frenet
equations use the usual signed torsion. Positive curvature is implicit in
the use of these planes. A circular helix is intrinsically characterized by
constant curvature and torsion (including a circle at zero torsion).
-/

namespace OMA.S_mo_110304

abbrev V := Fin 3 → ℝ

def dot (v w : V) := ∑ i, v i * w i

def cross (v w : V) : V := ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2,
  v 0 * w 1 - v 1 * w 0]

noncomputable def chord (L : ℝ) (T : ℝ → V) : V := fun i => ∫ s in (0 : ℝ)..L, T s i

/-- Coordinate Frenet equations on an arclength interval; the curve itself
is the primitive of T (translation does not affect the question). -/
def Frenet (L : ℝ) (T N B : ℝ → V) (κ τ : ℝ → ℝ) : Prop :=
  ∀ s ∈ Set.Icc 0 L,
    0 < κ s ∧ dot (T s) (T s) = 1 ∧ dot (N s) (N s) = 1 ∧ dot (T s) (N s) = 0 ∧
    B s = cross (T s) (N s) ∧ ∀ i,
    HasDerivAt (fun t => T t i) (κ s * N s i) s ∧
    HasDerivAt (fun t => N t i) (-κ s * T s i + τ s * B s i) s ∧
    HasDerivAt (fun t => B t i) (-τ s * N s i) s

theorem main : ∀ (L : ℝ) (T N B : ℝ → V) (κ τ : ℝ → ℝ),
    0 < L → Frenet L T N B κ τ → MonotoneOn κ (Set.Icc 0 L) →
    MonotoneOn τ (Set.Icc 0 L) → chord L T ≠ 0 →
    |dot (B 0) (chord L T)| ≤ |dot (B L) (chord L T)| ∧
    (|dot (B 0) (chord L T)| = |dot (B L) (chord L T)| →
      ∀ s ∈ Set.Icc 0 L, κ s = κ 0 ∧ τ s = τ 0) := by
  sorry

end OMA.S_mo_110304
