import Mathlib

/-!
# Minimal volume and smooth structures on four-manifolds

Source: https://mathoverflow.net/questions/19974
Credit: @Katsurado

For sufficiently large k, is the standard smoothing of
k(S² × S²) # (k+1)(S¹ × S³) the only one with zero minimal volume?
The size qualifier follows the question. Volume zero is an infimum over metrics.

A compact Riemannian four-manifold embeds smoothly and isometrically in ℝ⁴⁶
by Nash's compact smooth embedding theorem (Ann. of Math. 63 (1956), Theorem 2).
Thus the full range of metrics on a given smoothing can be represented by the
induced metrics on its diffeomorphic embedded copies. Four-dimensional Hausdorff
measure there is the Riemannian volume up to a fixed positive normalization.
-/

open Set MeasureTheory
open scoped ContDiff BigOperators

namespace OMA.S_mo_19974

abbrev Ambient := EuclideanSpace ℝ (Fin 46)
abbrev Param := EuclideanSpace ℝ (Fin 4)

def relativelyOpen (S V : Set Ambient) : Prop :=
  ∃ O : Set Ambient, IsOpen O ∧ V = S ∩ O

/-- A coordinate patch parametrized by all of ℝ⁴. Any open coordinate ball
can be parametrized this way. -/
def chart (S : Set Ambient) (c : Param → Ambient) : Prop :=
  ContDiff ℝ ∞ c ∧ Topology.IsEmbedding c ∧
    (∀ z, Function.Injective (fderiv ℝ c z)) ∧ relativelyOpen S (range c)

def closedFour (S : Set Ambient) : Prop :=
  IsCompact S ∧ ∀ x ∈ S, ∃ c, chart S c ∧ c 0 = x

/-- Smoothness on an embedded manifold is equivalent to the existence of
local smooth extensions to the ambient space. -/
def smoothOnSet (S : Set Ambient) (f : Ambient → Ambient) : Prop :=
  ∀ x ∈ S, ∃ O : Set Ambient, IsOpen O ∧ x ∈ O ∧
    ∃ F : Ambient → Ambient, ContDiffOn ℝ ∞ F O ∧ EqOn F f (S ∩ O)

def diffeoOnto (f : Ambient → Ambient) (S T : Set Ambient) : Prop :=
  MapsTo f S T ∧ smoothOnSet S f ∧ ∃ g : Ambient → Ambient,
    MapsTo g T S ∧ smoothOnSet T g ∧ (∀ x ∈ S, g (f x) = x) ∧
      ∀ y ∈ T, f (g y) = y

def diffeomorphic (S T : Set Ambient) : Prop :=
  ∃ f, diffeoOnto f S T

/-- The product of unit spheres in the first d and the next 6−d coordinates.
The two cases used below are S² × S² and S¹ × S³. -/
def sphereProduct (d : ℕ) : Set Ambient :=
  {x | (∑ i : Fin 46, if i.val < d then (x i)^2 else 0) = 1 ∧
       (∑ i : Fin 46, if d ≤ i.val ∧ i.val < 6 then (x i)^2 else 0) = 1 ∧
       ∀ i : Fin 46, 6 ≤ i.val → x i = 0}

/-- Delete closed unit balls in smooth coordinates. The two open complements
cover the sum, with precisely the identifications u ↔ 2u/‖u‖² for 1<‖u‖<2.
This reverses the radius and interchanges the two boundary radii. -/
def connectedSum (S T M : Set Ambient) : Prop :=
  closedFour M ∧ ∃ (c d : Param → Ambient), chart S c ∧ chart T d ∧
    let U := S \ (c '' Metric.closedBall 0 1)
    let V := T \ (d '' Metric.closedBall 0 1)
    ∃ f g : Ambient → Ambient,
      relativelyOpen M (f '' U) ∧ relativelyOpen M (g '' V) ∧
      diffeoOnto f U (f '' U) ∧ diffeoOnto g V (g '' V) ∧
      M = (f '' U) ∪ (g '' V) ∧
      ∀ x ∈ U, ∀ y ∈ V, f x = g y ↔
        ∃ u : Param, 1 < ‖u‖ ∧ ‖u‖ < 2 ∧ x = c u ∧ y = d ((2 / ‖u‖^2) • u)

/-- Start with S¹ × S³. At each step add one copy of each product.
The sphere products admit orientation reversal, so chart orientations give
the same unoriented diffeomorphism type. -/
def standardModel : ℕ → Set Ambient → Prop
  | 0, S => S = sphereProduct 2
  | k + 1, S => ∃ T U, standardModel k T ∧
      connectedSum T (sphereProduct 3) U ∧ connectedSum U (sphereProduct 2) S

/-- The ambient second derivative splits into tangent and normal components.
This predicate selects its normal component, the second fundamental form. -/
def secondFundamental (c : Param → Ambient) (v w : Param) (n : Ambient) : Prop :=
  (∃ t : Param, fderiv ℝ (fderiv ℝ c) 0 v w = fderiv ℝ c 0 t + n) ∧
    ∀ t : Param, inner ℝ n (fderiv ℝ c 0 t) = 0

/-- Gauss's equation on each orthonormal tangent pair. Coordinates need not
be orthonormal: the conditions refer to their images under the derivative. -/
def boundedCurvature (S : Set Ambient) : Prop :=
  ∀ (c : Param → Ambient), chart S c → ∀ v w : Param,
    ‖fderiv ℝ c 0 v‖ = 1 → ‖fderiv ℝ c 0 w‖ = 1 →
    inner ℝ (fderiv ℝ c 0 v) (fderiv ℝ c 0 w) = 0 → ∀ a b h : Ambient,
    secondFundamental c v v a → secondFundamental c w w b →
    secondFundamental c v w h → |inner ℝ a b - inner ℝ h h| ≤ 1

def zeroMinimalVolume (S : Set Ambient) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : Set Ambient, closedFour T ∧ diffeomorphic S T ∧
    boundedCurvature T ∧ Measure.hausdorffMeasure 4 T < ENNReal.ofReal ε

theorem main : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ X Y : Set Ambient,
    standardModel k X → closedFour Y → Nonempty (Y ≃ₜ X) →
    zeroMinimalVolume Y → diffeomorphic Y X := by
  sorry

end OMA.S_mo_19974
