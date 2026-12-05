import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# Symmetry group and irreducible representation
Source: https://mathoverflow.net/questions/319139

For a bounded subset of real Euclidean space whose full isometry group fixes the
origin, characterize irreducibility of the complexified action by its real
commutant. For convex polytopes, regularity is flag transitivity. Facets are the
supporting faces that affinely span their supporting hyperplanes, and a
full-dimensional convex polytope is presented as a finite convex hull and as the
intersection of its facet halfspaces. Semiregularity means vertex transitivity
and regularity of the facets with their intrinsic Euclidean metrics. In dimension
three, the regular facet condition is expressed by equally spaced vertices on a
circle. The
statement gives an affirmative answer for regular polytopes, a counterexample
for semiregular polytopes, and a sufficient condition using incident
vertex–facet pairs.
-/

namespace OMA.S_mo_319139

open Set
open scoped InnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev V (n : ℕ) := EuclideanSpace ℂ (Fin n)

def realPart {n : ℕ} (z : V n) : E n := WithLp.toLp 2 (fun i => (z i).re)
def imagPart {n : ℕ} (z : V n) : E n := WithLp.toLp 2 (fun i => (z i).im)
def assemble {n : ℕ} (x y : E n) : V n := WithLp.toLp 2 (fun i => ⟨x i, y i⟩)

noncomputable def complexAction {n : ℕ} (g : E n ≃ₗᵢ[ℝ] E n) (z : V n) : V n :=
  assemble (g (realPart z)) (g (imagPart z))

def Preserves {n : ℕ} (S : Set (E n)) (g : E n ≃ₗᵢ[ℝ] E n) : Prop :=
  g '' S = S

def FixesOrigin {n : ℕ} (S : Set (E n)) : Prop :=
  ∀ g : E n ≃ᵃⁱ[ℝ] E n, g '' S = S → g 0 = 0

def IrreducibleAction {n : ℕ} (S : Set (E n)) : Prop :=
  0 < n ∧ ∀ W : Submodule ℂ (V n),
    (∀ g, Preserves S g → ∀ z ∈ W, complexAction g z ∈ W) → W = ⊥ ∨ W = ⊤

def ScalarCommutant {n : ℕ} (S : Set (E n)) : Prop :=
  ∀ T : E n →ₗ[ℝ] E n,
    (∀ g, Preserves S g → ∀ x, T (g x) = g (T x)) → ∃ r : ℝ, ∀ x, T x = r • x

def SupportingFacet {n : ℕ} (S : Set (E n)) (u : E n) (b : ℝ) : Prop :=
  u ≠ 0 ∧ (∀ x ∈ S, ⟪u, x⟫_ℝ ≤ b) ∧
  (affineSpan ℝ {x ∈ S | ⟪u, x⟫_ℝ = b} : Set (E n)) = {x | ⟪u, x⟫_ℝ = b}

def IsFacet {n : ℕ} (S F : Set (E n)) : Prop :=
  ∃ u b, SupportingFacet S u b ∧ F = {x ∈ S | ⟪u, x⟫_ℝ = b}

def FullPolytope {n : ℕ} (S : Set (E n)) : Prop :=
  (∃ A : Finset (E n), S = convexHull ℝ (A : Set (E n))) ∧
  (interior S).Nonempty ∧
  S = {x | ∀ u b, SupportingFacet S u b → ⟪u, x⟫_ℝ ≤ b}

def IsFlag {n : ℕ} (S : Set (E n)) (C : Set (Set (E n))) : Prop :=
  C ⊆ {F | Convex ℝ F ∧ IsExtreme ℝ S F} ∧
  IsChain (· ⊆ ·) C ∧
  ∀ D, D ⊆ {F | Convex ℝ F ∧ IsExtreme ℝ S F} → IsChain (· ⊆ ·) D → C ⊆ D → D ⊆ C

def FlagTransitive {n : ℕ} (S : Set (E n)) : Prop :=
  ∀ C D, IsFlag S C → IsFlag S D →
    ∃ g : E n ≃ᵃⁱ[ℝ] E n, g '' S = S ∧ (fun F => g '' F) '' C = D

def RegularPolygon {n : ℕ} (F : Set (E n)) : Prop :=
  ∃ (m : ℕ) (c u v : E n), 3 ≤ m ∧ u ≠ 0 ∧ ‖u‖ = ‖v‖ ∧ ⟪u, v⟫_ℝ = 0 ∧
    F = convexHull ℝ (range (fun j : Fin m =>
      c + Real.cos (2 * Real.pi * j.val / m) • u + Real.sin (2 * Real.pi * j.val / m) • v))

def Semiregular {n : ℕ} (S : Set (E n)) : Prop :=
  (∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ,
    ∃ g : E n ≃ᵃⁱ[ℝ] E n, g '' S = S ∧ g x = y) ∧
  ∀ F, IsFacet S F → if n = 3 then RegularPolygon F else FlagTransitive F

def VertexFacetTransitive {n : ℕ} (S : Set (E n)) : Prop :=
  ∀ F F', IsFacet S F → IsFacet S F' →
    ∀ x ∈ F.extremePoints ℝ, ∀ y ∈ F'.extremePoints ℝ,
      ∃ g : E n ≃ₗᵢ[ℝ] E n, Preserves S g ∧ g '' F = F' ∧ g x = y

def NontrivialSymmetry {n : ℕ} (S : Set (E n)) : Prop :=
  ∃ g : E n ≃ₗᵢ[ℝ] E n, Preserves S g ∧ g ≠ 1

theorem main :
    (∀ (n : ℕ) (S : Set (E n)), Bornology.IsBounded S → FixesOrigin S →
      (IrreducibleAction S ↔ 0 < n ∧ ScalarCommutant S)) ∧
    (∀ (n : ℕ) (S : Set (E n)), 1 < n → Bornology.IsBounded S → FixesOrigin S →
      NontrivialSymmetry S → Submodule.span ℝ S = ⊤ → FullPolytope S →
      (FlagTransitive S → IrreducibleAction S) ∧
      (VertexFacetTransitive S → IrreducibleAction S)) ∧
    (∃ (n : ℕ) (S : Set (E n)), 1 < n ∧ Bornology.IsBounded S ∧ FixesOrigin S ∧
      NontrivialSymmetry S ∧ Submodule.span ℝ S = ⊤ ∧ FullPolytope S ∧
      Semiregular S ∧ ¬ IrreducibleAction S) := by sorry

end OMA.S_mo_319139
