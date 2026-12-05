import Mathlib

namespace OMA.S_arxiv_2509_12902

open MeasureTheory
open scoped BigOperators MatrixGroups

abbrev Plane := ℝ × ℝ
abbrev SLTwo := SL(2, ℝ)

def upperHalfPlane : Set Plane := {z | 0 < z.2}

/-- The Möbius action in upper-half-plane coordinates. -/
noncomputable def mobius (g : SLTwo) (z : Plane) : Plane :=
  let w : ℂ := ⟨z.1, z.2⟩
  let image := ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) /
    ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))
  (image.re, image.im)

def IsDiagonal (g : SLTwo) : Prop :=
  g 0 1 = 0 ∧ g 1 0 = 0

def IsCentralSign (g : SLTwo) : Prop :=
  IsDiagonal g ∧ |g 0 0| = 1

/-- The inverse image in SL(2,ℝ) of a discrete, cocompact, torsion-free
subgroup of PSL(2,ℝ). Discreteness is expressed at the identity. -/
def IsSurfaceGroup (Γ : Subgroup SLTwo) : Prop :=
  (∀ g : SLTwo, IsCentralSign g → g ∈ Γ) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∀ g : Γ,
    (∀ i j : Fin 2, |g.val i j - (1 : SLTwo) i j| < δ) → g = 1) ∧
  (∀ (g : Γ) (m : ℕ), 0 < m → IsCentralSign (g.val ^ m) → IsCentralSign g.val) ∧
  ∃ K : Set Plane, IsCompact K ∧ K ⊆ upperHalfPlane ∧
    ∀ z ∈ upperHalfPlane, ∃ g : Γ, mobius g.val z ∈ K

def IsFundamentalDomain (Γ : Subgroup SLTwo) (D : Set Plane) : Prop :=
  D ⊆ upperHalfPlane ∧ MeasurableSet D ∧
  ∀ z ∈ upperHalfPlane, ∃! w : Plane, w ∈ D ∧ ∃ g : Γ, mobius g.val z = w

/-- The full stabilizer of the imaginary axis in the lifted group.
Its projective generator has eigenvalues exp(L/2), exp(-L/2), where L
is the length of the primitive closed geodesic. -/
def IsGeodesicStabilizer (Γ : Subgroup SLTwo) (H : Subgroup ↥Γ) (L : ℝ) : Prop :=
  0 < L ∧ (∀ g : Γ, g ∈ H ↔ IsDiagonal g.val) ∧
  ∀ g : SLTwo, g ∈ Γ ∧ IsDiagonal g ↔
    IsDiagonal g ∧ ∃ j : ℤ, |g 0 0| = Real.exp ((j : ℝ) * L / 2)

def arcInvariant (g : SLTwo) : ℝ :=
  |g 0 0 * g 1 1 + g 0 1 * g 1 0|

/-- The double-coset count in Section 1. Using the inverse-image groups
preserves the projective double cosets because the stabilizer contains
both lifts of the identity. The bound is independent of the representative. -/
noncomputable def arcCount {Γ : Subgroup SLTwo} (H : Subgroup ↥Γ) (X : ℝ) : ℕ :=
  Nat.card {q : DoubleCoset.Quotient (H : Set ↥Γ) (H : Set ↥Γ) //
    ∃ g ∈ DoubleCoset.quotToDoubleCoset H H q, arcInvariant g.val < X}

noncomputable def hyperbolicLaplacian (f : Plane → ℝ) (z : Plane) : ℝ :=
  -(z.2 ^ 2) * (iteratedDeriv 2 (fun x => f (x, z.2)) z.1 +
    iteratedDeriv 2 (fun y => f (z.1, y)) z.2)

def IsMaassForm (Γ : Subgroup SLTwo) (D : Set Plane) (s : ℝ) (f : Plane → ℝ) :
    Prop :=
  ContDiffOn ℝ ⊤ f upperHalfPlane ∧
  (∀ g : Γ, ∀ z ∈ upperHalfPlane, f (mobius g.val z) = f z) ∧
  IntegrableOn (fun z : Plane => f z ^ 2 / z.2 ^ 2) D ∧
  ∀ z ∈ upperHalfPlane, hyperbolicLaplacian f z = s * (1 - s) * f z

/-- The finite orthonormal eigenbasis for eigenvalues below 1/4, with
multiplicity. The quotient inner product is integrated on a fundamental
domain against dx dy / y². -/
def IsSmallSpectralBasis (Γ : Subgroup SLTwo) (D : Set Plane) {k : ℕ}
    (s : Fin k → ℝ) (u : Fin k → Plane → ℝ) : Prop :=
  (∀ j, 1 / 2 < s j ∧ s j ≤ 1 ∧ IsMaassForm Γ D (s j) (u j)) ∧
  (∀ i j, (∫ z in D, u i z * u j z / z.2 ^ 2) = if i = j then 1 else 0) ∧
  ∀ (a : ℝ) (f : Plane → ℝ), 1 / 2 < a → a ≤ 1 → IsMaassForm Γ D a f →
    ∃ c : Fin k → ℝ, (∀ j, s j ≠ a → c j = 0) ∧
      ∀ z ∈ upperHalfPlane, f z = ∑ j : Fin k, c j * u j z

/-- The unit-speed imaginary-axis parameterization is t ↦ i exp(t). -/
noncomputable def geodesicPeriod (L : ℝ) (f : Plane → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..L, f (0, Real.exp t)

noncomputable def gammaFactor (s : ℝ) : ℝ :=
  Real.pi / 2 * (Real.Gamma (s + 1 / 2) * Real.Gamma ((s + 1) / 2) /
    Real.Gamma (s / 2) ^ 3) * (4 / (s * (2 * s - 1)))

noncomputable def spectralMainTerm {k : ℕ} (L X : ℝ)
    (s : Fin k → ℝ) (u : Fin k → Plane → ℝ) : ℝ :=
  ∑ j : Fin k, 2 / Real.pi * gammaFactor (s j) *
    (geodesicPeriod L (u j)) ^ 2 * Real.rpow X (s j)

/-- Conjecture 1.6 of Lekkas and Petridis, *A relative trace formula and
counting geodesic arcs in the hyperbolic plane*
(https://arxiv.org/abs/2509.12902). -/
theorem main :
    ∀ (Γ : Subgroup SLTwo) (H : Subgroup ↥Γ) (L : ℝ) (D : Set Plane),
      IsSurfaceGroup Γ → IsGeodesicStabilizer Γ H L → IsFundamentalDomain Γ D →
      ∀ (k : ℕ) (s : Fin k → ℝ) (u : Fin k → Plane → ℝ),
        IsSmallSpectralBasis Γ D s u →
        ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            |(arcCount H X : ℝ) - spectralMainTerm L X s u| ≤
              C * Real.rpow X (1 / 2 + ε) := by
  sorry

end OMA.S_arxiv_2509_12902
