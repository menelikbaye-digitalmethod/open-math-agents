import Mathlib

/-
Source: https://mathoverflow.net/questions/229761
Credit: @joaonevess

Question: Find a smooth function f:X₁×X₂×T→ℝ which restricts to f₁ and f₂
on X₁×0×T and 0×X₂×T respectively. In addition, can one require f to be
non-negative around the origin?

Each factor is a nonempty finite product of choices of ℝ or [0,∞),
including the scalar cases and the higher-dimensional variants in the
postscript. The domains contain zero, and smoothness up to the boundary
is expressed by ContDiffOn in the ambient product. Nonnegativity around
the origin means nonnegativity in a neighborhood within the domain.
The axes and the common submanifold 0×T are the stated coordinate slices.

The posted answer proposes an interpolation for half-lines. The proof
file verifies the asker's formula (1) for the unrestricted extension and
gives a counterexample to always choosing a nonnegative extension. In the
counterexample all factors are full real lines. Let ψ be exp(−1/t) for
t positive and zero otherwise, and take a(t) = ψ(t) + ψ(−t),
b(t) = ψ(t) − ψ(−t). The two squares (x − a(t))² and (y − b(t))² agree at
x = y = 0. A nonnegative smooth extension would force a mixed derivative
to have incompatible limits from positive and negative t.
-/

namespace OMA.S_mo_229761

open Filter
open scoped Topology ContDiff

def orthant {n : ℕ} (halfLine : Fin n → Bool) : Set (Fin n → ℝ) :=
  {x | ∀ i, halfLine i = true → 0 ≤ x i}

def agreesOnAxes {n₁ n₂ m : ℕ}
    (X₁ : Set (Fin n₁ → ℝ)) (X₂ : Set (Fin n₂ → ℝ)) (T : Set (Fin m → ℝ))
    (f₁ : (Fin n₁ → ℝ) × (Fin m → ℝ) → ℝ) (f₂ : (Fin n₂ → ℝ) × (Fin m → ℝ) → ℝ)
    (F : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin m → ℝ) → ℝ) : Prop :=
  (∀ x ∈ X₁, ∀ t ∈ T, F (x, 0, t) = f₁ (x, t)) ∧
  (∀ y ∈ X₂, ∀ t ∈ T, F (0, y, t) = f₂ (y, t))

def ExtensionClaim (requireNonnegative : Bool) : Prop :=
  ∀ (n₁ n₂ m : ℕ) (half₁ : Fin n₁ → Bool) (half₂ : Fin n₂ → Bool) (halfT : Fin m → Bool)
    (f₁ : (Fin n₁ → ℝ) × (Fin m → ℝ) → ℝ) (f₂ : (Fin n₂ → ℝ) × (Fin m → ℝ) → ℝ),
    0 < n₁ → 0 < n₂ → 0 < m →
    let X₁ := orthant half₁
    let X₂ := orthant half₂
    let T := orthant halfT
    ContDiffOn ℝ ∞ f₁ (X₁ ×ˢ T) → ContDiffOn ℝ ∞ f₂ (X₂ ×ˢ T) →
    (∀ t ∈ T, f₁ (0, t) = f₂ (0, t)) →
    (∀ᶠ x in 𝓝[(X₁ ×ˢ T)] 0, 0 ≤ f₁ x) →
    (∀ᶠ y in 𝓝[(X₂ ×ˢ T)] 0, 0 ≤ f₂ y) →
    ∃ F : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin m → ℝ) → ℝ,
      ContDiffOn ℝ ∞ F (X₁ ×ˢ (X₂ ×ˢ T)) ∧ agreesOnAxes X₁ X₂ T f₁ f₂ F ∧
      (requireNonnegative = true → ∀ᶠ z in 𝓝[(X₁ ×ˢ (X₂ ×ˢ T))] 0, 0 ≤ F z)

theorem main : ExtensionClaim false ∧ ExtensionClaim true := by
  sorry

end OMA.S_mo_229761
