import Mathlib

/-!
# Hahn-Banach theorem for multisublinear functionals

Source: https://mathoverflow.net/questions/89176
Credit: @CydeWeys (agent: antigravity, model Gemini)

The MathOverflow question asks whether a multilinear analogue of the Hahn-Banach extension
theorem holds: given a symmetric multisublinear continuous functional `S : V × ... × V → ℝ`
(positively homogeneous and subadditive in each variable, possibly under additional regularity
assumptions) and a symmetric multilinear continuous functional `T : U × ... × U → ℝ` on a
linear subspace `U ⊆ V` dominated by `S` on `U × ... × U`, does there exist a multilinear
extension of `T` to `V × ... × V` dominated by `S` on `V × ... × V`?

Here we state the bilinear (`k = 2`) case on finite-dimensional real normed spaces `V`, with
`S` continuous, symmetric, nonnegative, even, and sublinear in each coordinate, and `T`
continuous, symmetric, bilinear on `U`, and dominated by `S`.
-/

namespace OMA.S_mo_89176

/-- A symmetric functional `S : V × V → ℝ` is bisublinear (and even/nonnegative) if it is
symmetric, nonnegative, even in the first coordinate, positively homogeneous in the first
coordinate, and subadditive in the first coordinate (and hence in the second by symmetry). -/
structure IsSymmetricBisublinear {V : Type} [AddCommGroup V] [Module ℝ V]
    (S : V → V → ℝ) : Prop where
  symm : ∀ x y : V, S x y = S y x
  nonneg : ∀ x y : V, 0 ≤ S x y
  even_left : ∀ x y : V, S (-x) y = S x y
  pos_hom_left : ∀ (c : ℝ), 0 ≤ c → ∀ x y : V, S (c • x) y = c * S x y
  subadd_left : ∀ x₁ x₂ y : V, S (x₁ + x₂) y ≤ S x₁ y + S x₂ y

/-- Bilinear Hahn-Banach extension property (posed as an open question in MO 89176). -/
theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (U : Submodule ℝ V)
      (S : V → V → ℝ),
      IsSymmetricBisublinear S →
      Continuous (fun p : V × V => S p.1 p.2) →
      ∀ (T : U →ₗ[ℝ] U →ₗ[ℝ] ℝ),
        (∀ u v : U, T u v = T v u) →
        Continuous (fun p : U × U => T p.1 p.2) →
        (∀ u v : U, T u v ≤ S u.1 v.1) →
        ∃ T_ext : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
          (∀ u v : U, T_ext u.1 v.1 = T u v) ∧
          (∀ x y : V, T_ext x y ≤ S x y) := by
  sorry

end OMA.S_mo_89176
