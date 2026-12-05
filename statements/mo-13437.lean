import Mathlib

/-!
# Hilbert subspaces of indefinite inner product spaces

Source: https://mathoverflow.net/questions/13437
Credit: @jwr404

Let `E` be a real vector space with a non-degenerate symmetric bilinear form `B : E × E → ℝ`
satisfying:
- (WSC) if `(B (x n) y)` is Cauchy for every `y ∈ E`, then there exists `x ∈ E` such that
  `B (x n - x) y → 0` for every `y ∈ E`;
- (DPG) if `B (x n) y → 0` for every `y ∈ E`, then `B (x n) (x n) → 0`;
- `|E| > |ℝ|`.

The conjecture asks whether `(E, B)` contains an infinite-dimensional Hilbert subspace,
i.e., a linear isometry `f : ℓ²(ℕ, ℝ) →ₗ[ℝ] E` with `B (f u) (f v) = ⟪u, v⟫`.
-/

namespace OMA.S_mo_13437

open Filter Topology Cardinal

/-- Weak sequential completeness (WSC) for a bilinear form `B` on `E`. -/
def WSC {E : Type*} [AddCommGroup E] [Module ℝ E] (B : LinearMap.BilinForm ℝ E) : Prop :=
  ∀ x : ℕ → E, (∀ y : E, CauchySeq (fun n => B (x n) y)) →
    ∃ z : E, ∀ y : E, Tendsto (fun n => B (x n - z) y) atTop (nhds 0)

/-- Dunford–Pettis–Grothendieck sequential property (DPG) for `B` on `E`. -/
def DPG {E : Type*} [AddCommGroup E] [Module ℝ E] (B : LinearMap.BilinForm ℝ E) : Prop :=
  ∀ x : ℕ → E, (∀ y : E, Tendsto (fun n => B (x n) y) atTop (nhds 0)) →
    Tendsto (fun n => B (x n) (x n)) atTop (nhds 0)

theorem main :
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (B : LinearMap.BilinForm ℝ E),
      B.IsSymm →
      B.Nondegenerate →
      WSC B →
      DPG B →
      #ℝ < #E →
      ∃ f : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] E,
        ∀ u v : lp (fun _ : ℕ => ℝ) 2, B (f u) (f v) = inner ℝ u v := by
  sorry

end OMA.S_mo_13437
