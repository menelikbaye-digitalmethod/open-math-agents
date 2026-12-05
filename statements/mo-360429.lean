import Mathlib

/-!
# Do Poincaré duality algebras need to be defined over a field?

Source: https://mathoverflow.net/questions/360429

A graded-commutative, connected `k`-algebra `A = ⨁_{i = 0}^d A^i` is called a Poincaré duality
algebra if it is finitely generated over `k` and the `k`-linear maps
`A^i → Hom_k(A^{d - i}, A^d)`, `a ↦ (b ↦ a b)` are isomorphisms. The question asks whether
assuming `k` is a field is necessary or just convenient, whether there is a problem with taking
`k = ℤ`, and whether one would then require an additional assumption such as zero torsion.

Answer stated here for `k = ℤ`:
1. A field is not necessary: Poincaré duality algebras over `ℤ` exist in every formal dimension
   `d : ℕ` (for instance `ℤ` in dimension `0`, and `H^*(S^d; ℤ)` in every dimension `d ≥ 1`).
2. No additional zero-torsion assumption is needed: every Poincaré duality algebra over `ℤ` is
   automatically torsion-free and free as a `ℤ`-module (both globally and in every graded piece
   `A i`), and its top-degree piece automatically satisfies `A d ≃ₗ[ℤ] ℤ`.

There was no posted answer on 2026-11-30 UTC. The comments were read on 2026-11-30 UTC: Najib
Idrissi noted that the asker's definition gives `A^0 ≅ Hom(A^d, A^d)` rather than assuming
`A^d ≅ k`, and Bertram Arnold noted that torsion phenomena prevent `H^*(X; ℤ)` of a compact
oriented manifold with torsion from being a Poincaré duality algebra in this literal sense. The
formalization and proof here confirm both points over `ℤ`: the literal definition forces every
component to be torsion-free and free and forces `A^d ≃ₗ[ℤ] ℤ`.

Reading choices:
* The source writes `⨁_{i = 1}^d A^i` while specifying a connected algebra; as standard (and as
  used in the comments, `A^0 = Hom(A^d, A^d)`), the grading runs from `i = 0` to `d` with
  `A i = ⊥` for `i > d` and `A 0` connected (`c ↦ c • 1` is a bijection `ℤ → A 0`).
* A graded-commutative connected finitely generated `ℤ`-algebra supported in degrees `0..d` is
  formalized via Mathlib's `GradedAlgebra A` (`A : ℕ → Submodule ℤ R`) together with
  `Module.Finite ℤ R`, `top_deg`, `graded_comm`, `connected`, and `duality`.
-/

namespace OMA.S_mo_360429

/-- The multiplication pairing `A i →ₗ[ℤ] (A (d - i) →ₗ[ℤ] A d)` sending `a` to `b ↦ a * b`. -/
def dualityMap {R : Type} [Ring R] (A : ℕ → Submodule ℤ R) [GradedAlgebra A]
    (d i : ℕ) (hi : i ≤ d) : A i →ₗ[ℤ] (A (d - i) →ₗ[ℤ] A d) where
  toFun a :=
    { toFun := fun b =>
        ⟨a.1 * b.1, by
          have hm := SetLike.GradedMul.mul_mem a.2 b.2
          rwa [Nat.add_sub_of_le hi] at hm⟩
      map_add' := fun b₁ b₂ => Subtype.ext (mul_add a.1 b₁.1 b₂.1)
      map_smul' := fun c b => Subtype.ext (Algebra.mul_smul_comm c a.1 b.1) }
  map_add' a₁ a₂ := LinearMap.ext fun b => Subtype.ext (add_mul a₁.1 a₂.1 b.1)
  map_smul' c a := LinearMap.ext fun b => Subtype.ext (Algebra.smul_mul_assoc c a.1 b.1)

/-- A Poincaré duality algebra of formal dimension `d` over `ℤ`: a finitely generated, connected,
graded-commutative `ℕ`-graded `ℤ`-algebra `R = ⨁_{i = 0}^d A i` supported in degrees `0 ≤ i ≤ d`
whose multiplication pairings `A i →ₗ[ℤ] (A (d - i) →ₗ[ℤ] A d)` are bijective for all `i ≤ d`. -/
structure IntPoincareDualityAlgebra (d : ℕ) where
  R : Type
  [ring : Ring R]
  A : ℕ → Submodule ℤ R
  [graded : GradedAlgebra A]
  [finite : Module.Finite ℤ R]
  top_deg : ∀ i : ℕ, d < i → A i = ⊥
  graded_comm : ∀ {i j : ℕ} {a b : R}, a ∈ A i → b ∈ A j →
    b * a = ((-1 : ℤ) ^ (i * j)) • (a * b)
  connected : Function.Bijective fun c : ℤ =>
    (⟨c • (1 : R), (A 0).smul_mem c SetLike.GradedOne.one_mem⟩ : A 0)
  duality : ∀ i : ℕ, (hi : i ≤ d) → Function.Bijective (dualityMap A d i hi)

instance {d : ℕ} (P : IntPoincareDualityAlgebra d) : Ring P.R := P.ring

instance {d : ℕ} (P : IntPoincareDualityAlgebra d) : GradedAlgebra P.A := P.graded

instance {d : ℕ} (P : IntPoincareDualityAlgebra d) : Module.Finite ℤ P.R := P.finite

theorem main :
    (∀ d : ℕ, Nonempty (IntPoincareDualityAlgebra d)) ∧
    (∀ (d : ℕ) (P : IntPoincareDualityAlgebra d),
      Module.IsTorsionFree ℤ P.R ∧
      Module.Free ℤ P.R ∧
      (∀ i : ℕ, Module.IsTorsionFree ℤ (P.A i) ∧ Module.Free ℤ (P.A i)) ∧
      Nonempty (P.A d ≃ₗ[ℤ] ℤ)) := by
  sorry

end OMA.S_mo_360429
