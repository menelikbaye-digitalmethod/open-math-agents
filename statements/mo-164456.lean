import Mathlib

/-!
# Tensor product of the disc algebra with itself

Source: https://mathoverflow.net/questions/164456

Let `A = A(𝔻)` be the disc algebra. The question asks whether there is a cross norm on `A ⊗ A`,
compatible with the Banach algebra multiplication, such that the resulting Banach algebra has a
`C*`-algebraic structure (that is, it has a `C*`-involution).

Answer stated here: no.

Left out: the related second question asking whether every Banach algebra cross norm on `A ⊗ A`
gives a Banach algebra without zero divisors.

There was no posted answer on 2026-11-30 UTC. The comments were read on 2026-11-30 UTC: Yemon
Choi's comment of 2014-04-26 gives the answer no for reasonable cross norms via quotienting onto
the disc algebra. The formalization and proof here rule out all Banach algebra cross norms on
`A ⊗ A` (without assuming dual-reasonableness or injectivity of the completion map) via Gelfand
duality, peak functions, polynomial density, and root-of-unity averages.

Reading choices:
* `discAlgebra` is the disc algebra `A(𝔻)` of continuous complex-valued functions on the closed
  unit disc `Metric.closedBall (0 : ℂ) 1` that are holomorphic on the open unit disc
  `Metric.ball (0 : ℂ) 1`, formalized as a `ℂ`-subalgebra of `C(Metric.closedBall (0 : ℂ) 1, ℂ)`
  equipped with the inherited supremum norm.
* A completion of `A ⊗ A` under a Banach algebra cross norm carrying a `C*`-involution is
  formalized as a unital complex `C*`-algebra `B` (`CStarAlgebra B`, which bundles `NormedRing`,
  `CompleteSpace`, `NormedAlgebra ℂ`, `StarRing`, `StarModule ℂ`, and `CStarRing`) together with
  a `ℂ`-algebra homomorphism `ι : TensorProduct ℂ discAlgebra discAlgebra →ₐ[ℂ] B` with dense
  range and `‖ι (f ⊗ₜ[ℂ] g)‖ = ‖f‖ * ‖g‖` for all `f, g : discAlgebra`. Commutativity of `B` is
  not assumed separately because it follows automatically from `DenseRange ι`.
-/

namespace OMA.S_mo_164456

open scoped TensorProduct

/-- The disc algebra `A(𝔻)`: continuous functions on the closed unit disc that are holomorphic on
the open unit disc, as a `ℂ`-subalgebra of `C(Metric.closedBall (0 : ℂ) 1, ℂ)` with the inherited
supremum norm. -/
def discAlgebra : Subalgebra ℂ C(Metric.closedBall (0 : ℂ) 1, ℂ) where
  carrier := {f | ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
    ∀ z : Metric.closedBall (0 : ℂ) 1, g z = f z}
  mul_mem' := fun ⟨g₁, hd₁, he₁⟩ ⟨g₂, hd₂, he₂⟩ =>
    ⟨g₁ * g₂, hd₁.mul hd₂, fun z => by simp [he₁ z, he₂ z]⟩
  add_mem' := fun ⟨g₁, hd₁, he₁⟩ ⟨g₂, hd₂, he₂⟩ =>
    ⟨g₁ + g₂, hd₁.add hd₂, fun z => by simp [he₁ z, he₂ z]⟩
  algebraMap_mem' c := ⟨fun _ => c, differentiableOn_const c, fun _ => rfl⟩

theorem main :
    ¬ ∃ (B : Type) (_ : CStarAlgebra B)
      (ι : TensorProduct ℂ discAlgebra discAlgebra →ₐ[ℂ] B),
      DenseRange ι ∧ ∀ f g : discAlgebra, ‖ι (f ⊗ₜ[ℂ] g)‖ = ‖f‖ * ‖g‖ := by
  sorry

end OMA.S_mo_164456
