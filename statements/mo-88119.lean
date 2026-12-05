import Mathlib

/-!
# Group-like elements in a coquasitriangular bialgebra (MathOverflow 88119)

Source: https://mathoverflow.net/questions/88119

The question: let `(B, r)` be a coquasitriangular `k`-bialgebra, i.e. a `k`-bialgebra with a
`k`-linear form `r : B ⊗ B → k` such that

* `r` has a convolution inverse `rbar` (`r * rbar = rbar * r = ε`),
* `B` is quasi-commutative: `μ^op = r * μ * rbar`,
* `r (μ ⊗ id) = r₁₃ * r₂₃` and `r (id ⊗ μ) = r₁₃ * r₁₂`, where `r₁₂ = r ⊗ ε`, `r₂₃ = ε ⊗ r`
  and `r₁₃ = (ε ⊗ r) (τ ⊗ id)`,

and let `GLE = {g ∈ B | g ≠ 0, Δ g = g ⊗ g}` be the set of group-like elements.
If every element of `GLE` is invertible, does `B` have an antipode?

`main` is the affirmative claim (the question's own precise yes/no claim, the part after
`More precisely`): for every such `(B, r)` in which every group-like element is a unit there is
an antipode.

Conventions and reading choices.

* `k` is a field and `B` a (unital, associative) `k`-algebra with Mathlib's `Bialgebra k B`
  structure; both live in `Type` (universe 0).
* `*` is the convolution product of linear maps from a coalgebra to an algebra
  (`(f * g) = μ ∘ (f ⊗ g) ∘ Δ`), as implemented by Mathlib on `WithConv (C →ₗ[k] A)`; its unit `1`
  is `η ∘ ε`.  The coalgebra structures on `B ⊗ B` and `(B ⊗ B) ⊗ B` are Mathlib's tensor product
  coalgebras: `Δ (a ⊗ b) = ∑ (a₁ ⊗ b₁) ⊗ (a₂ ⊗ b₂)`, `ε (a ⊗ b) = ε a * ε b`.
* `B ⊗ B ⊗ B` is read as `(B ⊗ B) ⊗ B`.  On it `r12 ((a ⊗ b) ⊗ c) = r (a ⊗ b) * ε c`,
  `r23 ((a ⊗ b) ⊗ c) = ε a * r (b ⊗ c)`, `r13 ((a ⊗ b) ⊗ c) = ε b * r (a ⊗ c)` (that is
  `r23` precomposed with `τ ⊗ id`, `τ` the flip), `r (μ ⊗ id)` is
  `(a ⊗ b) ⊗ c ↦ r (a * b ⊗ c)` and `r (id ⊗ μ)` is `(a ⊗ b) ⊗ c ↦ r (a ⊗ b * c)`.
* `μ^op` is `a ⊗ b ↦ b * a`; in the quasi-commutativity equation the scalar forms `r`, `rbar`
  are viewed as maps into `B` through the unit `η : k → B`, and the product is read as
  `(r * μ) * rbar` (convolution is associative).
* A group-like element is, exactly as in the question, `g ≠ 0` with `Δ g = g ⊗ g`; invertible
  means `IsUnit g` in the ring `B`.
* `B` has an antipode: there is a `k`-linear `S : B → B` with
  `μ ∘ (S ⊗ id) ∘ Δ = η ∘ ε = μ ∘ (id ⊗ S) ∘ Δ` (the axioms of Mathlib's `HopfAlgebra`).
-/

namespace OMA.S_mo_88119

open TensorProduct Coalgebra WithConv

/-- `r₁₂ = r ⊗ ε` on `(B ⊗ B) ⊗ B`: `(a ⊗ b) ⊗ c ↦ r (a ⊗ b) * ε c`. -/
noncomputable def r12 {k B : Type} [Field k] [Ring B] [Bialgebra k B]
    (r : B ⊗[k] B →ₗ[k] k) : (B ⊗[k] B) ⊗[k] B →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map r (counit : B →ₗ[k] k)

/-- `r₂₃ = ε ⊗ r` on `(B ⊗ B) ⊗ B`: `(a ⊗ b) ⊗ c ↦ ε a * r (b ⊗ c)`. -/
noncomputable def r23 {k B : Type} [Field k] [Ring B] [Bialgebra k B]
    (r : B ⊗[k] B →ₗ[k] k) : (B ⊗[k] B) ⊗[k] B →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map (counit : B →ₗ[k] k) r ∘ₗ
    (TensorProduct.assoc k B B B).toLinearMap

/-- `r₁₃ = (ε ⊗ r) (τ ⊗ id)` on `(B ⊗ B) ⊗ B`: `(a ⊗ b) ⊗ c ↦ ε b * r (a ⊗ c)`. -/
noncomputable def r13 {k B : Type} [Field k] [Ring B] [Bialgebra k B]
    (r : B ⊗[k] B →ₗ[k] k) : (B ⊗[k] B) ⊗[k] B →ₗ[k] k :=
  r23 r ∘ₗ TensorProduct.map (TensorProduct.comm k B B).toLinearMap LinearMap.id

/-- `(B, r)` is a coquasitriangular bialgebra: `r` is convolution invertible (with inverse
`rbar`), `μ^op = r * μ * rbar`, `r (μ ⊗ id) = r₁₃ * r₂₃` and `r (id ⊗ μ) = r₁₃ * r₁₂`. -/
def IsCoquasitriangular (k B : Type) [Field k] [Ring B] [Bialgebra k B]
    (r : B ⊗[k] B →ₗ[k] k) : Prop :=
  ∃ rbar : B ⊗[k] B →ₗ[k] k,
    toConv r * toConv rbar = 1 ∧ toConv rbar * toConv r = 1 ∧
    toConv (LinearMap.mul' k B ∘ₗ (TensorProduct.comm k B B).toLinearMap) =
      toConv (Algebra.linearMap k B ∘ₗ r) * toConv (LinearMap.mul' k B) *
        toConv (Algebra.linearMap k B ∘ₗ rbar) ∧
    toConv (r ∘ₗ TensorProduct.map (LinearMap.mul' k B) LinearMap.id) =
      toConv (r13 r) * toConv (r23 r) ∧
    toConv (r ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' k B) ∘ₗ
        (TensorProduct.assoc k B B B).toLinearMap) =
      toConv (r13 r) * toConv (r12 r)

theorem main : ∀ (k B : Type) [Field k] [Ring B] [Bialgebra k B] (r : B ⊗[k] B →ₗ[k] k),
    IsCoquasitriangular k B r →
    (∀ g : B, g ≠ 0 → comul (R := k) g = g ⊗ₜ[k] g → IsUnit g) →
    ∃ S : B →ₗ[k] B,
      LinearMap.mul' k B ∘ₗ S.rTensor B ∘ₗ comul = Algebra.linearMap k B ∘ₗ counit ∧
      LinearMap.mul' k B ∘ₗ S.lTensor B ∘ₗ comul = Algebra.linearMap k B ∘ₗ counit := by
  sorry

end OMA.S_mo_88119
