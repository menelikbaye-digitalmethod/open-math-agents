import Mathlib

/-!
# Commutativity of pullback and pushforward

Source: https://mathoverflow.net/questions/99173 (posed by crocodile, 2012-06-09)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question, verbatim:

> Suppose I have a Cartesian square of morphisms of algebraic varieties over a field $K$:
> $$\begin{array}{ccc} A & \to^\alpha & B \\ \downarrow^\beta & & \downarrow^\gamma \\
>   C & \to^\delta & D \end{array}$$
> so $A$ is the fibre product of $B$ and $C$ over $D$. Suppose also that all four of
> $A,B,C,D$ are proper curves, and all the morphisms are finite and flat.
> Is it then true that the two maps $K(C)^\times \to K(B)^\times$ given by
> $\alpha_* \beta^*$ and $\gamma^* \delta_*$ coincide?

## How the notions are read

* Everything happens at the generic points, so the statement is about function fields.
  Write `F = K(D)`, `L = K(C)`, `E = K(B)` (here `D`, `C`, `B` are read as integral curves, so
  these are fields). `δ : C → D` and `γ : B → D` finite (and dominant, being finite flat
  morphisms of curves) make `L` and `E` finite field extensions of `F`
  (`[Algebra F L] [FiniteDimensional F L]`, `[Algebra F E] [FiniteDimensional F E]`).
  The base field `K` plays no role and is omitted.
* Since `A = B ×_D C` and `β` is finite flat, the ring of rational functions of `A` (its total
  ring of fractions, which need not be a field: `A` may be reducible) is the generic fibre
  `K(A) = K(B) ⊗_{K(D)} K(C) = E ⊗[F] L`, a finite free `E`-algebra via `α`
  (`Algebra.TensorProduct.leftAlgebra`), with `β^*` given by `c ↦ 1 ⊗ₜ c`.
* Pushforward of rational functions along a finite flat morphism is the norm:
  `δ_* = Algebra.norm F : L → F` and `α_* = Algebra.norm E : E ⊗[F] L → E`.
  Pullback `γ^*` is the structure map `algebraMap F E`.
* Two maps `K(C)^× → K(B)^×` coincide iff they agree on every unit `c : Lˣ`, i.e.
  `α_* (β^* c) = γ^* (δ_* c)`.
-/

open scoped TensorProduct

universe u v w

namespace OMA.S_mo_99173

theorem main : ∀ (F : Type u) (L : Type v) (E : Type w) [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [FiniteDimensional F L] [FiniteDimensional F E] (c : Lˣ),
    Algebra.norm E ((1 : E) ⊗ₜ[F] (c : L)) = algebraMap F E (Algebra.norm F (c : L)) := by
  sorry

end OMA.S_mo_99173
