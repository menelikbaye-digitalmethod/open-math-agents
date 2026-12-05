import Mathlib

/-!
# Laurent polynomial modules over `ℤ/nℤ` extended from `ℤ/nℤ` (question (b))

The question (MathOverflow 424147, asked by Blazej):

> Let `n` be a positive integer and let `ℤ_n = ℤ/nℤ`. Consider the ring of Laurent polynomials
> `R = ℤ_n[x_1^±, …, x_D^±]`. `R`-modules of the form `M = M_0 ⊗_{ℤ_n} R`, where `M_0` is a
> `ℤ_n`-module, will be called quasi-free. I'm happy to restrict attention to finitely generated
> quasi-free modules whenever that makes a difference. [...]
> (a) are summands of quasi-free modules quasi-free? (b) for a short exact sequence
> `0 → A → B → C → 0` with `C` quasi-free, is it true that `A` quasi-free `⇔` `B` quasi-free
> (if not, do we have at least a one-sided implication)?

This file formalizes question (b) as the universal claim that the equivalence holds.

Reading choices:
* `R = ℤ_n[x_1^{±1}, …, x_D^{±1}]` is the group algebra `AddMonoidAlgebra (ZMod n) (Fin D → ℤ)`
  of the free abelian group `ℤ^D` over `ZMod n` (the monomial `x^m` is `single m 1`).
* An `R`-module `M` (living in `Type`) is quasi-free when there exist a `ZMod n`-module `M₀`
  (also in `Type`) and an `R`-linear equivalence `M ≃ R ⊗[ZMod n] M₀`, where `R` acts on the
  left tensor factor (base change). The tensor factors are written in the order `R ⊗ M₀`, which
  is isomorphic to the asker's `M₀ ⊗ R`.
* The short exact sequence is given by `R`-linear maps `f : A → B`, `g : B → C` with `f`
  injective, `g` surjective and `range f = ker g`.
* Since the asker is happy to restrict to finitely generated modules, `A`, `B`, `C` are assumed
  finitely generated over `R` (this only weakens the claim).
* `n > 0` and `D` are universally quantified.
* Question (a) (summands) and the asker's conjecture about the subquotients `p^k M / p^{k+1} M`
  are not formalized.

Source: https://mathoverflow.net/questions/424147
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
-/

open TensorProduct

namespace OMA.S_mo_424147

/-- The Laurent polynomial ring `ℤ_n[x_1^{±1}, …, x_D^{±1}]`, realized as the group algebra of
`ℤ^D = (Fin D → ℤ)` over `ZMod n`. -/
abbrev LaurentRing (n D : ℕ) : Type := AddMonoidAlgebra (ZMod n) (Fin D → ℤ)

/-- An `R`-module `M` is quasi-free if it is `R`-linearly isomorphic to the base change
`R ⊗[ZMod n] M₀` of some `ZMod n`-module `M₀`. -/
def QuasiFree (n D : ℕ) (M : Type) [AddCommGroup M] [Module (LaurentRing n D) M] : Prop :=
  ∃ (M₀ : Type) (_ : AddCommGroup M₀) (_ : Module (ZMod n) M₀),
    Nonempty (M ≃ₗ[LaurentRing n D] LaurentRing n D ⊗[ZMod n] M₀)

/-- Question (b): for every short exact sequence `0 → A → B → C → 0` of finitely generated
`ℤ_n[x_1^{±1}, …, x_D^{±1}]`-modules with `C` quasi-free, `A` is quasi-free if and only if `B` is
quasi-free. -/
theorem main :
    ∀ (n D : ℕ), 0 < n →
    ∀ (A B C : Type) [AddCommGroup A] [Module (LaurentRing n D) A]
      [Module.Finite (LaurentRing n D) A]
      [AddCommGroup B] [Module (LaurentRing n D) B] [Module.Finite (LaurentRing n D) B]
      [AddCommGroup C] [Module (LaurentRing n D) C] [Module.Finite (LaurentRing n D) C]
      (f : A →ₗ[LaurentRing n D] B) (g : B →ₗ[LaurentRing n D] C),
      Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
      QuasiFree n D C → (QuasiFree n D A ↔ QuasiFree n D B) := by
  sorry

end OMA.S_mo_424147
