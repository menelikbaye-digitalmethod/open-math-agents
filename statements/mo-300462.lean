import Mathlib

/-!
# MathOverflow 300462

Source: https://mathoverflow.net/questions/300462

For a finite-dimensional algebra of finite global dimension over an
algebraically closed field, is the injective dimension of `A` as an
`A`-bimodule bounded by `max { pd(M) + id(M) }`, the maximum running over
indecomposable finitely generated right `A`-modules? An answer on the post
gives a counterexample to equality with that maximum, so only the remaining
upper-bound question is formalized. The post assumes in addition that `A`
is given by an acyclic quiver with relations; over an algebraically closed
field that is formalized as the Ext-quiver of `A` being acyclic.
-/

open CategoryTheory Limits ModuleCat TensorProduct

namespace OMA.S_mo_300462

universe u

/-- An object that cannot be written as a nontrivial biproduct. -/
def IsIndecomposable {C : Type*} [Category* C] [Abelian C] (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ (Y Z : C), Nonempty (X ≅ biprod Y Z) → IsZero Y ∨ IsZero Z

/-- The Ext-quiver of a finite-dimensional algebra is acyclic. -/
def IsAcyclicExtQuiver {k A : Type u} [Field k] [Ring A] [Algebra k A]
    [EnoughProjectives (ModuleCat.{u} A)] : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (S : Fin n → ModuleCat.{u} A),
    (∀ i, Simple (S i)) →
      (∀ i, ¬ IsZero (((Ext k (ModuleCat.{u} A) 1).obj (.op (S i))).obj
        (S ⟨(i.1 + 1) % n, Nat.mod_lt _ ‹0 < n›⟩))) →
        False

/-- The regular `A`-`A`-bimodule, as a module over `A ⊗[k] Aᵐᵒᵖ`. -/
def regularBimodule (k A : Type u) [CommRing k] [Ring A] [Algebra k A] :
    ModuleCat.{u} (TensorProduct k A (MulOpposite A)) :=
  letI := TensorProduct.Algebra.module (R := k) (A := A) (B := Aᵐᵒᵖ) (M := A)
  ModuleCat.of _ A

/-- Does the injective dimension of `A` as a bimodule never exceed the
maximum of `pd(M) + id(M)` over indecomposable finitely generated right
`A`-modules, for a finite-dimensional finite-global-dimension algebra
with acyclic Ext-quiver over an algebraically closed field? -/
theorem main :
    ∀ (k A : Type u) [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
      [Module.Finite k A]
      [EnoughProjectives (ModuleCat.{u} A)]
      [EnoughInjectives (ModuleCat.{u} A)]
      [EnoughProjectives (ModuleCat.{u} Aᵐᵒᵖ)]
      [EnoughInjectives (ModuleCat.{u} Aᵐᵒᵖ)]
      [EnoughInjectives (ModuleCat.{u} (TensorProduct k A (MulOpposite A)))],
      (∃ n : ℕ, ∀ (M : ModuleCat.{u} A), HasProjectiveDimensionLE M n) →
        IsAcyclicExtQuiver (k := k) (A := A) →
          injectiveDimension (regularBimodule k A) ≤
            ⨆ (M : {N : ModuleCat.{u} Aᵐᵒᵖ //
                Module.Finite k N ∧ IsIndecomposable N}),
              projectiveDimension M.1 + injectiveDimension M.1 := by
  sorry

end OMA.S_mo_300462
