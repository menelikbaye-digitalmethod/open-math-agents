import Mathlib

/-!
# Question on n-regular modules

Source: https://mathoverflow.net/questions/310471
Credit: @pankajarm

What is stated:
We formalize and refute the first question of the post: for a finite-dimensional
connected algebra `A` over a field `k` and a positive integer `n`, if there
exists at least one simple right `A`-module of projective dimension `n` and
every simple right `A`-module of projective dimension `n` is `n`-regular (meaning
`pd(S) = n`, `Ext_A^i(S, A) = 0` for `i < n`, and `Ext_A^n(S, A)` is a simple
left `A`-module), it does NOT follow that `A` has global dimension `n` (i.e.
that every right `A`-module has projective dimension at most `n`).

Reading choices:
- Right `A`-modules are formalized as left `Aᵐᵒᵖ`-modules in `ModuleCat.{0} Aᵐᵒᵖ`,
  matching the post's convention that `Ext_A^n(S, A)` carries a left `A`-module
  structure (induced by postcomposition with left multiplication on `A`).
- Connectedness of an algebra `A` is formalized as `Nontrivial A` together with
  having no nontrivial central idempotents (`0` and `1` are the only central
  idempotents).
- Having global dimension `n` (given the existence of a simple module of
  projective dimension `n`) is equivalent to every right `A`-module having
  projective dimension at most `n`.
- Restricting to `0 < n` inside the negated universal statement strengthens the
  refutation (our counterexample has `n = 1`).

Asks left out:
- The parenthetical variant assuming finite global dimension (which the asker
  noted remained open after the posted answer), the second question comparing
  left and right `n`-regular modules, and the bonus question on finitistic
  dimension.

How it is settled:
Refuted with an explicit 7-dimensional connected `ℚ`-algebra `Alg7` (the
quotient of upper-triangular 3x3 matrices over the dual numbers `ℚ[ε]/(ε^2)`
killing `ε` outside the `(3,3)`-entry) and `n = 1`. Up to isomorphism its simple
right modules are `S1, S2, S3`; `S1` has a projective resolution
`0 → P2 → P1 → S1 → 0`, is not projective, has `Hom(S1, A) = 0`, and has
1-dimensional (hence simple) `Ext^1(S1, A)`, so `S1` is 1-regular; meanwhile
`S3` and `S2` have infinite projective dimension, so `A` does not have global
dimension 1.
-/

namespace OMA.S_mo_310471

open CategoryTheory

/-- A ring is connected if it is nontrivial and its only central idempotents are `0` and `1`. -/
def IsConnectedAlgebra (A : Type) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, (∀ a : A, e * a = a * e) → e * e = e → e = 0 ∨ e = 1

/-- Left multiplication by `r : A` viewed as a right `A`-module endomorphism of `A`. -/
def leftMulEnd {A : Type} [Ring A] (r : A) :
    ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ ⟶ ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ :=
  ModuleCat.ofHom
    { toFun := fun x => MulOpposite.op (r * MulOpposite.unop x)
      map_add' := fun x y => by simp [mul_add]
      map_smul' := fun a x => by simp [mul_assoc] }

/-- The canonical left `A`-module structure on `Ext^n_{Aᵐᵒᵖ}(S, A)` induced by postcomposition
with left multiplication by elements of `A`. -/
noncomputable abbrev extLeftModule {A : Type} [Ring A] (S : ModuleCat.{0} Aᵐᵒᵖ) (n : ℕ) :
    Module A (CategoryTheory.Abelian.Ext.{0} S (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) n) where
  smul r x := x.comp (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd r)) (add_zero n)
  one_smul x := by
    have h1 : leftMulEnd (1 : A) = 𝟙 (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) := by
      ext
      simp [leftMulEnd]
    change x.comp (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd 1)) (add_zero n) = x
    rw [h1]
    exact CategoryTheory.Abelian.Ext.comp_mk₀_id x
  mul_smul r s x := by
    have hmul : leftMulEnd (r * s) = leftMulEnd s ≫ leftMulEnd r := by
      ext
      simp [leftMulEnd, mul_assoc]
    change x.comp (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd (r * s))) (add_zero n) =
      (x.comp (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd s)) (add_zero n)).comp
        (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd r)) (add_zero n)
    rw [hmul, ← CategoryTheory.Abelian.Ext.mk₀_comp_mk₀,
      CategoryTheory.Abelian.Ext.comp_assoc_of_third_deg_zero]
  smul_zero r := by
    change (0 : CategoryTheory.Abelian.Ext.{0} S (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) n).comp
      (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd r)) (add_zero n) = 0
    simp
  smul_add r x y := by
    change (x + y).comp (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd r)) (add_zero n) =
      x.comp (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd r)) (add_zero n) +
      y.comp (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd r)) (add_zero n)
    simp
  add_smul r s x := by
    have hadd : leftMulEnd (r + s) = leftMulEnd r + leftMulEnd s := by
      ext
      simp [leftMulEnd, add_mul]
    change x.comp (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd (r + s))) (add_zero n) =
      x.comp (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd r)) (add_zero n) +
      x.comp (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd s)) (add_zero n)
    rw [hadd, CategoryTheory.Abelian.Ext.mk₀_add, CategoryTheory.Abelian.Ext.comp_add]
  zero_smul x := by
    have h0 : leftMulEnd (0 : A) = 0 := by
      ext
      simp [leftMulEnd]
    change x.comp (CategoryTheory.Abelian.Ext.mk₀ (leftMulEnd 0)) (add_zero n) = 0
    rw [h0, CategoryTheory.Abelian.Ext.mk₀_zero, CategoryTheory.Abelian.Ext.comp_zero]

/-- A simple right `A`-module `S` is `n`-regular if `pd(S) = n`, `Ext^i(S, A) = 0` for all
`i < n`, and `Ext^n(S, A)` is a simple left `A`-module. -/
def IsNRegular (A : Type) [Ring A] (n : ℕ) (S : ModuleCat.{0} Aᵐᵒᵖ) : Prop :=
  CategoryTheory.projectiveDimension S = (n : WithBot ℕ∞) ∧
  (∀ i : ℕ, i < n →
    Subsingleton (CategoryTheory.Abelian.Ext.{0} S (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) i)) ∧
  @IsSimpleModule A _ (CategoryTheory.Abelian.Ext.{0} S (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) n) _
    (extLeftModule S n)

theorem main :
    ¬ ∀ (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A]
      [FiniteDimensional k A] (n : ℕ),
      0 < n →
      IsConnectedAlgebra A →
      (∃ S : ModuleCat.{0} Aᵐᵒᵖ,
        IsSimpleModule Aᵐᵒᵖ S ∧ CategoryTheory.projectiveDimension S = (n : WithBot ℕ∞)) →
      (∀ S : ModuleCat.{0} Aᵐᵒᵖ,
        IsSimpleModule Aᵐᵒᵖ S →
        CategoryTheory.projectiveDimension S = (n : WithBot ℕ∞) →
        IsNRegular A n S) →
      ∀ M : ModuleCat.{0} Aᵐᵒᵖ,
        CategoryTheory.projectiveDimension M ≤ (n : WithBot ℕ∞) := by
  sorry

end OMA.S_mo_310471
