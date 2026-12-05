import Mathlib

/-!
# MathOverflow 255779: the induced equivalence of bimodules from a Morita equivalence

Source: https://mathoverflow.net/questions/255779

Let `A` be an algebra, `e ∈ A` an idempotent, `B = eAe`, and suppose the functor
`F(M) = eM` from left `A`-modules to left `eAe`-modules is a (Morita) equivalence.
The question asks why the induced functor `W ↦ eWe` from `A`-bimodules to
`eAe`-bimodules is again an equivalence of categories.

Formalized:
* `A` is any ring (finite dimensionality over a field plays no role); `B = eAe` is
  Mathlib's corner ring `he.Corner` (elements `r` with `e * r = r = r * e`, unit `e`).
* An `A`-bimodule is an additive group `W` with commuting actions of `A` and `Aᵐᵒᵖ`
  (the right action `w • a` is written `op a • w`); likewise for `eAe`-bimodules.
* `cornerSub e W` is `eWe = {w | e • w = w ∧ w • e = w}`. It is an `eAe`-bimodule by
  restricting the actions; a map `φ : eWe → eW'e` respects them when
  `φ (c • x) = c • φ x` and `φ (x • c) = φ x • c` for `c ∈ eAe`, which is stated below as
  `y = c • x → φ y = c • φ x` (so that no action on the subgroup has to be named).
* Hypothesis on `F`: only that `F` reflects zero objects (`eM = 0` forces `M = 0`). Every
  equivalence does this, so the theorem below assumes less than the question
  (this hypothesis is equivalent to `AeA = A`).
* Conclusion: `W ↦ eWe` is fully faithful (restriction is a bijection from bimodule maps
  `W → W'` onto `eAe`-bimodule maps `eWe → eW'e`) and essentially surjective (every
  `eAe`-bimodule is isomorphic to some `eWe`), i.e. it is an equivalence of categories.
  All modules live in the universe of `A`.
-/

namespace OMA.S_mo_255779

open MulOpposite

universe u

/-- The corner `eWe = {w ∈ W | e • w = w ∧ w • e = w}` of an `A`-bimodule `W`, as an additive
subgroup of `W`. -/
def cornerSub {A : Type*} [Ring A] (e : A) (W : Type*) [AddCommGroup W] [Module A W]
    [Module Aᵐᵒᵖ W] : AddSubgroup W where
  carrier := {w | e • w = w ∧ op e • w = w}
  add_mem' := by
    intro x y hx hy
    exact ⟨by rw [smul_add, hx.1, hy.1], by rw [smul_add, hx.2, hy.2]⟩
  zero_mem' := ⟨smul_zero e, smul_zero (op e)⟩
  neg_mem' := by
    intro x hx
    exact ⟨by rw [smul_neg, hx.1], by rw [smul_neg, hx.2]⟩

/-- If `F(M) = eM` is a Morita equivalence (we only use that it reflects zero objects), then
`W ↦ eWe` is an equivalence from `A`-bimodules to `eAe`-bimodules: it is fully faithful and
essentially surjective. -/
theorem main : ∀ (A : Type u) [Ring A] (e : A) (he : IsIdempotentElem e),
    (∀ (M : Type u) [AddCommGroup M] [Module A M], (∀ m : M, e • m = 0) → ∀ m : M, m = 0) →
    (∀ (W W' : Type u) [AddCommGroup W] [Module A W] [Module Aᵐᵒᵖ W] [SMulCommClass A Aᵐᵒᵖ W]
        [AddCommGroup W'] [Module A W'] [Module Aᵐᵒᵖ W'] [SMulCommClass A Aᵐᵒᵖ W']
        (φ : cornerSub e W →+ cornerSub e W'),
        (∀ (c : he.Corner) (x y : cornerSub e W),
          (y : W) = c.1 • (x : W) → (φ y : W') = c.1 • (φ x : W')) →
        (∀ (c : he.Corner) (x y : cornerSub e W),
          (y : W) = op c.1 • (x : W) → (φ y : W') = op c.1 • (φ x : W')) →
        ∃! f : W →+ W', (∀ (a : A) (w : W), f (a • w) = a • f w) ∧
          (∀ (a : A) (w : W), f (op a • w) = op a • f w) ∧
          ∀ x : cornerSub e W, f x = φ x) ∧
    (∀ (N : Type u) [AddCommGroup N] [Module he.Corner N] [Module he.Cornerᵐᵒᵖ N]
        [SMulCommClass he.Corner he.Cornerᵐᵒᵖ N],
        ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module A W) (_ : Module Aᵐᵒᵖ W)
          (_ : SMulCommClass A Aᵐᵒᵖ W) (ψ : cornerSub e W ≃+ N),
          (∀ (c : he.Corner) (x y : cornerSub e W), (y : W) = c.1 • (x : W) → ψ y = c • ψ x) ∧
          (∀ (c : he.Corner) (x y : cornerSub e W),
            (y : W) = op c.1 • (x : W) → ψ y = op c • ψ x)) := by
  sorry

end OMA.S_mo_255779
