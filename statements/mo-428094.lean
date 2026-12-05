import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic

/-!
# Simple modules of quantum planes

Source: https://mathoverflow.net/questions/428094
Credit: @yhay81

Let `k` be an algebraically closed field and `R = k⟨x, y⟩/(yx - q xy)` the quantum plane. The
question says: if `q` is a primitive `n`-th root of unity, then for any `ζ, ξ ∈ kˣ` there is a
simple right `R`-module `V` with basis `v_i` (`i ∈ ℤ/n`) and
`v_i.x = ζ q^i v_i`, `v_i.y = ξ v_{i+1}`.

Stated here: that this `V` is a simple right `R`-module. `V` is `ZMod n → k`, with `v_i` the
`i`-th coordinate vector, and right multiplication by `x` and `y` is given by the `k`-linear
maps `X` and `Y` below (`X v_i = ζ q^i v_i`, `Y v_i = ξ v_{i+1}`). A right `R`-module
structure on `V` with these actions of `x` and `y` is the same as such a pair of maps with
`v.(yx) = (v.y).x = q (v.x).y`, i.e. `X ∘ Y = q • (Y ∘ X)`. The theorem states that relation,
and that every subspace stable under `X` and `Y` (an `R`-submodule) is `⊥` or `⊤`.

Not stated here: Lemma 3.3 of the cited note (the annihilator of `V`), the question where the
asker's argument fails (answered in a comment: the ideal is maximal only as a two-sided ideal),
and the second description of `V` from Lemma 4.19 of the cited paper.
-/

namespace OMA.S_mo_428094

variable {k : Type} [Field k] {n : ℕ} [NeZero n]

/-- Right multiplication by `x`: `v_i ↦ ζ q^i v_i`. -/
def X (q ζ : k) : (ZMod n → k) →ₗ[k] (ZMod n → k) where
  toFun v i := ζ * q ^ i.val * v i
  map_add' v w := by ext i; simp only [Pi.add_apply]; ring
  map_smul' c v := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Right multiplication by `y`: `v_i ↦ ξ v_{i+1}`. -/
def Y (ξ : k) : (ZMod n → k) →ₗ[k] (ZMod n → k) where
  toFun v i := ξ * v (i - 1)
  map_add' v w := by ext i; simp only [Pi.add_apply]; ring
  map_smul' c v := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `V` is a right module over the quantum plane, and it is simple. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) [NeZero n] (q ζ ξ : k),
      IsPrimitiveRoot q n → ζ ≠ 0 → ξ ≠ 0 →
        (X (n := n) q ζ) ∘ₗ (Y ξ) = q • ((Y ξ) ∘ₗ (X q ζ)) ∧
        ∀ W : Submodule k (ZMod n → k), (∀ v ∈ W, X q ζ v ∈ W) → (∀ v ∈ W, Y ξ v ∈ W) →
          W = ⊥ ∨ W = ⊤ := by
  sorry

end OMA.S_mo_428094
