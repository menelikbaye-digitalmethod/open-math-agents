import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Defs

/-!
# Lower semicontinuous and convex envelope (`g**` vs. the convex envelope `C(g)`)

Source: https://mathoverflow.net/questions/325850
Credit: nora-fiestra

In Ambrosio (1988), `g**` denotes the "lower semicontinuous and convex envelope" (the Fenchel
biconjugate) of `g`. The question asks what "lower semicontinuous and convex envelope" means and
why lower semicontinuity is specified separately from the convex envelope `C(g)`.

We formalize the complete four-part answer:
1. **Fenchel–Moreau envelope identity on any real Hilbert space `H`:** For any `g : H → EReal`
   admitting a continuous affine minorant, the greatest lower semicontinuous convex minorant
   `lscConvEnv g` is convex, lower semicontinuous, `≤ g`, and coincides everywhere with both the
   Fenchel biconjugate `fenchelConj (fenchelConj g)` and the pointwise supremum `fenchelBiconj g`
   of all continuous affine minorants of `g`.
2. **When the OP's intuition holds (`g : ℝⁿ → ℝ` finite everywhere):** If `g : EuclideanSpace ℝ (Fin n) → ℝ`
   admits an affine minorant, then its convex envelope `convEnv (fun x => (g x : EReal))` is finite
   everywhere, its real value is continuous on all of `ℝⁿ`, and therefore `g** = convEnv g`.
3. **Why lower semicontinuity fails for `convEnv` on extended-real `g : ℝ → EReal`:**
   For `g₁(x) = 0` (`x > 0`), `1` (`x = 0`), `+∞` (`x < 0`), `g₁` is already convex so
   `convEnv g₁ = g₁`, yet `convEnv g₁` is not lower semicontinuous and
   `lscConvEnv g₁ 0 = 0 < 1 = convEnv g₁ 0`.
4. **Stronger 2D counterexample (`g₂ : ℝ² → EReal` already lower semicontinuous):**
   Supported on two closed hyperbola branches `{(x, y) | x > 0, xy = 1} ∪ {(x, y) | x < 0, (-x)y = 1}`
   with value `0`, value `1` at `0`, and `+∞` elsewhere, `g₂` is lower semicontinuous, yet
   `convEnv g₂ (0, y) = 0` for all `y > 0` while `convEnv g₂ 0 = 1`, so `convEnv g₂` is not lower
   semicontinuous and `lscConvEnv g₂ 0 = 0 < 1 = convEnv g₂ 0`.
-/

namespace OMA.S_mo_325850

/-- Epigraph convexity for an extended-real-valued function `f : H → EReal`. -/
def IsConvexEReal {H : Type*} [AddCommMonoid H] [Module ℝ H] (f : H → EReal) : Prop :=
  Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- The convex envelope (greatest convex minorant) `C(g)` of `g : H → EReal`. -/
noncomputable def convEnv {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (g : H → EReal) (x : H) : EReal :=
  ⨆ (f : H → EReal) (_ : IsConvexEReal f) (_ : ∀ y, f y ≤ g y), f x

/-- The lower semicontinuous and convex envelope (greatest l.s.c. convex minorant) of `g`. -/
noncomputable def lscConvEnv {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    (g : H → EReal) (x : H) : EReal :=
  ⨆ (f : H → EReal) (_ : IsConvexEReal f) (_ : LowerSemicontinuous f) (_ : ∀ y, f y ≤ g y), f x

/-- The Fenchel conjugate `g*(y) = sup_{x ∈ H} (⟨y, x⟩ - g(x))` on a real inner product space. -/
noncomputable def fenchelConj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (y : H) : EReal :=
  ⨆ x : H, ((@inner ℝ H _ y x : ℝ) : EReal) - g x

/-- The pointwise supremum of all continuous affine minorants of `g`. -/
noncomputable def fenchelBiconj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (x : H) : EReal :=
  ⨆ (y : H) (b : ℝ) (_ : ∀ z : H, ((@inner ℝ H _ y z + b : ℝ) : EReal) ≤ g z),
    ((@inner ℝ H _ y x + b : ℝ) : EReal)

/-- 1D extended-real example: convex, nonnegative, proper, but not lower semicontinuous at `0`. -/
noncomputable def g₁ (x : ℝ) : EReal :=
  if 0 < x then 0 else if x = 0 then 1 else ⊤

/-- Two closed hyperbola branches in the upper half-plane of `ℝ²`. -/
def hyperbolaBranches : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (0 < p 0 ∧ p 0 * p 1 = 1) ∨ (p 0 < 0 ∧ (-p 0) * p 1 = 1)}

open Classical in
/-- 2D extended-real example: lower semicontinuous, yet its convex envelope is not. -/
noncomputable def g₂ (p : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if p ∈ hyperbolaBranches then 0 else if p = 0 then 1 else ⊤

theorem main :
    -- Part 1: Fenchel–Moreau envelope identity on any real Hilbert space
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (g : H → EReal),
        (∃ (a : H) (b : ℝ), ∀ x : H, ((@inner ℝ H _ a x + b : ℝ) : EReal) ≤ g x) →
        IsConvexEReal (lscConvEnv g) ∧
        LowerSemicontinuous (lscConvEnv g) ∧
        (∀ x : H, lscConvEnv g x ≤ g x) ∧
        (∀ x : H, fenchelConj (fenchelConj g) x = lscConvEnv g x) ∧
        (∀ x : H, fenchelBiconj g x = lscConvEnv g x)) ∧
    -- Part 2: Finite-valued functions on ℝⁿ with an affine minorant satisfy g** = convEnv g
    (∀ (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ),
        (∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ), ∀ x, @inner ℝ _ _ a x + b ≤ g x) →
        (∀ x, convEnv (fun z => (g z : EReal)) x ≠ ⊥ ∧
              convEnv (fun z => (g z : EReal)) x ≠ ⊤) ∧
        Continuous (fun x => (convEnv (fun z => (g z : EReal)) x).toReal) ∧
        (∀ x, fenchelConj (fenchelConj (fun z => (g z : EReal))) x =
              convEnv (fun z => (g z : EReal)) x)) ∧
    -- Part 3: 1D extended-real counterexample where convEnv g₁ is not lower semicontinuous
    (convEnv g₁ = g₁ ∧
      ¬ LowerSemicontinuous (convEnv g₁) ∧
      lscConvEnv g₁ 0 = 0 ∧ convEnv g₁ 0 = 1 ∧ lscConvEnv g₁ 0 < convEnv g₁ 0) ∧
    -- Part 4: 2D lower semicontinuous counterexample whose convex envelope is not l.s.c.
    (LowerSemicontinuous g₂ ∧
      (∀ y : ℝ, 0 < y → convEnv g₂ (WithLp.toLp 2 ![0, y]) = 0) ∧
      convEnv g₂ 0 = 1 ∧
      ¬ LowerSemicontinuous (convEnv g₂) ∧
      lscConvEnv g₂ 0 = 0 ∧ lscConvEnv g₂ 0 < convEnv g₂ 0) := by
  sorry

end OMA.S_mo_325850
