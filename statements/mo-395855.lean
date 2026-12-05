import Mathlib

namespace OMA.S_mo_395855

/-- A function `g : E → EReal` taking values in `(-∞, ∞]` is convex if `g x ≠ ⊥` everywhere
and `g (a • x + b • y) ≤ (a : EReal) * g x + (b : EReal) * g y` for all `0 ≤ a, b` with
`a + b = 1`. -/
def ERealConvex {E : Type*} [AddCommMonoid E] [Module ℝ E] (g : E → EReal) : Prop :=
  (∀ x, g x ≠ ⊥) ∧
    ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      g (a • x + b • y) ≤ (a : EReal) * g x + (b : EReal) * g y

/-- A function `f : E → ENNReal` is quasiconvex if every sublevel set `{x | f x ≤ t}` is
convex. -/
def Quasiconvex {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → ENNReal) : Prop :=
  ∀ t : ENNReal, Convex ℝ {x : E | f x ≤ t}

/-- MathOverflow #395855: If `f : ℝ^d → [0, ∞]` is quasiconvex and lower semicontinuous with
nonempty bounded effective domain `{x | f x ≠ ⊤}` and `f 0 = ⊤`, then there exists a convex
lower semicontinuous function `g : ℝ^d → (-∞, ∞]` dominated by `f` such that `g 0 = ⊤`. -/
theorem main :
    ∀ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ENNReal),
      Quasiconvex f →
      LowerSemicontinuous f →
      {x : EuclideanSpace ℝ (Fin d) | f x ≠ ⊤}.Nonempty →
      Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) | f x ≠ ⊤} →
      f 0 = ⊤ →
      ∃ g : EuclideanSpace ℝ (Fin d) → EReal,
        ERealConvex g ∧
        LowerSemicontinuous g ∧
        (∀ x, g x ≤ (f x : EReal)) ∧
        g 0 = ⊤ := by
  sorry

end OMA.S_mo_395855
