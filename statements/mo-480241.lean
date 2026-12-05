import Mathlib

open MeasureTheory

namespace OMA.S_mo_480241

/-!
MathOverflow 480241: on the unit ball `B ⊂ ℝⁿ` let `L u = -div (a ∇u)` with
`a ∈ C^∞(B; [0, ∞))`, `a 0 = 0` and `a x > 0` for `x ≠ 0`.  Is
`T : u ↦ (L u, tr u)`, `W^{2,2}(B) → L²(B) × (boundary space)`, still Fredholm?

Answer: no, for every such `a` (and every choice of boundary space).  Since
`W^{2,2}(B) ↪ L²(B)` is compact, Peetre's lemma says `T` has finite-dimensional
kernel and closed range (is upper semi-Fredholm, in particular if it is Fredholm)
if and only if the a priori estimate
`‖u‖²_{W^{2,2}} ≤ C (‖L u‖²_{L²} + ‖tr u‖² + ‖u‖²_{L²})` holds.  We show that this
estimate already fails on `C_c^∞(B)`, where `tr u = 0`: no constant `C` works.
(When `a > 0` on `closure B`, elliptic regularity gives exactly this estimate.)

All integrals are over `ℝⁿ`; for `u` smooth with compact support in `B` the
integrands vanish outside `B`, so these are the integrals over `B`.
-/

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The divergence-form operator `L u = -div (a ∇u) = -∑ᵢ ∂ᵢ (a ∂ᵢ u)`. -/
noncomputable def L {n : ℕ} (a u : E n → ℝ) (x : E n) : ℝ :=
  -∑ i : Fin n, fderiv ℝ (fun y => a y * fderiv ℝ u y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1)

/-- The squared `W^{2,2}` norm `‖u‖²_{L²} + ‖∇u‖²_{L²} + ‖D²u‖²_{L²}`. -/
noncomputable def sobolevSq {n : ℕ} (u : E n → ℝ) : ℝ :=
  (∫ x, u x ^ 2) + (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, ‖iteratedFDeriv ℝ 2 u x‖ ^ 2

/-- For every degenerate coefficient `a` (smooth and nonnegative on the unit ball,
vanishing exactly at the origin) there is no constant `C` with
`‖u‖²_{W^{2,2}} ≤ C (‖L u‖²_{L²} + ‖u‖²_{L²})` for all `u ∈ C_c^∞(B)`; hence
`T u = (L u, tr u)` is not Fredholm (not even upper semi-Fredholm). -/
theorem main :
    ∀ (n : ℕ) (hn : 0 < n) (a : E n → ℝ) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Metric.ball 0 1)) (ha_nonneg : ∀ x ∈ Metric.ball (0 : E n) 1, 0 ≤ a x) (ha0 : a 0 = 0) (ha_pos : ∀ x ∈ Metric.ball (0 : E n) 1, x ≠ 0 → 0 < a x),
     
    ¬ ∃ C : ℝ, ∀ u : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
        tsupport u ⊆ Metric.ball 0 1 →
        sobolevSq u ≤ C * ((∫ x, L a u x ^ 2) + ∫ x, u x ^ 2) := by
  sorry

end OMA.S_mo_480241
