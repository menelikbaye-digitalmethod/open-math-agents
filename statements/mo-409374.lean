import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The advantage in an independent binomial coin contest

Source: https://mathoverflow.net/questions/409374
Credit: @MMexicann
-/

namespace OMA.S_mo_409374

/-- One-round expectation on the score difference, with weights for a win, loss, and tie. -/
noncomputable def advance (a b c : ℝ) : Module.End ℝ (ℤ → ℝ) where
  toFun f z := a * f (z + 1) + b * f (z - 1) + c * f z
  map_add' f g := by
    funext z
    simp only [Pi.add_apply]
    ring
  map_smul' r f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def score : ℤ → ℝ := fun z => if 0 < z then 1 else if z < 0 then -1 else 0

/-- The difference between the probabilities of a larger and a smaller head count.
The round weights come from two independent Bernoulli trials with probabilities `p` and `q`. -/
noncomputable def advantage (k : ℕ) (p q : ℝ) : ℝ :=
  ((advance (p * (1 - q)) ((1 - p) * q) (p * q + (1 - p) * (1 - q))) ^ k) score 0

theorem main :
    ∀ (p q : ℝ) (k : ℕ), 0 ≤ q → q ≤ p → p ≤ 1 → 1 ≤ k →
    p - q ≤ advantage k p q := by
  sorry

end OMA.S_mo_409374
