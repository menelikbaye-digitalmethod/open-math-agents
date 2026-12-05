import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Is there a closed form of $ \displaystyle \sum_{k=0}^{\infty}{\frac{\phi^{xk}}{k!_F}}$

Source: https://mathoverflow.net/questions/402233
Credit: @yhay81

The question, with `φ = (1 + √5)/2`, the Fibonacci numbers fixed by `F_k = F_{k-1} + F_{k-2}`
and `F_0 = F_1 = 1`, and the fibonorial `k!_F`, asks for a closed form of
`∑ φ^{xk}/k!_F`. Its first step rewrites `φ^k` as `F_k φ + F_{k-1}`.

Stated here: that this rewriting is wrong with the question's own indexing, and the correct
form. With `F_k = Nat.fib (k + 1)` (so `F_0 = F_1 = 1`), the identity `φ^k = F_k φ + F_{k-1}`
fails (already for `k = 1`, where it reads `φ = φ + 1`), while `φ^{k+1} = F_k φ + F_{k-1}`
holds for every `k ≥ 1`. (With the other indexing `F_0 = 0, F_1 = 1` the asker's identity
would be right.)

Not stated here: the question itself, a closed form of the series.
-/

namespace OMA.S_mo_402233

/-- The golden ratio. -/
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

/-- The Fibonacci numbers with the question's indexing `F 0 = F 1 = 1`. -/
def F (k : ℕ) : ℝ := (Nat.fib (k + 1) : ℝ)

/-- `φ^k = F_k φ + F_{k-1}` is false with this indexing; `φ^{k+1} = F_k φ + F_{k-1}` holds. -/
theorem main :
    (¬ ∀ k : ℕ, 1 ≤ k → φ ^ k = F k * φ + F (k - 1)) ∧
      ∀ k : ℕ, 1 ≤ k → φ ^ (k + 1) = F k * φ + F (k - 1) := by
  sorry

end OMA.S_mo_402233
