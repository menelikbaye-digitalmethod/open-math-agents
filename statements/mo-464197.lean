import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Characteristic-function control and rare events of two walks

Source: MikeG, https://mathoverflow.net/questions/464197
Credit: @davidNbreslauer

This is a negative answer in the increment-law formulation. There is a fixed
integer marginal for both walks. Given any positive frequency-error bounds and
any desired amplifications, select one joint increment law at each time.
Its characteristic function is the product of the marginal characteristic
functions times exp(z), with |z| uniformly bounded by the specified error.
Nevertheless a common singleton is more likely than its independent
probability times the specified amplification. No rate restriction is needed.

Take the increment pairs independently across times. In the window [N,2N]
with N≥1, impose the chosen singleton only at time N+1 and take the whole
line at all other times. The two path events then depend only on that single
increment. Within-pair dependence may vary across time while both marginal
laws stay fixed, as in the question.
-/

namespace OMA.S_mo_464197

/-- A Fourier character on the integers. -/
noncomputable def wave (t : ℝ) (x : ℤ) : ℂ :=
  Complex.exp (↑((x : ℝ) * t) * Complex.I)

/-- Characteristic function of a mass function on the integers. -/
noncomputable def char1 (m : ℤ → ℝ) (t : ℝ) : ℂ :=
  ∑' x : ℤ, (m x : ℂ) * wave t x

/-- Joint characteristic function of two integer increments. -/
noncomputable def char2 (J : ℤ → ℤ → ℝ) (a b : ℝ) : ℂ :=
  ∑' x : ℤ, ∑' y : ℤ, (J x y : ℂ) * wave a x * wave b y

theorem main :
    ∃ m : ℤ → ℝ, (∀ x, 0 ≤ m x) ∧ HasSum m 1 ∧
      ∀ (err amp : ℕ → ℝ), (∀ n, 0 < err n) → (∀ n, 0 ≤ amp n) →
        ∃ (J : ℕ → ℤ → ℤ → ℝ) (s : ℕ → ℤ), ∀ n,
          (∀ x y, 0 ≤ J n x y) ∧
          (∀ x, HasSum (J n x) (m x)) ∧
          (∀ y, HasSum (fun x => J n x y) (m y)) ∧
          (∀ a b : ℝ, ∃ z : ℝ, |z| ≤ err n ∧
            char2 (J n) a b = char1 m a * char1 m b * (Real.exp z : ℂ)) ∧
          0 < m (s n) ∧ amp n * (m (s n))^2 < J n (s n) (s n) := by
  sorry

end OMA.S_mo_464197
