import Mathlib

/-!
# Explicit and fast error bounds for approximating continuous functions

Source: https://mathoverflow.net/questions/442057 (MathOverflow question 442057, CC BY-SA).

Given `f : [0, 1] → ℝ`, the question asks for explicit, calculable, zero-hidden-constant uniform
error bounds for polynomial approximations in Bernstein form of degree `n` (using no
transcendental or trigonometric functions) across smoothness classes, achieving `O(1/n^(r/2))`
when the `(r - 1)`-th derivative is Lipschitz.

Reading choices and formalization:
- `bernsteinBasis n k x := (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)`,
  `bernsteinPoly n a x := ∑ k ∈ Finset.range (n + 1), a k * bernsteinBasis n k x`,
  `bernsteinOp n f x := bernsteinPoly n (fun k => f ((k : ℝ) / n)) x`.
- Micchelli's 2nd-order iterated Boolean sum `booleanSum2 n f x := 2 * bernsteinOp n f x -
  bernsteinOp n (bernsteinOp n f) x` stays purely in degree-`n` Bernstein form with rational
  combinations of function evaluations (no transcendental/trigonometric functions) and breaks
  the classical `O(1/n)` saturation barrier of the Bernstein operator to achieve `O(1/n²)`.
- `modCont f δ` is the modulus of continuity of `f` on `[0, 1]`.
- Differentiability on `[0, 1]` is stated via `HasDerivWithinAt` on `Set.Icc 0 1`.

All five main results are combined in `theorem main`:
1. Exact Bernstein central moments (`k = 0, 1, 2, 3, 4`), nonnegativity, contraction property,
   and sharp uniform upper bounds (`≤ 1 / (4 n)`, `|·| ≤ 1 / (8 n²)`, `≤ 3 / (16 n²)`).
2. Popoviciu's explicit zero-hidden-constant modulus-of-continuity bound: for every
   `ContinuousOn f (Set.Icc 0 1)`, `1 ≤ n`, `x ∈ [0, 1]`,
   `|bernsteinOp n f x - f x| ≤ (5 / 4) * modCont f (1 / Real.sqrt n)`.
3. Explicit sharp bounds for Lipschitz (`r = 1`: `|B_n f x - f x| ≤ L / (2 √n)`) and `C^{1,1}`
   (`r = 2`: `|B_n f x - f x| ≤ L / (8 n)`), with exact sharpness on `f(x) = x²` at `x = 1/2`.
4. Breaking the `O(1/n)` saturation barrier for `C^{3,1}` (`r = 4`) via `booleanSum2 n f`:
   Bernstein-form representation and explicit zero-hidden-constant `O(1/n²)` error bound
   `|booleanSum2 n f x - f x| ≤ M₂ / (8 n²) + M₃ / (6 n²) + L₃ / (32 n²)`
   (which is sharp on quadratics).
5. Exact quadratic comparison on `f(x) = x²`: `bernsteinOp n (·^2) x - x² = x (1 - x) / n`
   vs `booleanSum2 n (·^2) x - x² = x (1 - x) / n²` (an exact factor-of-`n` improvement).
-/

namespace OMA.S_mo_442057

/-- Bernstein basis polynomial `b_{n, k}(x) = choose(n, k) x^k (1 - x)^(n - k)`. -/
def bernsteinBasis (n k : ℕ) (x : ℝ) : ℝ :=
  (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)

/-- General polynomial of degree `n` in Bernstein form with coefficients `a`. -/
def bernsteinPoly (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k * bernsteinBasis n k x

/-- The Bernstein operator `B_n f(x) = ∑_{k=0}^n f(k/n) b_{n, k}(x)`. -/
noncomputable def bernsteinOp (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  bernsteinPoly n (fun k => f ((k : ℝ) / n)) x

/-- Micchelli's 2nd-order iterated Boolean sum `U_{n, 2} f = 2 B_n f - B_n(B_n f)`. -/
noncomputable def booleanSum2 (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * bernsteinOp n f x - bernsteinOp n (bernsteinOp n f) x

/-- Modulus of continuity `ω_f(δ)` of `f` on `[0, 1]`. -/
noncomputable def modCont (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
    |y - x| ≤ δ ∧ d = |f y - f x|}

theorem main :
    -- (1) Exact Bernstein central moments (0, 1, 2, 3, 4), bounds, and contraction
    (∀ (n : ℕ) (x : ℝ), 1 ≤ n → x ∈ Set.Icc (0 : ℝ) 1 →
      bernsteinOp n (fun _ => 1) x = 1 ∧
      (∀ k : ℕ, 0 ≤ bernsteinBasis n k x) ∧
      (∀ (h : ℝ → ℝ) (M : ℝ), 0 ≤ M → (∀ y ∈ Set.Icc (0 : ℝ) 1, |h y| ≤ M) →
        |bernsteinOp n h x| ≤ M) ∧
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) * bernsteinBasis n k x = 0) ∧
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * bernsteinBasis n k x =
        x * (1 - x) / n) ∧
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * bernsteinBasis n k x ≤
        1 / (4 * (n : ℝ))) ∧
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 3 * bernsteinBasis n k x =
        x * (1 - x) * (1 - 2 * x) / (n : ℝ) ^ 2) ∧
      (|∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 3 * bernsteinBasis n k x| ≤
        1 / (8 * (n : ℝ) ^ 2)) ∧
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 4 * bernsteinBasis n k x =
        3 * x ^ 2 * (1 - x) ^ 2 / (n : ℝ) ^ 2 +
          x * (1 - x) * (1 - 6 * x * (1 - x)) / (n : ℝ) ^ 3) ∧
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 4 * bernsteinBasis n k x ≤
        3 / (16 * (n : ℝ) ^ 2))) ∧
    -- (2) Popoviciu's explicit modulus-of-continuity bound (5/4)
    (∀ (f : ℝ → ℝ) (n : ℕ) (x : ℝ),
      ContinuousOn f (Set.Icc (0 : ℝ) 1) → 1 ≤ n → x ∈ Set.Icc (0 : ℝ) 1 →
      |bernsteinOp n f x - f x| ≤ (5 / 4 : ℝ) * modCont f (1 / Real.sqrt n)) ∧
    -- (3) Explicit sharp bounds for Lipschitz (r = 1) and C^{1,1} (r = 2)
    (∀ (f : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ),
      0 ≤ L → (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f v - f u| ≤ L * |v - u|) →
      1 ≤ n → x ∈ Set.Icc (0 : ℝ) 1 →
      |bernsteinOp n f x - f x| ≤ L / (2 * Real.sqrt n)) ∧
    (∀ (f f' : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ),
      0 ≤ L →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc (0 : ℝ) 1) t) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f' v - f' u| ≤ L * |v - u|) →
      1 ≤ n → x ∈ Set.Icc (0 : ℝ) 1 →
      |bernsteinOp n f x - f x| ≤ L / (8 * (n : ℝ))) ∧
    -- (4) Breaking O(1/n) saturation via Micchelli's U_{n, 2} for C^{3,1} (r = 4)
    (∀ (f : ℝ → ℝ) (n : ℕ) (x : ℝ),
      booleanSum2 n f x =
        bernsteinPoly n (fun k => 2 * f ((k : ℝ) / n) - bernsteinOp n f ((k : ℝ) / n)) x) ∧
    (∀ (f f' f'' f''' : ℝ → ℝ) (M₂ M₃ L₃ : ℝ) (n : ℕ) (x : ℝ),
      0 ≤ M₂ → 0 ≤ M₃ → 0 ≤ L₃ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc (0 : ℝ) 1) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Set.Icc (0 : ℝ) 1) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f'' (f''' t) (Set.Icc (0 : ℝ) 1) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |f'' t| ≤ M₂) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |f''' t| ≤ M₃) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f''' v - f''' u| ≤ L₃ * |v - u|) →
      1 ≤ n → x ∈ Set.Icc (0 : ℝ) 1 →
      |booleanSum2 n f x - f x| ≤
        M₂ / (8 * (n : ℝ) ^ 2) + M₃ / (6 * (n : ℝ) ^ 2) + L₃ / (32 * (n : ℝ) ^ 2)) ∧
    -- (5) Exact quadratic comparison on f(x) = x^2
    (∀ (n : ℕ) (x : ℝ), 1 ≤ n →
      bernsteinOp n (fun t => t ^ 2) x - x ^ 2 = x * (1 - x) / (n : ℝ) ∧
      booleanSum2 n (fun t => t ^ 2) x - x ^ 2 = x * (1 - x) / (n : ℝ) ^ 2 ∧
      |bernsteinOp n (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2| = 1 / (4 * (n : ℝ)) ∧
      |booleanSum2 n (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2| = 1 / (4 * (n : ℝ) ^ 2)) := by
  sorry

end OMA.S_mo_442057
