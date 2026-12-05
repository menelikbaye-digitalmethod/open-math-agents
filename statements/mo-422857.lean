import Mathlib

/-!
# MathOverflow 422857: Zero-curvature formulation of the Camassa-Holm hierarchy

Source: https://mathoverflow.net/questions/422857
Credit: @YevhenDiachenko0

The zero-curvature equation `-V_{n,x} + [U, V_n] = 0` with the matrices of the post is equivalent
(for `z ≠ 0`) to the three scalar equations displayed there, with `q = 4u - u_xx`:
`F_{n,x} = 2(G_n - F_n)`, `z G_{n,x} = q F_n - H_n`, `H_{n,x} = 2 H_n - 2 q G_n`.
With the polynomial ansatz `F_n(z) = ∑_{l=0}^n f_{n-l} z^l` (same for `G_n`, `H_n`) and `f_0 = 1`,
the post asks how to obtain Gesztesy-Holden's recursion
`f_{l,x} = -2 (4 - ∂_xx)^{-1} [2 q f_{l-1,x} + (4u_x - u_xxx) f_{l-1}]`, `1 ≤ l ≤ n`.
The operator `4 - ∂_xx` has a kernel (`e^{±2x}`), so the identity is read as: applying `4 - ∂_xx`
to `f_{l,x}` gives the bracket, i.e. `4 f_{l,x} - f_{l,xxx} = -2 [ ... ]`.
Here `u`, `f_l`, `g_l`, `h_l` are smooth real functions of `x ∈ ℝ`, `∂_x` is `deriv`, and the three
equations are assumed for all real `z` and `x`. The claim is stated for every `n` and `1 ≤ l ≤ n`.
-/

namespace OMA.S_mo_422857

theorem main : ∀ (n : ℕ) (u : ℝ → ℝ) (f g h : ℕ → ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) u →
    (∀ l, ContDiff ℝ (⊤ : ℕ∞) (f l)) → (∀ l, ContDiff ℝ (⊤ : ℕ∞) (g l)) →
    (∀ l, ContDiff ℝ (⊤ : ℕ∞) (h l)) →
    (∀ x, f 0 x = 1) →
    (∀ z x : ℝ, deriv (fun y => ∑ l ∈ Finset.range (n + 1), f (n - l) y * z ^ l) x
        = 2 * (∑ l ∈ Finset.range (n + 1), g (n - l) x * z ^ l
              - ∑ l ∈ Finset.range (n + 1), f (n - l) x * z ^ l)) →
    (∀ z x : ℝ, z * deriv (fun y => ∑ l ∈ Finset.range (n + 1), g (n - l) y * z ^ l) x
        = (4 * u x - deriv (deriv u) x) * ∑ l ∈ Finset.range (n + 1), f (n - l) x * z ^ l
          - ∑ l ∈ Finset.range (n + 1), h (n - l) x * z ^ l) →
    (∀ z x : ℝ, deriv (fun y => ∑ l ∈ Finset.range (n + 1), h (n - l) y * z ^ l) x
        = 2 * ∑ l ∈ Finset.range (n + 1), h (n - l) x * z ^ l
          - 2 * (4 * u x - deriv (deriv u) x) * ∑ l ∈ Finset.range (n + 1), g (n - l) x * z ^ l) →
    ∀ l, 1 ≤ l → l ≤ n → ∀ x : ℝ,
      4 * deriv (f l) x - deriv (deriv (deriv (f l))) x
        = -2 * (2 * (4 * u x - deriv (deriv u) x) * deriv (f (l - 1)) x
            + (4 * deriv u x - deriv (deriv (deriv u)) x) * f (l - 1) x) := by
  sorry

end OMA.S_mo_422857
