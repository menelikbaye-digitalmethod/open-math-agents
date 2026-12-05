import Mathlib

/-!
# arXiv:2606.02870 — On maximal Dynkin friezes

Source: https://arxiv.org/abs/2606.02870

Positive integral Dynkin friezes of type `Δ_n` are in bijection with the positive integral
points of the affine variety `Y_{Δ_n}` (de Saint Germain–Huang–Lu; Proposition 2.3 of the paper),
the first `n` coordinates of a point being the first diagonal of the frieze.  For the types
`B_n` and `D_n` the defining equations of `Y_{Δ_n}` are (Section 2 of the paper)

* `B_n`: `x₁y₁ = x₂ + 1`, `x₂y₂ = x₁² + x₃`, `xᵢyᵢ = x_{i-1} + x_{i+1}` (`3 ≤ i ≤ n-1`),
  `xₙyₙ = x_{n-1} + 1`;
* `D_n`: `x₁y₁ = x₃ + 1`, `x₂y₂ = x₃ + 1`, `x₃y₃ = x₁x₂ + x₄`,
  `xᵢyᵢ = x_{i-1} + x_{i+1}` (`4 ≤ i ≤ n-1`), `xₙyₙ = x_{n-1} + 1`.

The main results (Theorems 3.1 and 3.3, which give Theorem 1.2:
`u_{B_n,ℕ} ≥ F_{n+1}F_{n+2} - 1` and `u_{D_n,ℕ} ≥ F_nF_{n+1} - 1`) are the explicit
constructions of positive integral frieze points:

* for every `n ≥ 3` there is a positive integral point of `Y_{B_n}` with
  `x₂ = F_{n+1}F_{n+2} - 1`, and `x₂` is the largest coordinate of the point;
* for every `n ≥ 4` there is a positive integral point of `Y_{D_n}` with
  `x₃ = F_nF_{n+1} - 1`, and `x₃` is the largest coordinate of the point.

Here `F_k = Nat.fib k` (`F₀ = 0`, `F₁ = 1`).  Points are encoded by two maps `x y : ℕ → ℕ`,
only the values at indices `1, …, n` being relevant.
-/

namespace OMA.S_arxiv_2606_02870

/-- `(x₁, …, xₙ; y₁, …, yₙ)` is a positive integral point of `Y_{B_n}` (`n ≥ 3`). -/
def IsBnPoint (n : ℕ) (x y : ℕ → ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n → 0 < x i ∧ 0 < y i) ∧
  x 1 * y 1 = x 2 + 1 ∧
  x 2 * y 2 = x 1 ^ 2 + x 3 ∧
  (∀ i, 3 ≤ i → i ≤ n - 1 → x i * y i = x (i - 1) + x (i + 1)) ∧
  x n * y n = x (n - 1) + 1

/-- `(x₁, …, xₙ; y₁, …, yₙ)` is a positive integral point of `Y_{D_n}` (`n ≥ 4`). -/
def IsDnPoint (n : ℕ) (x y : ℕ → ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n → 0 < x i ∧ 0 < y i) ∧
  x 1 * y 1 = x 3 + 1 ∧
  x 2 * y 2 = x 3 + 1 ∧
  x 3 * y 3 = x 1 * x 2 + x 4 ∧
  (∀ i, 4 ≤ i → i ≤ n - 1 → x i * y i = x (i - 1) + x (i + 1)) ∧
  x n * y n = x (n - 1) + 1

/-- Theorems 3.1 and 3.3 of arXiv:2606.02870. -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → ∃ x y : ℕ → ℕ, IsBnPoint n x y ∧
        x 2 = Nat.fib (n + 1) * Nat.fib (n + 2) - 1 ∧
        ∀ i, 1 ≤ i → i ≤ n → x i ≤ x 2 ∧ y i ≤ x 2) ∧
    (∀ n : ℕ, 4 ≤ n → ∃ x y : ℕ → ℕ, IsDnPoint n x y ∧
        x 3 = Nat.fib n * Nat.fib (n + 1) - 1 ∧
        ∀ i, 1 ≤ i → i ≤ n → x i ≤ x 3 ∧ y i ≤ x 3) := by
  sorry

end OMA.S_arxiv_2606_02870
