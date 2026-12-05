import Mathlib

/-!
# Lattice points in Heisenberg dilates of the Cygan-Korányi ball: the exponent κ_q

Source: https://arxiv.org/abs/1912.06263
Credit: Sudharsan Rajendiran

Yoav A. Gath, On an analogue of the Gauss circle problem for the Heisenberg groups
(arXiv:1912.06263). For an integer `q ≥ 1` and `x > 0` let
`E_q(x) = |ℤ^(2q+1) ∩ δ_x B| - vol(B) x^(2q+2)`, where
`B = {(v, w) ∈ ℝ^(2q) × ℝ : N(v, w) ≤ 1}`, `N(v, w) = (|v|₂^4 + w^2)^(1/4)` is the Cygan-Korányi
norm and `δ_x (v, w) = (x v, x^2 w)` are the Heisenberg dilations. Set
`κ_q = sup {α > 0 : E_q(x) ≪ x^(2q+2-α)}`. The paper proves `κ_q ≥ 8/3` for `q ≥ 3` and
conjectures that `κ_q = 3` (for `q ≥ 3`). We state this conjecture.

Conventions: points of `ℝ^(2q) × ℝ` are `(Fin (2 * q) → ℝ) × ℝ` with Lebesgue (product) measure.
Since `N ∘ δ_x = x N`, a lattice point `(z, z')` lies in `δ_x B` iff `N(z, z') ≤ x`, i.e. (for
`x > 0`) iff `|z|₂^4 + z'^2 ≤ x^4`. The relation `E_q(x) ≪ x^(2q+2-α)` is read as
`Asymptotics.IsBigO` as the real variable `x → ∞`.
-/

namespace OMA.S_arxiv_1912_06263

/-- The Cygan-Korányi unit ball `B = {(v, w) : |v|₂^4 + w^2 ≤ 1}` in `ℝ^(2q) × ℝ`. -/
def ball (q : ℕ) : Set ((Fin (2 * q) → ℝ) × ℝ) :=
  {p | (∑ i, p.1 i ^ 2) ^ 2 + p.2 ^ 2 ≤ 1}

/-- The number of lattice points `(z, z') ∈ ℤ^(2q) × ℤ` in the Heisenberg dilate `δ_x B`,
i.e. with `|z|₂^4 + z'^2 ≤ x^4`. -/
noncomputable def latticeCount (q : ℕ) (x : ℝ) : ℕ :=
  Set.ncard {p : (Fin (2 * q) → ℤ) × ℤ |
    (∑ i, ((p.1 i : ℤ) : ℝ) ^ 2) ^ 2 + ((p.2 : ℤ) : ℝ) ^ 2 ≤ x ^ 4}

/-- The error term `E_q(x) = |ℤ^(2q+1) ∩ δ_x B| - vol(B) x^(2q+2)`. -/
noncomputable def E (q : ℕ) (x : ℝ) : ℝ :=
  (latticeCount q x : ℝ) - (MeasureTheory.volume (ball q)).toReal * x ^ (2 * q + 2)

/-- `κ_q = sup {α > 0 : E_q(x) = O(x^(2q+2-α)) as x → ∞}`. -/
noncomputable def kappa (q : ℕ) : ℝ :=
  sSup {α : ℝ | 0 < α ∧
    Asymptotics.IsBigO Filter.atTop (E q) (fun x : ℝ => x ^ ((2 * q + 2 : ℝ) - α))}

/-- Conjecture (Gath): `κ_q = 3` for every `q ≥ 3`. -/
theorem main : ∀ q : ℕ, 3 ≤ q → kappa q = 3 := by
  sorry

end OMA.S_arxiv_1912_06263
