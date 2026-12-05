import Mathlib

/-!
# Asymptotics of a circular multiple integral as (a, b) → (0, -1)

Source: https://mathoverflow.net/questions/173212
Credit: Sudharsan Rajendiran

Let `m ≥ 4` be even and `t_1, …, t_m > 0`. Define
`f(a, b; t) = ∫_0^{t_1} ⋯ ∫_0^{t_m} |x_1 - x_m|^a |x_2 - x_1|^b |x_3 - x_2|^a |x_4 - x_3|^b ⋯
  |x_{m-1} - x_{m-2}|^a |x_m - x_{m-1}|^b dx`
(finite when `a, b > -1` and `a + b > 2(1/m - 1)`). The asker of MathOverflow question 173212
(2014) expects, from the exact computation at `a = 0`, that as `(a, b) → (0, -1)`
`f(a, b; t) ∼ (b + 1)^{-m/2} ∏_{i = 2, 4, …, m} (t_i + t_{i-1} - |t_i - t_{i-1}|)`.

Formalization conventions:
* indices are 0-based: `x, t : Fin m → ℝ`; the factor with index `j` (`0 ≤ j < m`) is
  `|x_j - x_{j-1 mod m}|` raised to `a` if `j` is even and to `b` if `j` is odd (so `j = 0` is
  `|x_1 - x_m|^a` in the 1-based notation above); powers are `Real.rpow`;
* `f` is the Lebesgue integral over the box `∏ [0, t_i]` in `Fin m → ℝ`;
* the product on the right runs over the pairs `(t_{2k}, t_{2k+1})`, `k < m/2` (0-based);
* the asymptotic equivalence is stated as the equivalent limit
  `(b + 1)^{m/2} f(a, b; t) → ∏ (…)` (the limit is positive), as `(a, b) → (0, -1)` within the
  half-plane `b > -1`, i.e. a joint limit in `(a, b)`.
-/

namespace OMA.S_mo_173212

open MeasureTheory Filter Topology

/-- Access `x_k` for a natural index `k` (junk value `0` when `k ≥ m`). -/
def coord {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : ℝ :=
  if h : k < m then x ⟨k, h⟩ else 0

/-- The integrand `∏_j |x_j - x_{j-1 mod m}|^{a or b}`. -/
noncomputable def integrand (m : ℕ) (a b : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∏ j ∈ Finset.range m,
    |coord x j - coord x ((j + m - 1) % m)| ^ (if j % 2 = 0 then a else b)

/-- The circular multiple integral `f(a, b; t)`. -/
noncomputable def f (m : ℕ) (a b : ℝ) (t : Fin m → ℝ) : ℝ :=
  ∫ x in Set.univ.pi (fun i : Fin m => Set.Icc (0 : ℝ) (t i)), integrand m a b x

/-- The conjectured constant `∏_{k < m/2} (t_{2k} + t_{2k+1} - |t_{2k+1} - t_{2k}|)`. -/
noncomputable def C {m : ℕ} (t : Fin m → ℝ) : ℝ :=
  ∏ k ∈ Finset.range (m / 2),
    (coord t (2 * k + 1) + coord t (2 * k) - |coord t (2 * k + 1) - coord t (2 * k)|)

theorem main :
    ∀ m : ℕ, 4 ≤ m → Even m → ∀ t : Fin m → ℝ, (∀ i, 0 < t i) →
      Tendsto (fun p : ℝ × ℝ => (p.2 + 1) ^ (m / 2) * f m p.1 p.2 t)
        (𝓝[{p : ℝ × ℝ | -1 < p.2}] ((0 : ℝ), (-1 : ℝ))) (𝓝 (C t)) := by
  sorry

end OMA.S_mo_173212
