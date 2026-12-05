import Mathlib

/-!
# Relations between Koutschan-Krattenthaler-Schlosser determinants

Source: C. Koutschan, C. Krattenthaler, M. Schlosser, *Determinant evaluations inspired by Di
Francesco's determinant for twenty-vertex configurations*, https://arxiv.org/abs/2401.08481
(Section 10, Conjecture 23, identities (10.10)-(10.12))

With the binomial coefficient (1.2), `binom(x, p) = x (x-1) ⋯ (x-p+1) / p!` for `p ≥ 0` and
`0` for `p < 0`, let
`G_{α,β,γ,δ}(n) = det_{0 ≤ i,j ≤ n-1} (2^{i+β} binom(i+4j+γ, 4j+α) + binom(-i+4j+δ, 4j+α))`.

Conjecture 23 consists of the product evaluations (10.5)-(10.9) and, moreover, the identities
below, conjectured for all `n ≥ 3`. This file states the identities (10.10)-(10.12):
* `G_{3,0,3,3}(n) = (2/3) G_{0,1,-2,-4}(n+1) = -(1/672) G_{1,3,-2,-8}(n+1)
  = (1/63) G_{5,4,3,-5}(n) = (4/1002001) G_{6,6,3,-9}(n) = -(8/5) G_{9,5,8,-2}(n-1)`;
* `G_{1,1,0,-2}(n) = -(1/49) G_{2,3,0,-6}(n) = -(2/7) G_{6,4,5,-3}(n-1)
  = -(4/5577) G_{7,6,5,-7}(n-1)`;
* `G_{2,1,2,0}(n) = 2 G_{7,4,7,-1}(n-1)`.

## Formalization notes

* `binom x p` uses Mathlib's generalized binomial `Ring.choose` for `p ≥ 0`.
* Determinants are over `ℚ`; `G … 0 = 1`.
-/

namespace OMA.S_arxiv_2401_08481

/-- The binomial coefficient (1.2): `x(x-1)⋯(x-p+1)/p!` for `p ≥ 0`, and `0` for `p < 0`. -/
noncomputable def binom (x : ℚ) (p : ℤ) : ℚ :=
  if p < 0 then 0 else Ring.choose x p.toNat

/-- `G_{α,β,γ,δ}(n) = det_{0≤i,j≤n−1} (2^{i+β} binom(i+4j+γ, 4j+α) + binom(−i+4j+δ, 4j+α))`. -/
noncomputable def G (α β γ δ : ℤ) (n : ℕ) : ℚ :=
  (Matrix.of fun i j : Fin n =>
    (2 : ℚ) ^ ((i : ℤ) + β) * binom ((i : ℚ) + 4 * (j : ℚ) + γ) (4 * (j : ℤ) + α)
      + binom (-(i : ℚ) + 4 * (j : ℚ) + δ) (4 * (j : ℤ) + α)).det

/-- Identities (10.10)-(10.12) of Conjecture 23 of Koutschan, Krattenthaler and Schlosser. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      (G 3 0 3 3 n = 2 / 3 * G 0 1 (-2) (-4) (n + 1) ∧
        2 / 3 * G 0 1 (-2) (-4) (n + 1) = -(1 / 672) * G 1 3 (-2) (-8) (n + 1) ∧
        -(1 / 672) * G 1 3 (-2) (-8) (n + 1) = 1 / 63 * G 5 4 3 (-5) n ∧
        1 / 63 * G 5 4 3 (-5) n = 4 / 1002001 * G 6 6 3 (-9) n ∧
        4 / 1002001 * G 6 6 3 (-9) n = -(8 / 5) * G 9 5 8 (-2) (n - 1)) ∧
      (G 1 1 0 (-2) n = -(1 / 49) * G 2 3 0 (-6) n ∧
        -(1 / 49) * G 2 3 0 (-6) n = -(2 / 7) * G 6 4 5 (-3) (n - 1) ∧
        -(2 / 7) * G 6 4 5 (-3) (n - 1) = -(4 / 5577) * G 7 6 5 (-7) (n - 1)) ∧
      G 2 1 2 0 n = 2 * G 7 4 7 (-1) (n - 1) := by
  sorry

end OMA.S_arxiv_2401_08481
