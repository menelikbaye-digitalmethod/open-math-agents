import Mathlib

/-!
# Increment recurrences and the two-row formula for half-space log-gamma partition functions

Source: https://arxiv.org/abs/2203.11037 (Guillaume Barraquand, Ivan Corwin, Stationary measures
for the log-gamma polymer and KPZ equation in half-space; Section 2.1 (One-row stationary measures),
the display after the recurrence, and Section 2.3, the display for m = 2 in the proof of the
half-space log-gamma theorem (TeX labels eq:recurrenceforincrements, eq:explicittworowinitialdata))

> The partition function satisfies the recurrence [...]
> Z^stat_u(n,m) = ϖ_{n,m}(Z^stat_u(n−1,m) + Z^stat_u(n,m−1)),
> where we fix Z^stat_u(n,m) ≡ 0 for (n,m) ∉ {(i,j) ∈ ℤ²_{>0} : i ≥ j}. Hence, we have
> U_{n,m} = ϖ_{n,m}(1 + U_{n,m−1}/V_{n−1,m}),  V_{n,m} = ϖ_{n,m}(1 + V_{n−1,m}/U_{n,m−1}).
> [...]
> For m=2
> Z^stat_{u,v}(2+k,2)/Z^stat_{u,v}(2,2) = (1/ϖ_{2,2}) ∑_{ℓ=2}^{k+2} ∏_{i=3}^{ℓ} ϖ_{i,1} ∏_{j=ℓ}^{k+2} ϖ_{j,2}

with U_{n,m} = Z^stat_u(n,m)/Z^stat_u(n−1,m), V_{n,m} = Z^stat_u(n,m)/Z^stat_u(n,m−1).

What is stated: these pathwise (deterministic) identities, for an arbitrary family of positive
weights ϖ_{i,j} and a function Z on the octant that vanishes off the octant, is positive at (1,1)
and satisfies the polymer recurrence at every other point of the octant (this is the partition
function of the half-space polymer, up to the positive normalisation Z(1,1); the paper's
Z^stat_u = Z/ϖ_{1,1} and Z^stat_{u,v} = Z/ϖ_{2,1} are such functions, and the paper's weights are
random with inverse-gamma laws, which play no role in these identities). Conclusions: (1) Z is
positive on the octant (so the ratios are well defined there); (2) the increment recurrences, at every
bulk point n > m ≥ 2 (the points where all ratios involved are ratios of values inside the
octant; at m = 1 or n = m some denominators are values off the octant, which are 0); (3) the
two-row formula for every k ≥ 0.

Conventions: points are pairs of naturals; the octant is {(n, m) | 1 ≤ m ≤ n}; `w i j` = ϖ_{i,j},
`Z n m` = the partition function at (n, m); `U Z n m` = Z(n,m)/Z(n−1,m), `V Z n m` = Z(n,m)/Z(n,m−1)
(natural-number subtraction only occurs at indices ≥ 1 in the conclusions); products and sums over
`Finset.Icc a b` are over a ≤ i ≤ b (empty products are 1).
-/

namespace OMA.S_arxiv_2203_11037

/-- Horizontal increment U_{n,m} = Z(n,m)/Z(n−1,m). -/
noncomputable def U (Z : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ := Z n m / Z (n - 1) m

/-- Vertical increment V_{n,m} = Z(n,m)/Z(n,m−1). -/
noncomputable def V (Z : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ := Z n m / Z n (m - 1)

theorem main :
    ∀ (w Z : ℕ → ℕ → ℝ),
      (∀ i j, 0 < w i j) →
      0 < Z 1 1 →
      (∀ n m, ¬ (1 ≤ m ∧ m ≤ n) → Z n m = 0) →
      (∀ n m, 1 ≤ m → m ≤ n → (n, m) ≠ (1, 1) →
        Z n m = w n m * (Z (n - 1) m + Z n (m - 1))) →
      (∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m) ∧
      (∀ n m, 2 ≤ m → m < n →
        U Z n m = w n m * (1 + U Z n (m - 1) / V Z (n - 1) m) ∧
        V Z n m = w n m * (1 + V Z (n - 1) m / U Z n (m - 1))) ∧
      (∀ k : ℕ, Z (2 + k) 2 / Z 2 2 =
        1 / w 2 2 * ∑ l ∈ Finset.Icc 2 (k + 2),
          (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2) := by
  sorry

end OMA.S_arxiv_2203_11037
