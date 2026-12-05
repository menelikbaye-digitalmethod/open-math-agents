import Mathlib

/-!
# OEIS A353195: Coefficients of the open mirror map of P2

Source: https://oeis.org/A353195
Credit: Sudharsan Rajendiran

Let `F(z) = ∑_(k>0) (-1)^k (3k)! / (k (k!)^3) z^k`, let `Q(z) = z exp(F(z))` and let `z(Q)` be its
compositional inverse (the closed mirror map). The open mirror map is
`M(Q) = exp(F(z(Q))/3) = 1 - 2Q + 5Q^2 - 32Q^3 + 286Q^4 - ...`; A353195 (offset 1) lists the
coefficients of `Q^n` for `n ≥ 1` without their sign `(-1)^n` (the data are `2, 5, 32, 286, ...`).

A364973(n) is the number of degree `n` rational curves in the complex projective plane with an
order `3n-1` local tangency constraint. We use the recursive formula of Mikhalkin-Siegel (2023)
for it, as in the entry's program: `b(1) = 1` and, for `n ≥ 2`,
`b(n) = (3n-2)! (1/(n!)^3 - ∑ ∏_(m ∈ p) (3m-1) b(m) / (k! (3n-k)!))`, the sum running over the
ordered compositions `p` of `n` with `k ≥ 2` parts.

Kyler Siegel conjectured (Jul 06 2024) that A353195(n) = (3n-1) A364973(n). We state it for
`n ≥ 1` as `(-1)^n [Q^n] M(Q) = (3n-1) b(n)` over `ℚ`, for any power series `z(Q)` with zero
constant term and `Q(z(Q)) = Q` (such an inverse exists and is unique).
Composition of power series is `PowerSeries.subst` (inner series first).
-/

namespace OMA.S_oeis_a353195

open PowerSeries

/-- `F(z) = ∑_(k>0) (-1)^k (3k)! / (k (k!)^3) z^k`. -/
noncomputable def F : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else
    (-1) ^ k * (Nat.factorial (3 * k) : ℚ) / ((k : ℚ) * (Nat.factorial k : ℚ) ^ 3)

/-- `Q(z) = z exp(F(z))`. -/
noncomputable def Qz : PowerSeries ℚ := X * PowerSeries.subst F (PowerSeries.exp ℚ)

/-- `exp(F(z)/3)`. -/
noncomputable def E3 : PowerSeries ℚ := PowerSeries.subst (C (1 / 3 : ℚ) * F) (PowerSeries.exp ℚ)

/-- The next value of the Mikhalkin-Siegel recursion, given the list `L` of earlier values
(`L.getD m 0 = b(m)` for `m < N`). -/
noncomputable def step (N : ℕ) (L : List ℚ) : ℚ :=
  if N = 1 then 1 else
    (Nat.factorial (3 * N - 2) : ℚ) *
      (1 / (Nat.factorial N : ℚ) ^ 3 -
        ∑ c : Composition N, if 2 ≤ c.length then
          (c.blocks.map fun m => ((3 * m - 1 : ℕ) : ℚ) * L.getD m 0).prod /
            ((Nat.factorial c.length : ℚ) * (Nat.factorial (3 * N - c.length) : ℚ))
        else 0)

/-- The list `[b(0), b(1), ..., b(n)]`, with the placeholder `b(0) = 0`. -/
noncomputable def bs : ℕ → List ℚ
  | 0 => [0]
  | n + 1 => bs n ++ [step (n + 1) (bs n)]

/-- `b(n)` = A364973(n) for `n ≥ 1`, via the Mikhalkin-Siegel recursion. -/
noncomputable def b (n : ℕ) : ℚ := (bs n).getD n 0

theorem main :
    ∀ zQ : PowerSeries ℚ, constantCoeff zQ = 0 → PowerSeries.subst zQ Qz = X →
      ∀ n : ℕ, 1 ≤ n →
        (-1) ^ n * coeff n (PowerSeries.subst zQ E3) = ((3 * n - 1 : ℕ) : ℚ) * b n := by
  sorry

end OMA.S_oeis_a353195
