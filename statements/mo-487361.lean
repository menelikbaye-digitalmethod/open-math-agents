import Mathlib

/-!
# Hypergeometric series with converging rate `-1/27` for `log 2` and `ζ(3)`

Source: https://mathoverflow.net/questions/487361
Credit: @jarrettbranch

Let `g_k = (-1)^{k-1} C(2k,k)^2 / (C(6k,3k) C(3k,k))`. After the known identity
`Σ_{k≥1} g_k (112k^3 - 8k^2 - 6k + 1)/((2k-1)^3 k^2) = (2/3) π^2`, Z.-W. Sun's *Conjecture. We have
`Σ_{k≥1} g_k (28k^2 - 8k + 1)/((2k-1)^2 k) = 2 log 2`, and
`Σ_{k≥1} g_k P(k)/((2k-1)^4 k^3) = 20 ζ(3)`, where
`P(k) = 448k^4 - 104k^3 + 24k^2 - 8k + 1`.*

Conventions:
* `ζ(3)` is `riemannZeta 3` (a complex number), compared through `ℂ`; the sums over `k ≥ 1` are
  written with `k + 1` for `k`, via `HasSum`.
* `main` states both identities.
-/

namespace OMA.S_mo_487361

/-- The common factor `g_k`. -/
noncomputable def g (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k - 1) * ((2 * k).choose k : ℝ) ^ 2 /
    (((6 * k).choose (3 * k) : ℝ) * ((3 * k).choose k : ℝ))

/-- The conjecture of mo-487361. -/
theorem main :
    HasSum (fun k : ℕ => g (k + 1) * (28 * ((k + 1 : ℕ) : ℝ) ^ 2 - 8 * ((k + 1 : ℕ) : ℝ) + 1) /
        ((2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 * ((k + 1 : ℕ) : ℝ))) (2 * Real.log 2) ∧
    HasSum (fun k : ℕ => ((g (k + 1) * (448 * ((k + 1 : ℕ) : ℝ) ^ 4 -
        104 * ((k + 1 : ℕ) : ℝ) ^ 3 + 24 * ((k + 1 : ℕ) : ℝ) ^ 2 - 8 * ((k + 1 : ℕ) : ℝ) + 1) /
        ((2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 4 * ((k + 1 : ℕ) : ℝ) ^ 3) : ℝ) : ℂ))
      (20 * riemannZeta 3) := by
  sorry

end OMA.S_mo_487361
