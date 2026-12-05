import Mathlib

/-!
# A hypergeometric series for `√3 π` with converging rate `1/9`

Source: https://mathoverflow.net/questions/456779
Credit: @jarrettbranch

Let `d_k = C(4k,2k) / (k (4k-1) 9^k C(2k,k)^2)`, `H_n = Σ_{0<j≤n} 1/j` and
`H_n^{(2)} = Σ_{0<j≤n} 1/j^2`. Z.-W. Sun conjectures
*(1) `Σ_{k≥1} (8k-3) d_k = √3 π/18`*,
*(2) `Σ_{k≥1} d_k ((8k-3)(5H_{2k-1} - 4H_{k-1}) - 6) = (3/2) Σ_{n≥0} (1/(3n+1)^2 - 1/(3n+2)^2)`*,
*(3) `Σ_{k≥1} d_k (8k-3)(2H^{(2)}_{2k-1} - 5H^{(2)}_{k-1}) = π^3/(36√3)`*.

Conventions:
* `H m n = Σ_{j=1}^n 1/j^m`. The sums over `k ≥ 1` are written over `k : ℕ` with `k + 1` in place
  of `k`, and stated with `HasSum`; the right side of (2) is a `tsum` (of an absolutely convergent
  series).
* `main` states the three identities.
-/

namespace OMA.S_mo_456779

/-- Harmonic numbers of order `m`. -/
noncomputable def H (m n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ) ^ m

/-- The common factor `d_k`. -/
noncomputable def d (k : ℕ) : ℝ :=
  ((4 * k).choose (2 * k) : ℝ) / (k * (4 * k - 1) * 9 ^ k * ((2 * k).choose k : ℝ) ^ 2)

/-- The three identities of mo-456779. -/
theorem main :
    HasSum (fun k : ℕ => (8 * ((k + 1 : ℕ) : ℝ) - 3) * d (k + 1)) (Real.sqrt 3 * Real.pi / 18) ∧
    HasSum (fun k : ℕ => d (k + 1) *
        ((8 * ((k + 1 : ℕ) : ℝ) - 3) * (5 * H 1 (2 * k + 1) - 4 * H 1 k) - 6))
      (3 / 2 * ∑' n : ℕ, (1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2)) ∧
    HasSum (fun k : ℕ => d (k + 1) * (8 * ((k + 1 : ℕ) : ℝ) - 3) *
        (2 * H 2 (2 * k + 1) - 5 * H 2 k))
      (Real.pi ^ 3 / (36 * Real.sqrt 3)) := by
  sorry

end OMA.S_mo_456779
