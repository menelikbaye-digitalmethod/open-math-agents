import Mathlib

/-!
# A Wiener-Ikehara theorem with poles at 1 and 1 ± i

Source: https://mathoverflow.net/questions/201900

Credit: Sudharsan Rajendiran

The Wiener-Ikehara theorem: if `f(s) = ∑ a(n) n^(-s)` has nonnegative coefficients, converges
absolutely for `Re s > 1` and continues meromorphically to `Re s ≥ 1` with only a simple pole at
`s = 1` of residue `R`, then `∑_{n ≤ X} a(n) = R X + o(X)`. The asker considers a Dirichlet series
`g(s) = ∑ b(n) n^(-s)` as above but with simple poles at `1, 1 + i, 1 - i` with residues
`R₁, R_i, R_{-i}`, and expects
`∑_{n ≤ X} b(n) = R₁ X + R_i/(1+i) X^(1+i) + R_{-i}/(1-i) X^(1-i) + o(X)`.
We state this expected conclusion.

Formalization conventions.
* `b : ℕ → ℝ` with `b n ≥ 0`; `g` is Mathlib's `LSeries` of `n ↦ (b n : ℂ)` (the value at
  `n = 0` is ignored by `LSeries`), assumed `LSeriesSummable` (absolutely convergent) for
  `Re s > 1`.
* Meromorphic continuation to `Re s ≥ 1` whose only poles are simple poles at `1, 1 ± i` with the
  given residues: there are an open set `U ⊇ {s | 1 ≤ Re s}` and a function `G` holomorphic on
  `U` with `g(s) = G(s) + R₁/(s-1) + R_i/(s-(1+i)) + R_{-i}/(s-(1-i))` for `Re s > 1`
  (a residue may be `0`). The residues are arbitrary complex numbers.
* `∑_{n ≤ X} b(n)` is the sum over `1 ≤ n ≤ ⌊X⌋₊`; `X^(1 ± i)` is the complex power of the real
  `X > 0`; `= … + o(X)` is the statement that the error divided by `X` tends to `0` as `X → ∞`.
-/

namespace OMA.S_mo_201900

open Complex in
/-- The conjectured main term `R₁ X + R_i/(1+i) X^(1+i) + R_{-i}/(1-i) X^(1-i)`. -/
noncomputable def mainTerm (R₁ Ri Rmi : ℂ) (X : ℝ) : ℂ :=
  R₁ * (X : ℂ) + Ri / (1 + I) * (X : ℂ) ^ (1 + I) + Rmi / (1 - I) * (X : ℂ) ^ (1 - I)

open Complex in
theorem main :
    ∀ (b : ℕ → ℝ) (R₁ Ri Rmi : ℂ), (∀ n, 0 ≤ b n) →
      (∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (b n : ℂ)) s) →
      (∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | 1 ≤ s.re} ⊆ U ∧
        ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧
          ∀ s : ℂ, 1 < s.re →
            LSeries (fun n => (b n : ℂ)) s =
              G s + R₁ / (s - 1) + Ri / (s - (1 + I)) + Rmi / (s - (1 - I))) →
      Filter.Tendsto
        (fun X : ℝ =>
          ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (b n : ℂ)) - mainTerm R₁ Ri Rmi X) / (X : ℂ))
        Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_201900
