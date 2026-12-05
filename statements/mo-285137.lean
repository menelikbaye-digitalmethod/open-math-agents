import Mathlib

/-!
# Small roots of polynomial congruences

Source: https://mathoverflow.net/questions/285137
Credit: @petepp2

Let `f` be an irreducible integer polynomial of degree `d`. For primes `p` dividing some value
`f(x)`, let `S(p)` be the smallest positive `x₀` with `p ∣ f(x₀)`. Do there exist infinitely many
primes `p` with `S(p) < c p^{2/d}` for some constant `0 < c < 1/2`?

We state the positive answer for every irreducible `f ∈ ℤ[x]` of degree `d ≥ 1`: there is
`c ∈ (0, 1/2)` such that infinitely many primes `p` divide `f(x)` for some positive integer
`x < c p^{2/d}` (equivalently `S(p) < c p^{2/d}`).
-/

namespace OMA.S_mo_285137

/-- MathOverflow 285137: for irreducible `f` of degree `d ≥ 1` there are `c ∈ (0, 1/2)` and
infinitely many primes `p` with `S(p) < c p^{2/d}`. -/
theorem main : ∀ f : Polynomial ℤ, Irreducible f → 1 ≤ f.natDegree →
    ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧
      {p : ℕ | p.Prime ∧ ∃ x : ℕ, 0 < x ∧ (p : ℤ) ∣ f.eval (x : ℤ) ∧
        (x : ℝ) < c * (p : ℝ) ^ ((2 : ℝ) / f.natDegree)}.Infinite := by
  sorry

end OMA.S_mo_285137
