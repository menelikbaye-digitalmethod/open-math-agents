import Mathlib

/-!
# Least primes congruent to one modulo powers of a fixed prime

Source: https://mathoverflow.net/questions/425290/conditional-stronger-bounds-on-linnik-theorem-with-prime-power-modulus

The question asks whether Dirichlet GRH implies that the upper exponent
for a fixed prime-power tower and residue class 1 is at most 1.
We express the bound with exponent 1 + ε for every ε > 0. The implied
constant may depend on the fixed prime and ε. Exhibiting any prime
within the bound is equivalent to bounding the least such prime.
-/

namespace OMA.S_mo_425290

def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

theorem main : DirichletGRH →
    ∀ p : ℕ, p.Prime → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
        ∃ r : ℕ, r.Prime ∧ r ≡ 1 [MOD p ^ j] ∧
          (r : ℝ) ≤ C * ((p ^ j : ℕ) : ℝ) ^ (1 + ε) := by
  sorry

end OMA.S_mo_425290
