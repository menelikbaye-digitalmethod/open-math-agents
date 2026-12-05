import Mathlib

/-!
# OEIS A218225: permutations avoiding three patterns, counted by (1 - xA)/(1 - x^2 A^2)^2 = 1 - x

Source: https://oeis.org/A218225
Credit: Sudharsan Rajendiran

A218225 (offset 0) has g.f. `A(x)` satisfying `(1 - x A(x))/(1 - x^2 A(x)^2)^2 = 1 - x`:
1, 2, 6, 23, 101, 480, 2400, ... Alexander Burstein conjectured (Dec 20 2017) that `a(n)` is the
number of permutations of `[1..n+1]` that avoid one of the following sets of patterns:
`(2134, 42153, 24153)`, `(3124, 42153, 24153)`, `(2143, 42135, 24135)`. (Chern et al. proved the
case `(3124, 42153, 24153)`.) We state all three enumerations as a conjunction.

Conventions: the functional equation is written as `1 - X A = (1 - X) (1 - X^2 A^2)^2` in `ℚ⟦X⟧`;
comparing coefficients of `x^(n+1)` determines `a(n)` from `a(0), ..., a(n-1)`, so it has a unique
power series solution, and we state the claim for any `A` satisfying it. A permutation
`σ` of `Fin m` contains a pattern `π : Fin k → ℕ` (written in one-line notation with values
`1..k`) if there is a strictly increasing `f : Fin k → Fin m` with
`σ (f i) < σ (f j) ↔ π i < π j` for all `i, j`; it avoids a set of patterns if it contains none.
-/

namespace OMA.S_oeis_a218225

/-- The permutation `σ` of `Fin m` contains the pattern `π`. -/
def Contains {m k : ℕ} (σ : Equiv.Perm (Fin m)) (π : Fin k → ℕ) : Prop :=
  ∃ f : Fin k → Fin m, StrictMono f ∧ ∀ i j, σ (f i) < σ (f j) ↔ π i < π j

open Classical in
/-- The number of permutations of `Fin m` avoiding the three patterns `p`, `q`, `r`. -/
noncomputable def avoid {k₁ k₂ k₃ : ℕ} (m : ℕ) (p : Fin k₁ → ℕ) (q : Fin k₂ → ℕ)
    (r : Fin k₃ → ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin m) // ¬ Contains σ p ∧ ¬ Contains σ q ∧ ¬ Contains σ r}

open PowerSeries in
theorem main : ∀ A : PowerSeries ℚ, 1 - X * A = (1 - X) * (1 - X ^ 2 * A ^ 2) ^ 2 →
    ∀ n : ℕ,
      (avoid (n + 1) ![2, 1, 3, 4] ![4, 2, 1, 5, 3] ![2, 4, 1, 5, 3] : ℚ) = coeff n A ∧
      (avoid (n + 1) ![3, 1, 2, 4] ![4, 2, 1, 5, 3] ![2, 4, 1, 5, 3] : ℚ) = coeff n A ∧
      (avoid (n + 1) ![2, 1, 4, 3] ![4, 2, 1, 3, 5] ![2, 4, 1, 3, 5] : ℚ) = coeff n A := by
  sorry

end OMA.S_oeis_a218225
