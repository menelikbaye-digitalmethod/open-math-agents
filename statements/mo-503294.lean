import Mathlib

/-!
# Can D - D be a set of 2-topological recurrence for lacunary D?

Source: https://mathoverflow.net/questions/503294
Credit: @petepp2

A set `R ⊆ ℕ` is a set of `k`-topological recurrence if for every minimal system `(X, T)` and every
nonempty open `U` there is `n ∈ R` with `U ∩ T^{-n}U ∩ ⋯ ∩ T^{-kn}U ≠ ∅`. By Host–Kra–Maass
(Theorem 2.5), this is equivalent to: for every finite colouring of `ℕ = {1, 2, …}` there is a
monochromatic progression `a, a + n, …, a + kn` with `n ∈ R`. We use this colouring form with
`k = 2`.

For `D = {d₁ < d₂ < ⋯}` lacunary (`d_{n+1} ≥ λ d_n` for some `λ > 1`), can
`D - D = {d' - d : d, d' ∈ D, d' > d}` be a set of 2-topological recurrence? We state the
positive answer: some lacunary `D` has this property.
-/

namespace OMA.S_mo_503294

/-- `D ⊆ {1, 2, …}` is the range of a lacunary sequence. -/
def IsLacunary (D : Set ℕ) : Prop :=
  ∃ d : ℕ → ℕ, StrictMono d ∧ 0 < d 0 ∧ Set.range d = D ∧
    ∃ q : ℝ, 1 < q ∧ ∀ n, q * d n ≤ d (n + 1)

/-- The positive difference set `D - D`. -/
def diffSet (D : Set ℕ) : Set ℕ := {m | ∃ a ∈ D, ∃ b ∈ D, b < a ∧ m = a - b}

/-- `R` is a set of 2-topological recurrence (colouring form). -/
def IsRecurrence2 (R : Set ℕ) : Prop :=
  ∀ (r : ℕ) (c : ℕ → Fin r), ∃ a n, 1 ≤ a ∧ n ∈ R ∧ c a = c (a + n) ∧ c a = c (a + 2 * n)

/-- MathOverflow 503294: for some lacunary `D`, `D - D` is a set of 2-topological recurrence. -/
theorem main : ∃ D : Set ℕ, IsLacunary D ∧ IsRecurrence2 (diffSet D) := by
  sorry

end OMA.S_mo_503294
