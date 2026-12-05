import Mathlib

/-!
# OEIS A011553: Mathar's D-finite recurrence for standard Young tableaux of shape (n,n,n) with odd (2,1) entry

Source: https://oeis.org/A011553 (OEIS Foundation, CC BY-SA 4.0).
Credit: @VestigeClub

Entry A011553 (offset 1,2):
Number of standard Young tableaux of type (n,n,n) whose (2,1) entry is odd.
Data: 0, 2, 16, 182, 2400, 35310, 562848, 9540674, ...

Formula section conjecture (R. J. Mathar, Nov 22 2023):
D-finite with recurrence
6*(n+2)*(n+1)^2*a(n) - (n+1)*(164*n^2-179*n+51)*a(n-1)
+ (46*n^3-609*n^2+812*n+12)*a(n-2)
+ 12*(3*n-4)*(2*n-5)*(3*n-5)*a(n-3) = 0.

Formalization notes:
* A standard Young tableau of rectangular shape `(n, n, n)` is encoded as a bijection
  `f : Fin 3 × Fin n → Fin (3 * n)` that is strictly increasing along every row and down every
  column, where the 1-based tableau entry at cell `(r, c)` is `(f (r, c)).val + 1 ∈ {1, ..., 3*n}`.
* In 1-based matrix coordinates, cell `(2, 1)` corresponds to `(1, ⟨0, h⟩) : Fin 3 × Fin n`
  (for `0 < n`), and the condition that its entry is odd is `Odd ((f (1, ⟨0, h⟩)).val + 1)`.
* `a n` counts all standard Young tableaux of shape `(n, n, n)` satisfying this condition.
* For `n = 1..4`, this gives `0, 2, 16, 182`, matching the OEIS data.
* Since the sequence has offset 1 and the recurrence references `a(n-3)`, `theorem main` states
  Mathar's recurrence over `ℤ` for all `n ≥ 4`, where every referenced index is at least 1.
-/

namespace OMA.S_oeis_a011553

/-- A standard Young tableau of rectangular shape `(n, n, n)` with entries `0..3*n-1` representing `1..3*n`. -/
def IsSYT3 (n : ℕ) (f : Fin 3 × Fin n → Fin (3 * n)) : Prop :=
  Function.Bijective f ∧
  (∀ (r : Fin 3) (c₁ c₂ : Fin n), c₁ < c₂ → f (r, c₁) < f (r, c₂)) ∧
  (∀ (r₁ r₂ : Fin 3) (c : Fin n), r₁ < r₂ → f (r₁, c) < f (r₂, c))

/-- The 1-based `(2, 1)` entry (i.e. cell `(1, 0)` in 0-based coordinates) is odd. -/
def Entry21Odd (n : ℕ) (f : Fin 3 × Fin n → Fin (3 * n)) : Prop :=
  ∀ h : 0 < n, Odd ((f (1, ⟨0, h⟩)).val + 1)

/-- A011553(n): number of standard Young tableaux of type `(n, n, n)` whose `(2, 1)` entry is odd. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {f : Fin 3 × Fin n → Fin (3 * n) // IsSYT3 n f ∧ Entry21Odd n f}

/-- Mathar's conjectured D-finite recurrence for A011553, for all `n ≥ 4`. -/
theorem main :
    ∀ n : ℕ, 4 ≤ n →
      6 * ((n : ℤ) + 2) * ((n : ℤ) + 1) ^ 2 * (a n : ℤ) -
        ((n : ℤ) + 1) * (164 * (n : ℤ) ^ 2 - 179 * (n : ℤ) + 51) * (a (n - 1) : ℤ) +
        (46 * (n : ℤ) ^ 3 - 609 * (n : ℤ) ^ 2 + 812 * (n : ℤ) + 12) * (a (n - 2) : ℤ) +
        12 * (3 * (n : ℤ) - 4) * (2 * (n : ℤ) - 5) * (3 * (n : ℤ) - 5) * (a (n - 3) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a011553
