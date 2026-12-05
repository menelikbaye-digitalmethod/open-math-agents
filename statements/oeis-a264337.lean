import Mathlib

/-!
# OEIS A264337: Recurrence, generating function, and closed form for (n+1) x 5 permutation arrays with bounded index change

Source: https://oeis.org/A264337 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with antigravity (model gemini-4-neon), submitted by @VestigeClub.

Entry: A264337: Number of (n+1) X (4+1) arrays of permutations of 0..n*5+4 with each element having
index change +-(.,.) 0,0 0,1 or 1,2.

The conjectures, as the entry gives them:
  * Empirical: a(n) = 19*a(n-1) + 16*a(n-2).
  * Conjectures from Colin Barker, Jan 07 2019:
    - G.f.: x*(181 + 128*x) / (1 - 19*x - 16*x^2).
    - a(n) = (2^(-n)*((19-5*sqrt(17))^n*(-21+4*sqrt(17)) + (21+4*sqrt(17))*(19+5*sqrt(17))^n)) / sqrt(17).

Formalization notes:
* An `(n + 1) × 5` array of a permutation of `0 .. 5*n + 4` is represented as a permutation
  `σ : Equiv.Perm (Fin (n + 1) × Fin 5)`, where grid cell `(r, c)` holds value `5*r' + c'` with
  `(r', c') = σ (r, c)`. The index change of the element at `(r, c)` is `(r' - r, c' - c) ∈ ℤ × ℤ`,
  which must lie in `{±(0,0), ±(0,1), ±(1,2)} = {(0,0), (0,1), (0,-1), (1,2), (-1,-2)}`.
  (Equivalently, since the allowed step set is symmetric under negation, `σ` and `σ⁻¹` satisfy the
  exact same condition, so reading the array as `value ↦ position` or `position ↦ value` gives the
  same count.)
* Offset 1, as in the OEIS entry (`a(1) = 181, a(2) = 3567, a(3) = 70669, a(4) = 1399783, ...`).
* All three conjectured formulas are stated as a conjunction:
  1. The empirical recurrence `a(n) = 19*a(n-1) + 16*a(n-2)` for all `n ≥ 3` (all indices in the
     offset-1 domain `≥ 1`; note that with `a(0) = 8`, it also holds at `n = 2`).
  2. Colin Barker's ordinary generating function `∑_{n ≥ 1} a(n) x^n` over `ℤ` with denominator
     cleared: `A(x) * (1 - 19*x - 16*x^2) = x * (181 + 128*x)`.
  3. Colin Barker's Binet-type closed form over `ℝ` for all `n ≥ 1`.
* The proof file verifies the first listed OEIS terms `a(1) = 181, a(2) = 3567, a(3) = 70669,
  a(4) = 1399783, a(5) = 27726581` directly from this definition as controls.
-/

namespace OMA.S_oeis_a264337

/-- Allowed index change `±(0,0), ±(0,1), ±(1,2)` between two cells of an `(n + 1) × 5` grid. -/
abbrev allowedStep {n : ℕ} (p q : Fin (n + 1) × Fin 5) : Prop :=
  let dr : ℤ := (q.1 : ℤ) - (p.1 : ℤ)
  let dc : ℤ := (q.2 : ℤ) - (p.2 : ℤ)
  (dr = 0 ∧ dc = 0) ∨ (dr = 0 ∧ dc = 1) ∨ (dr = 0 ∧ dc = -1) ∨
  (dr = 1 ∧ dc = 2) ∨ (dr = -1 ∧ dc = -2)

/-- `a n` is the number of `(n + 1) × 5` arrays of permutations of `0 .. 5*n + 4` in which every
element has index change in `{±(0,0), ±(0,1), ±(1,2)}`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin (n + 1) × Fin 5) // ∀ p, allowedStep p (σ p)}

open PowerSeries in
/-- The empirical recurrence and Colin Barker's generating function and closed-form conjectures
for OEIS A264337. -/
theorem main :
    (∀ n ≥ 3, a n = 19 * a (n - 1) + 16 * a (n - 2)) ∧
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        (1 - 19 * (X : PowerSeries ℤ) - 16 * X ^ 2) =
      X * (181 + 128 * X)) ∧
    (∀ n ≥ 1,
      (a n : ℝ) =
        ((2 : ℝ) ^ (-(n : ℤ)) *
          ((19 - 5 * Real.sqrt 17) ^ n * (-21 + 4 * Real.sqrt 17) +
            (21 + 4 * Real.sqrt 17) * (19 + 5 * Real.sqrt 17) ^ n)) /
          Real.sqrt 17) := by
  sorry

end OMA.S_oeis_a264337
