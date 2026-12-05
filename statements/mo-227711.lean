import Mathlib

/-!
# Entropy of `M v` for a singular `±1` matrix

Source: https://mathoverflow.net/questions/227711 (asked by user45564)
Credit: formalized by @fabiengrilleau

Let `M` be a fixed `n × n` matrix with entries in `{-1, 1}` and let `v` be uniform on
`{-1, 1}^n`. The question quotes a math.se question that states:

  We know that `H(Mv) = n` if and only if `M` is non-singular.

Here `H` is the Shannon entropy in bits. The question then asks how to recover the value `n` from
the differential entropy of a Gaussian, which depends on `det M`.

When the page was read on 2026-11-30 UTC it had one answer (score 1). The answer gives a general
limit formula relating discrete and differential entropy. The comments discuss that formula and a
deleted similar question. Nobody on the page checks the quoted equivalence.

This statement is a partial answer: it settles the quoted premise and does not formalize the
requested correction term. The `if` direction holds for every `n`: if `det M ≠ 0` then
`v ↦ M v` is injective on `{-1, 1}^n`, so `H(M v) = n`. The `only if` direction fails for
`n = 5`. We exhibit a `5 × 5` sign matrix `M` with `M (1, 1, 1, 1, 2) = 0`, so `det M = 0`, for
which `v ↦ M v` is still injective on `{-1, 1}^5`, so `H(M v) = 5`. An exhaustive computer search
(not formalized) found no such matrix for `n ≤ 4`. The example is this submission's own. We did not
read the math.se question or search the literature for it. Matrices that are injective on
`{0, 1}^n` or `{-1, 1}^n` are studied in coin-weighing problems.

Formalization. `M` has integer entries and `det` is its determinant over `ℤ`, which vanishes
exactly when `M` is singular over `ℝ`. `H(M v)` is `-∑ p y * logb 2 (p y)` over the values `y` of
`M v`, where `p y` is the number of sign vectors `v` with `M v = y`, divided by `2 ^ n`.
-/

namespace OMA.S_mo_227711

/-- The sign vectors `{-1, 1}^n`. -/
def signs (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => {-1, 1}

/-- The probability that `M v = y` when `v` is uniform on `{-1, 1}^n`. -/
noncomputable def prob {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) : ℝ :=
  (((signs n).filter fun v => M.mulVec v = y).card : ℝ) / 2 ^ n

/-- The Shannon entropy, in bits, of `M v` when `v` is uniform on `{-1, 1}^n`. -/
noncomputable def entropy {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  -∑ y ∈ (signs n).image M.mulVec, prob M y * Real.logb 2 (prob M y)

/-- All entries of `M` are `1` or `-1`. -/
def IsSign {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

theorem main :
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), IsSign M → M.det ≠ 0 → entropy M = n) ∧
    ∃ M : Matrix (Fin 5) (Fin 5) ℤ, IsSign M ∧ M.det = 0 ∧ entropy M = 5 := by
  sorry

end OMA.S_mo_227711
