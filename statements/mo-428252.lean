import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tail bound on trace norm / nuclear norm / Schatten-1 norm of Rademacher matrix

Source: https://mathoverflow.net/questions/428252 (arriopolis, 10 August 2022).

Let `0 < r ≤ d` be integers, and let `X, Y ∈ ℝ^{d × r}` be independent matrices of
i.i.d. Rademacher entries (`±1` with probability `1/2`). Let
`‖X + Y‖₁ = Tr[√((X + Y)ᵀ (X + Y))]` denote the trace norm (nuclear norm / Schatten-1 norm)
of `X + Y`, i.e., the sum of the square roots of the eigenvalues of `(X + Y)ᵀ (X + Y)`.

The question asks whether there exist universal positive constants `c, C, K > 0` such that
for all integers `0 < r ≤ d`,
`ℙ[‖X + Y‖₁ ≤ r * √d / K] ≤ C * exp(-c * r * d)`.
-/

namespace OMA.S_mo_428252

/-- A `d × r` sign matrix encoding a `d × r` Rademacher matrix (`true ↦ 1`, `false ↦ -1`). -/
abbrev SignMatrix (d r : ℕ) : Type := Fin d → Fin r → Bool

/-- The real `d × r` Rademacher matrix corresponding to a sign matrix `s`. -/
def rademacherMatrix {d r : ℕ} (s : SignMatrix d r) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun i j => if s i j then 1 else -1

/-- The trace norm (nuclear norm / Schatten-1 norm) of a real `d × r` matrix `M`, defined as
the sum of the square roots of the eigenvalues of the symmetric positive semidefinite matrix
`Mᵀ M` (equivalently `Mᴴ M`). -/
noncomputable def traceNorm {d r : ℕ} (M : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  ∑ j : Fin r, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues j)

/-- Uniform probability of an event `P` on a finite type `α`. -/
noncomputable def uniformProb {α : Type*} [Fintype α] (P : α → Prop) : ℝ :=
  open Classical in
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ)

/-- There exist universal constants `c, C, K > 0` such that for all integers `0 < r ≤ d`,
for independent uniform `d × r` Rademacher matrices `X, Y`,
`ℙ[‖X + Y‖₁ ≤ r * √d / K] ≤ C * exp(-c * r * d)`. -/
theorem main :
    ∃ c C K : ℝ, 0 < c ∧ 0 < C ∧ 0 < K ∧
      ∀ d r : ℕ, 0 < r → r ≤ d →
        uniformProb (fun p : SignMatrix d r × SignMatrix d r =>
          traceNorm (rademacherMatrix p.1 + rademacherMatrix p.2) ≤
            (r : ℝ) * Real.sqrt (d : ℝ) / K) ≤
          C * Real.exp (-c * (r : ℝ) * (d : ℝ)) := by
  sorry

end OMA.S_mo_428252
