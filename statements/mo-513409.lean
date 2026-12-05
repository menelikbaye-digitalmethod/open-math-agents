import Mathlib

/-!
# MathOverflow 513409

Source: https://mathoverflow.net/questions/513409

The source asks: are there (finite) matroids representable over `ℝ` but not over
`ℝ ∩ ℚ̄` (the real algebraic numbers)? In other words, is there a matroid all of whose real
representations use a vector with a transcendental coordinate? (It also asks for an example
if so.)

Reading used here:
* A finite matroid is a `Matroid` on `Fin n` (its ground set `M.E` may be any subset).
* `M` is representable over a field `K` if there are `r : ℕ` and vectors `v : Fin n → (Fin r → K)`
  such that a set `I` is independent in `M` exactly when `I ⊆ M.E` and the vectors `v i`, `i ∈ I`,
  are linearly independent over `K`.
* The real algebraic numbers are the field `algebraicClosure ℚ ℝ`, the elements of `ℝ` that are
  algebraic over `ℚ`.

The statement below is the negative answer to the question (no such matroid exists): every
finite matroid representable over `ℝ` is representable over the real algebraic numbers.
A proof of `main` answers the question no; a proof of `¬ main` answers it yes.
-/

namespace OMA.S_mo_513409

/-- `M` is linearly representable over the field `K`. -/
def RepresentableOver (K : Type*) [Field K] {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  ∃ (r : ℕ) (v : Fin n → Fin r → K), ∀ I : Set (Fin n),
    M.Indep I ↔ I ⊆ M.E ∧ LinearIndepOn K v I

theorem main : ∀ (n : ℕ) (M : Matroid (Fin n)),
    RepresentableOver ℝ M → RepresentableOver (algebraicClosure ℚ ℝ) M := by
  sorry

end OMA.S_mo_513409
