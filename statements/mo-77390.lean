import Mathlib

/-!
# Linear complementarity problem: principal pivoting algorithm

Source: https://mathoverflow.net/questions/77390

The source asks how to handle an empty nonbasic index set at Step 1 of
the Dantzig–van de Panne–Whinston algorithm, and whether that state can
occur in its three-dimensional example.

Formalization notes
* The index set is `Fin n`, with the source's first coordinate numbered zero.
* `StepOneState` describes the feasibility and zero-coordinate conditions at
  the beginning of a major cycle. The basic primal coordinates are
  nonnegative, the nonbasic primal coordinates vanish on beta, and the
  nonbasic residual coordinates vanish on its complement.
* Terminating returns the current primal vector, whose entries on the
  complement of beta are the current tableau right-hand side.
* The example uses the stated matrix and offset over the reals. The
  approximate primal solution is represented by its exact rational values.
-/

namespace OMA.S_mo_77390

open Matrix

def residual {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q z : Fin n → ℝ) :
    Fin n → ℝ :=
  M *ᵥ z + q

def StepOneState {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (β : Finset (Fin n)) (z : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ (∀ i ∈ β, z i = 0) ∧ (∀ i ∉ β, residual M q z i = 0)

def IsSolution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q z : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ residual M q z i) ∧ z ⬝ᵥ residual M q z = 0

def exampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![60, 26, 37; 26, 36, 29; 37, 29, 30]

def exampleOffset : Fin 3 → ℝ := ![-1, -1, -1]

noncomputable def examplePrimal : Fin 3 → ℝ := ![0, 1 / 239, 7 / 239]

theorem main :
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (q z : Fin n → ℝ),
      M.PosSemidef → StepOneState M q ∅ z → IsSolution M q z) ∧
    exampleMatrix.PosDef ∧ IsSolution exampleMatrix exampleOffset examplePrimal ∧
    (¬ ∃ z, StepOneState exampleMatrix exampleOffset ∅ z) := by
  sorry

end OMA.S_mo_77390
