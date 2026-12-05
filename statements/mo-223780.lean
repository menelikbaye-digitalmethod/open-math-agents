import Mathlib

/-! Ian Morris, MathOverflow 223780 (https://mathoverflow.net/questions/223780),
including his clarification explicitly requesting nearby rational or algebraic
examples. This answers the nearby-triples alternative, not freeness of the
three fixed Barnsley fern matrices. We give the original entries and the
perturbation explicitly. Projective freeness means that two different words
cannot give proportional product matrices; this implies freeness after each
generator is rescaled to have determinant of absolute value one. For rational
matrices it suffices to test rational proportionality: for nonzero matrices a
real scalar taking one rational matrix to another is a ratio of entries. -/
namespace OMA.S_mo_223780

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

def C : Fin 3 → Mat ℤ := ![!![85,4;-4,85], !![20,-26;23,22], !![-15,28;26,24]]

def tag (i : Fin 3) : Mat ℤ := !![1, 0; (i.val : ℤ), 0]

def numerator (k : ℕ) (i : Fin 3) : Mat ℤ := (5 * (k : ℤ)) • C i + tag i

def fern (i : Fin 3) (a b : Fin 2) : ℚ := (C i a b : ℚ) / 100

def approxMat (k : ℕ) (i : Fin 3) : Mat ℚ :=
  fun a b => (numerator k i a b : ℚ) / (500 * (k : ℚ))

theorem main : ∀ ε : ℚ, 0 < ε → ∃ k : ℕ, 0 < k ∧
    (∀ i a b, |approxMat k i a b - fern i a b| < ε) ∧
    (∀ i, (approxMat k i).det ≠ 0) ∧
    (∀ (u v : List (Fin 3)) (c : ℚ), c ≠ 0 →
      (u.map (approxMat k)).prod = c • (v.map (approxMat k)).prod → u = v) := by sorry

end OMA.S_mo_223780
