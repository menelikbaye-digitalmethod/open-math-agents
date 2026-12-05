import Mathlib

/-!
# Deciding the column generation problem over the integers

Source: https://mathoverflow.net/questions/445167
Credit: @lozeio

Armin Weiß asks for a decision procedure in arbitrary dimension. The input gives finite
generators of each of the `d` sublattices of `ℤ^d`. Zero generators can pad lists to
the same length. Matrices below list the selected columns as rows, using invariance
of the determinant under transposition.
-/

namespace OMA.S_mo_445167

abbrev Generators (d m : ℕ) := Fin d → Fin m → Fin d → ℤ

def AdmitsBasis {d m : ℕ} (A : Generators d m) : Prop :=
  ∃ x : Fin d → Fin m → ℤ,
    (Matrix.det (Matrix.of fun i => ∑ j, x i j • A i j)).natAbs = 1

/-- Finite test over all ways of taking one generator from each list. -/
def basisTest {d m : ℕ} (A : Generators d m) : Bool :=
  (Finset.univ.gcd fun s : Fin d → Fin m =>
    (Matrix.det (Matrix.of fun i => A i (s i))).natAbs) == 1

theorem main : ∀ d m : ℕ, ∀ A : Generators d m, basisTest A = true ↔ AdmitsBasis A := by
  sorry

end OMA.S_mo_445167
