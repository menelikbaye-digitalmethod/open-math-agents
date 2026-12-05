import Mathlib

/-!
# Orthonormalizing spherical harmonic expansions while preserving conjugation symmetry

Source: https://mathoverflow.net/questions/402809

The source asks for a matrix B with B C Bᴴ = I that preserves the conjugation
symmetry of the original functions. The coupling matrix C comes from a square
coefficient matrix D through C = D Dᴴ.

Formalization notes:
* An index has degree l from 0 through L and order m from -l through l. Its
  second coordinate is m + l. Reversal changes the order from m to -m.
* The sign for order m is (-1) raised to the absolute value of m, which has
  the same parity as m. The entry relation reverses both indices and uses
  the product of their signs. This is the stated relation after replacing
  the column order by its negative.
* Applying the symmetry of each function to its expansion and comparing
  the linearly independent spherical harmonic coefficients gives the same
  entry relation on D. The theorem takes that coefficient relation and
  positive definiteness of the specified coupling matrix as hypotheses.
-/

open scoped Matrix ComplexOrder

namespace OMA.S_mo_402809

abbrev HarmonicIndex (L : ℕ) := (l : Fin (L + 1)) × Fin (2 * l.val + 1)
abbrev HarmonicMatrix (L : ℕ) := Matrix (HarmonicIndex L) (HarmonicIndex L) ℂ

def reverseOrder {L : ℕ} (i : HarmonicIndex L) : HarmonicIndex L :=
  ⟨i.1, i.2.rev⟩

noncomputable def orderSign {L : ℕ} (i : HarmonicIndex L) : ℂ :=
  (-1) ^ Int.natAbs ((i.2.val : ℤ) - (i.1.val : ℤ))

def PreservesConjugation {L : ℕ} (A : HarmonicMatrix L) : Prop :=
  ∀ i j, A (reverseOrder i) (reverseOrder j) =
    orderSign i * orderSign j * star (A i j)

theorem main : ∀ (L : ℕ) (D : HarmonicMatrix L),
    PreservesConjugation D → (D * Dᴴ).PosDef →
    ∃ B : HarmonicMatrix L, B * (D * Dᴴ) * Bᴴ = 1 ∧ PreservesConjugation B := by
  sorry

end OMA.S_mo_402809
