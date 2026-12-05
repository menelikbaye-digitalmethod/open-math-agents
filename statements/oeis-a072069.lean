import Mathlib

/-!
# OEIS A072069: the conditional criterion for odd congruent numbers

Sources: https://oeis.org/A072069 and https://oeis.org/A072068
Credit: @JensFred

The cataloged claim is the implication in the OEIS comment, conditional
on Birch and Swinnerton-Dyer. The weak form over the rationals suffices.
Its hypothesis below is the same meromorphic continuation and rank
statement as in the pinned Formal Conjectures BSD and Hasse--Weil files,
stated using Mathlib so this statement has only the permitted import.

For a squarefree odd number 2n-1 with n positive, the criterion compares
the counts for 2x² + y² + 32z² = 2n-1 (A072069) and
2x² + y² + 8z² = 2n-1 (A072068).
A congruent number is the area of a right triangle with positive rational
side lengths.
-/

namespace OMA.S_oeis_a072069

def weakBSD : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ,
      (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

noncomputable def countSolutions (zCoefficient : ℤ) (n : ℕ) : ℕ :=
  Set.ncard {t : ℤ × ℤ × ℤ |
    2 * t.1 ^ 2 + t.2.1 ^ 2 + zCoefficient * t.2.2 ^ 2 = (n : ℤ)}

def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ (a b c : ℚ), 0 < a ∧ 0 < b ∧ 0 < c ∧
    a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (n : ℚ)

theorem main : weakBSD → ∀ n : ℕ, 1 ≤ n → Squarefree (2 * n - 1) →
    2 * countSolutions 32 (2 * n - 1) = countSolutions 8 (2 * n - 1) →
      IsCongruentNumber (2 * n - 1) := by
  sorry

end OMA.S_oeis_a072069
