import Mathlib
/-! # Confusion about D-affineness and jet sheaves on projective line
https://mathoverflow.net/questions/440810

Use the standard affine chart of the projective line with coordinate X, and its
principal open D(X). In the formal diagonal coordinate t = y - X the jets of
the structure sheaf on these opens are power series over their coordinate rings.
The restriction below does not generate all sections even after inverting X.
Thus the infinite jet sheaf fails the affine localization test for quasi-coherence.
-/
namespace OMA.S_mo_440810
abbrev A := Polynomial ℚ
abbrev B := Localization.Away (Polynomial.X : A)
noncomputable def res : PowerSeries A →+* PowerSeries B := PowerSeries.map (algebraMap A B)
theorem main : ∃ s : PowerSeries B, ∀ (n : ℕ) (f : PowerSeries A),
  PowerSeries.C (algebraMap A B (Polynomial.X ^ n)) * s ≠ res f := by sorry
end OMA.S_mo_440810
