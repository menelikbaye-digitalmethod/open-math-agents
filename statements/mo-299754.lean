import Mathlib

/-! # A specific Schwartz function on ℂ²
https://mathoverflow.net/questions/299754
-/
namespace OMA.S_mo_299754

abbrev C2 := ℂ × ℂ
abbrev S3 := {l : C2 // Complex.normSq l.1 + Complex.normSq l.2 = 1}

/-- Standard action after identifying the unit 3-sphere with SU(2) by its first column. -/
noncomputable def act (l : S3) (z : C2) : C2 :=
  (l.val.1 * z.1 - star l.val.2 * z.2, l.val.2 * z.1 + star l.val.1 * z.2)

noncomputable def coords (l : S3) : Fin 4 → ℂ :=
  ![(l.val.1.re : ℂ), (l.val.1.im : ℂ), (l.val.2.re : ℂ), (l.val.2.im : ℂ)]

/-- A degree-m spherical harmonic is the restriction of a homogeneous harmonic polynomial. -/
def SphericalHarmonic (m : ℕ) (Y : S3 → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin 4) ℂ, P.IsHomogeneous m ∧
    (∑ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0 ∧
    ∀ l, Y l = MvPolynomial.eval (coords l) P

theorem main : ∀ (m : ℕ) (Y : S3 → ℂ), SphericalHarmonic m Y → Y ≠ 0 →
    ∃ f : SchwartzMap C2 ℂ, f ≠ 0 ∧ ∀ l z, f (act l z) = Y l * f z := by sorry

end OMA.S_mo_299754
