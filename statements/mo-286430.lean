import Mathlib

/-! # Action of SpO(d+1|d) on projective classes
Source: https://mathoverflow.net/questions/286430
-/
namespace OMA.S_mo_286430

abbrev Coord (d : ℕ) := Fin (d+1) ⊕ Fin d

/-- Scalar equivalence on a locus of representatives, e.g. admissible homogeneous columns or invertible even matrices. `R` is the central even scalar ring in the coefficient algebra `A`. -/
def scalarRel (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    {i j : Type*} (L : Set (Matrix i j A)) : Setoid L :=
  Setoid.comap Subtype.val (MulAction.orbitRel Rˣ (Matrix i j A))

/-- In fact every subgroup of invertible matrices acting on an invariant locus of representatives acts on its scalar classes. Take the even isometries of the super skew form for `H`; the proof does not need the isometry condition. A single column gives the homogeneous-coordinate action, and square representatives give the left action on projective matrix classes. -/
theorem main : ∀ (d : ℕ) (_ : Odd d) (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (H : Subgroup (Matrix.GeneralLinearGroup (Coord d) A)) (j : Type*)
    (L : Set (Matrix (Coord d) j A))
    (stable : ∀ (g : H) (x : L), (g.val.val * x.val) ∈ L),
    ∃ act : MulAction H (Quotient (scalarRel R L)),
      ∀ (g : H) (x : L), act.smul g (Quotient.mk _ x) =
        Quotient.mk _ (⟨g.val.val * x.val, stable g x⟩ : L) := by sorry

end OMA.S_mo_286430
