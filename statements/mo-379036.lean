import Mathlib

/-!
# Sections of smooth morphisms over henselian rings

Source: https://mathoverflow.net/questions/379036
Credit: MathOverflow question 379036 ("Sections of smooth morphisms over henselian rings").

The question: "Let `(A, 𝔪)` be a henselian local ring. Let `R` and `S` be `A`-algebras of finite
type and `f : R → S` be a smooth morphism. Assume that the induced morphism
`R/𝔪R → S/𝔪S` has a section. Does it imply that `f` has a section?"

Formalization notes:
* The morphism `f` is the structure map `algebraMap R S` of an `R`-algebra `S`, compatible with
  the `A`-algebra structures (`IsScalarTower A R S`); smoothness is Mathlib's `Algebra.Smooth`
  (formally smooth and of finite presentation).
* A section of `R/𝔪R → S/𝔪S` (a ring map `S/𝔪S → R/𝔪R` that is a left inverse of the induced
  map) is the same thing as a ring map `s : S → R/𝔪R` with `s ∘ f` equal to the quotient map
  `R → R/𝔪R`: such an `s` kills `𝔪S` automatically, because `s (f (a • 1)) = 0` for `a ∈ 𝔪`.
  We state the hypothesis in this second form.
* A section of `f` is a ring map `g : S → R` with `g ∘ f = id`.

`main` is the asked statement (the asker's "Does it imply ...?" read as a universal claim), with
no extra hypotheses on `A`, `R`, `S`; the asker's possible strengthenings (e.g. `A` containing a
field) are not addressed here.
-/

namespace OMA.S_mo_379036

/-- MathOverflow 379036: for a henselian local ring `A` and a smooth morphism `R → S` of finite
type `A`-algebras, a section of the special fibre `R/𝔪R → S/𝔪S` lifts to a section of
`R → S`. -/
theorem main : ∀ (A R S : Type) [CommRing A] [HenselianLocalRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    [Algebra.FiniteType A R] [Algebra.FiniteType A S] [Algebra.Smooth R S],
    (∃ s : S →+* R ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A R),
      s.comp (algebraMap R S) = Ideal.Quotient.mk _) →
    ∃ g : S →+* R, g.comp (algebraMap R S) = RingHom.id R := by
  sorry

end OMA.S_mo_379036
