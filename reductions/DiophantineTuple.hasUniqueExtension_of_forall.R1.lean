import FormalConjectures.Wikipedia.DiophantineTuple

/-! Reduction of the strong Diophantine 5-tuple conjecture to the classical regular-extension
mechanism.  If a larger extension differs from the regular extension, the two extensions together
with the original triple generate a Diophantine 5-tuple, contradicting the theorem of
He, Togbé and Ziegler. -/

namespace OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1

open DiophantineTuple

/-- Regular-extension input: for every integral Diophantine triple, `regularExtension a b c`
gives a larger compatible fourth element. -/
def H1 : Prop :=
  ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card = 3 →
    IsIntegralDiophantineTuple {a, b, c} →
    IsIntegralDiophantineTuple {a, b, c, regularExtension a b c} ∧
      max a (max b c) < regularExtension a b c

/-- Quintuple-generation input: two distinct larger extensions of the same integral Diophantine
triple are mutually compatible, hence together with the triple they form a Diophantine 5-tuple. -/
def H2 : Prop :=
  ∀ a b c d e : ℕ, ({a, b, c} : Finset ℕ).card = 3 →
    IsIntegralDiophantineTuple {a, b, c, d} →
    IsIntegralDiophantineTuple {a, b, c, e} →
    max a (max b c) < d → max a (max b c) < e → d ≠ e →
    IsIntegralDiophantineTuple {a, b, c, d, e} ∧
      ({a, b, c, d, e} : Finset ℕ).card = 5

/-- He, Togbé and Ziegler's Diophantine 5-tuple theorem. -/
def H3 : Prop := NoIntegralDiophantineFiveTuple

theorem main : H1 → H2 → H3 → type_of% @DiophantineTuple.hasUniqueExtension_of_forall := by
  intro hreg hquint hno a b c hcard htriple
  have hno' : NoIntegralDiophantineFiveTuple := hno
  unfold HasUniqueExtension
  constructor
  · exact htriple
  · intro d hd hdmax
    by_contra hne
    obtain ⟨hequad, hemax⟩ := hreg a b c hcard htriple
    obtain ⟨hfive, hcard5⟩ :=
      hquint a b c d (regularExtension a b c) hcard hd hequad hdmax hemax hne
    exact hno' ⟨{a, b, c, d, regularExtension a b c}, hfive, hcard5⟩

end OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1
