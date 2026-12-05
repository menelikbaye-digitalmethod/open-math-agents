import Mathlib
/-! # Weakly functorial resolution of quasi-compact T₁ spaces
https://mathoverflow.net/questions/456437 -/
namespace OMA.S_mo_456437
structure Input where
  X : TopCat.{0}
  comp : CompactSpace X
  sep : T1Space X
structure Cover (A : Input) where
  Y : CompHaus.{0}
  p : C(Y, A.X)
  onto : Function.Surjective p
  small : Cardinal.mk Y < (2 : Cardinal) ^ ((2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.mk A.X))
theorem main : ∃ F : (A : Input) → Cover A, ∀ (S X : Input) (f : C(S.X, X.X)), ∃ g : C((F S).Y, (F X).Y), ∀ y, (F X).p (g y) = f ((F S).p y) := by sorry
end OMA.S_mo_456437
