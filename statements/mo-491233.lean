import Mathlib

/-!
# Stably complex representations

Source: https://mathoverflow.net/questions/491233
Problem by Shaoyun Bai (MathOverflow; CC BY-SA 4.0).

Let `Γ` be a finite group and suppose `V` is a finite-dimensional real `Γ`-representation.
If there exists a finite-dimensional complex `Γ`-representation `W` such that `V ⊕ W` is
isomorphic to a complex `Γ`-representation as a real representation, then `V` is isomorphic
to a complex `Γ`-representation as a real representation.
-/

namespace OMA.S_mo_491233

/-- Realification of a complex `Γ`-representation `ρ` by restricting scalars to `ℝ`. -/
noncomputable def realify {Γ W : Type*} [Monoid Γ] [AddCommMonoid W] [Module ℂ W]
    (ρ : Representation ℂ Γ W) : Representation ℝ Γ (RestrictScalars ℝ ℂ W) where
  toFun g :=
    { toFun := fun x =>
        (RestrictScalars.addEquiv ℝ ℂ W).symm (ρ g (RestrictScalars.addEquiv ℝ ℂ W x))
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        simp [RestrictScalars.smul_def] }
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

/-- Every stably complex finite-dimensional real representation of a finite group `Γ`
is isomorphic as a real `Γ`-representation to a complex `Γ`-representation. -/
theorem main :
    ∀ {Γ V : Type} [Group Γ] [Finite Γ] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (ρV : Representation ℝ Γ V),
      (∃ (W U : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
         (_ : AddCommGroup U) (_ : Module ℂ U) (_ : FiniteDimensional ℂ U)
         (ρW : Representation ℂ Γ W) (ρU : Representation ℂ Γ U),
         Nonempty ((ρV.prod (realify ρW)).Equiv (realify ρU))) →
      ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X) (_ : FiniteDimensional ℂ X)
        (ρX : Representation ℂ Γ X),
        Nonempty (ρV.Equiv (realify ρX)) := by
  sorry

end OMA.S_mo_491233
