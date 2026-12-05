import Mathlib

/-!
# Passing to torsion of an exact sequence

Source: https://mathoverflow.net/questions/388887
Credit: @kieranhiett-maker

The proposed surjectivity fails for abelian groups already at n = 4 with
A = C = ℤ/2. Then C[4] = C and A/4A = A canonically. The lift formula
for the connecting homomorphism δ reads i(δ(q(b))) = 4b. We quantify
over all extensions, so the conclusion applies to every extension class.
-/
namespace OMA.S_mo_388887

abbrev F := ZMod 2

/-- A map obtained by the connecting construction for some short exact
sequence of abelian groups with both ends ℤ/2 and multiplier 4. -/
def Realized (f : F →+ F) : Prop :=
  ∃ (B : Type) (_ : AddCommGroup B) (i : F →+ B) (q : B →+ F),
    Function.Injective i ∧ Function.Surjective q ∧ q.ker = i.range ∧
      ∀ b : B, i (f (q b)) = 4 • b

/-- Every connecting map in this case is zero, and the identity is missed. -/
theorem main : (∀ f : F →+ F, Realized f → f = 0) ∧
    ¬ Realized (AddMonoidHom.id F) := by
  sorry

end OMA.S_mo_388887
