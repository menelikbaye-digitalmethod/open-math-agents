import Mathlib

/-!
# Central extensions of orthogonal group by $C_2$

Source: https://mathoverflow.net/questions/378115
Credit: @Aryan-Poonacha

‘Are these the only possible central extensions (up to isomorphism)?’
I use finite-dimensional real definite quadratic spaces and isomorphisms of
extensions fixing the kernel and quotient. The kernel $C_2$ is realized
as the units of the integers. The Pin groups are generated inside the
Clifford algebra by the signed unit vectors and the scalar minus one.
Their projections act on vectors by twisted conjugation.
The reference request and the separate question identifying a cohomology
class are omitted. There was no accepted answer on 2026-11-29 UTC.
This submission gives its own answer and Clifford-algebra proof. The split
extension also appears in the comments.
-/

namespace OMA.S_mo_378115

def orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {g | ∀ v, Q (g v) = Q v}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb v => (ha (b v)).trans (hb v)
  inv_mem' := by
    intro a ha v
    simpa using (ha (a.symm v)).symm

def pinElements {V : Type*} [AddCommGroup V] [Module ℝ V] (q : QuadraticForm ℝ V) :
    Submonoid (CliffordAlgebra q) :=
  Submonoid.closure (insert (-1) ((CliffordAlgebra.ι q) '' {v | q v = 1 ∨ q v = -1}))

theorem main : ¬ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V), (Q.PosDef ∨ (-Q).PosDef) →
    ∀ (E : Type) [Group E] (S : GroupExtension ℤˣ E (orthogonal Q)),
      S.inl.range ≤ Subgroup.center E →
      ∃ q : QuadraticForm ℝ V, (q = Q ∨ q = -Q) ∧
        ∃ j : E →* CliffordAlgebra q, Function.Injective j ∧
          j (S.inl (-1)) = -1 ∧ Set.range j = (pinElements q : Set (CliffordAlgebra q)) ∧
          ∀ a v, CliffordAlgebra.ι q ((S.rightHom a).1 v) * j a =
            (CliffordAlgebra.involute (j a)) * CliffordAlgebra.ι q v := by
  sorry

end OMA.S_mo_378115
