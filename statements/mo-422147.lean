import Mathlib

/-!
# Extensions containing the Schur cover II

Source: https://mathoverflow.net/questions/422147
Credit: @joaonevess

> Given two finite groups $G$ and $H$ such that $H$ is a perfect subgroup of $G$,
> does there always exist a finite solvable group $I$ such that the Schur cover
> of $H$ embeds into an extension of shape $I \cdot G$?

The posted answer uses the regular wreath product with the kernel of the Schur
cover and the ambient group $G$. A perfect subgroup equals its commutator
subgroup. A Schur covering map of a finite group is a finite stem extension
of maximal order: it is surjective with central kernel contained in the
commutator subgroup, and has maximal order among such extensions of $H$.
The group $W$ admitting a surjective homomorphism to $G$ has finite solvable
kernel $I$, and the covering group embeds by an injective homomorphism to $W$.
The proof constructs the wreath-product embedding from coset representatives.
-/

namespace OMA.S_mo_422147

def IsSchurCover {E H : Type} [Group E] [Group H] (p : E →* H) : Prop :=
  Function.Surjective p ∧ p.ker ≤ Subgroup.center E ∧ p.ker ≤ commutator E ∧
    ∀ (C : Type) [Group C] [Finite C] (q : C →* H),
      Function.Surjective q → q.ker ≤ Subgroup.center C → q.ker ≤ commutator C →
      Nat.card C ≤ Nat.card E

theorem main : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    commutator H = ⊤ →
    ∀ (E : Type) [Group E] [Finite E] (p : E →* H),
      IsSchurCover p →
      ∃ (W : Type) (_ : Group W) (_ : Finite W) (q : W →* G) (f : E →* W),
        Function.Surjective q ∧ Group.IsSolvable q.ker ∧ Function.Injective f := by
  sorry

end OMA.S_mo_422147
