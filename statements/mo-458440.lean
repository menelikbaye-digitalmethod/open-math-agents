import Mathlib

/-!
Source: https://mathoverflow.net/questions/458440
Credit: @joaonevess

Question: Turning arrows around, is there a group $S_\mathbb{N}$ with the following strong properties?

For every finite group $F$ there is a surjective group homomorphism $\pi:S_\mathbb{N}\to F$, and

If $G^*$ is a group such that for every finite group $F$ there is a surjective group
homomorphism $\pi:G^*\to F$, then there is a surjective group homomorphism $s:G^*\to S_\mathbb{N}$.

CoversFinite is the first property, and the second says every group with this
property has the candidate group as a quotient. All maps here are ordinary
group homomorphisms. The subscript on the candidate group imposes no
countability hypothesis.

The top answer identifies the decisive free-group and direct-product tests.
The proof completes that answer: a countable quotient of the compact product
cannot in turn surject onto cyclic groups of infinitely many distinct prime
orders. Compactness solves a chain of power equations in the product, allowing
one to diagonalize against any enumeration of the proposed quotient.
-/

namespace OMA.S_mo_458440

def CoversFinite (G : Type) [Group G] : Prop :=
  ∀ (F : Type) [Group F] [Finite F], ∃ f : G →* F, Function.Surjective f

theorem main :
    ∃ (S : Type) (g : Group S),
      letI : Group S := g
      CoversFinite S ∧
        ∀ (G : Type) [Group G], CoversFinite G → ∃ s : G →* S, Function.Surjective s := by
  sorry

end OMA.S_mo_458440
