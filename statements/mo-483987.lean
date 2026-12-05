import Mathlib

/-!
# Does there exist a multi-valued "monotone" and "compact" map from a Boolean algebra to the "free" part of $\mathcal{P}(\kappa)$?

Source: https://mathoverflow.net/questions/483987 (David Gao, 12 December 2024)
Credit: @sobrien032

> Does there exist a Boolean algebra $A$, an infinite cardinal $\kappa$, and a multi-valued map $f$ from $A$ to $\mathcal{P}(\kappa)$ (i.e., a map $f: A \to \mathcal{P}(\mathcal{P}(\kappa))$), s.t.,
>
> 1. $f(0) = \{\varnothing\}$, $f(1) = \{\kappa\}$;
>
> 2. $f(a)$ is nonempty for any $a \in A$;
>
> 3. $f$ is "weakly monotone", i.e., for any $a,b \in A$, any $S_a \in f(a)$ and $S_b \in f(b)$, there exists $S \in f(a \wedge b)$ s.t. $S \subset S_a \cap S_b$ (note that this is exactly saying $f$ is monotone if it happens to be single-valued);
>
> 4. $f$ is "compact", i.e., for any $a_1, \cdots, a_n \in A$ with $\bigvee_{i=1}^n a_i = 1$, and for any $S_i \in f(a_i)$, we have $\bigcup_{i=1}^n S_i = \kappa$;
>
> 5. $f$ is "free", i.e., for any ultrafilter $\mathcal{U}$ on $A$, we have $\bigcap_{a \in \mathcal{U}} \bigcap_{S \in f(a)} S = \varnothing$.

`main` states the affirmative existence claim with all five conditions.

Conventions:
* `A` carries Mathlib's `BooleanAlgebra` structure, with `⊥` and `⊤` representing zero and one.
  An infinite type `K` represents the underlying set of the infinite cardinal, so `Set.univ`
  represents the full set and `f : A → Set (Set K)` is the multi-valued map.
* The inclusion in clause 3 allows equality, as in the question's single-valued interpretation.
* A finite family is indexed by `Fin n`, allowing repeated elements. The finite join is
  `Finset.univ.sup a`. The empty join is `⊥`, and the empty union is `∅`. The endpoint
  conditions on an infinite `K` force `⊥ ≠ ⊤`, so the `n = 0` compactness implication is vacuous.
* An ultrafilter on `A` is a maximal proper lattice filter. This is `IsCoatom U` for Mathlib's
  `Order.PFilter A`, ordered by inclusion with the whole algebra as its top filter. Both
  restricted intersections in clause 5 range over all members of their respective sets.
* The earlier question, the remark on redundancy, and the topological motivation are background
  for the existence question. They add no conditions to `main`.
-/

namespace OMA.S_mo_483987

universe u v

/-- A Boolean algebra and a multi-valued map satisfying the five conditions exist. -/
theorem main :
    ∃ (A : Type u) (_ : BooleanAlgebra A) (K : Type v) (_ : Infinite K)
      (f : A → Set (Set K)),
      f ⊥ = {∅} ∧ f ⊤ = {Set.univ} ∧
      (∀ a : A, (f a).Nonempty) ∧
      (∀ (a b : A) (Sa Sb : Set K), Sa ∈ f a → Sb ∈ f b →
        ∃ S ∈ f (a ⊓ b), S ⊆ Sa ∩ Sb) ∧
      (∀ (n : ℕ) (a : Fin n → A) (S : Fin n → Set K),
        Finset.univ.sup a = ⊤ → (∀ i, S i ∈ f (a i)) → (⋃ i, S i) = Set.univ) ∧
      (∀ U : Order.PFilter A, IsCoatom U →
        (⋂ a ∈ (U : Set A), ⋂ S ∈ f a, S) = ∅) := by
  sorry

end OMA.S_mo_483987
