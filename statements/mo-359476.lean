import Mathlib

/-!
# Decreasing sequences in a finitely generated closure algebra

Source: https://mathoverflow.net/questions/359476
Credit: @pankajarm

What is stated: the question considers a finitely generated closure algebra and the decreasing
sequences of its elements that have no lower bound, calls two such sequences equivalent when
every member of one lies above some member of the other and vice versa, and asks whether there
can be uncountably many such sequences up to equivalence. `main` says yes: there is a closure
algebra, that is a Boolean algebra `B` with an operator `c` satisfying the Kuratowski axioms
(c 0 = 0, x <= c x, c (c x) = c x, c (x join y) = c x join c y), which is finitely generated
(a finite set `G` such that every subset of `B` containing `G` and closed under complement,
join and `c` is all of `B`), together with an uncountable set `S` of sequences in `B` such that
every sequence in `S` is strictly decreasing and has no lower bound other than the bottom
element, and any two distinct sequences in `S` are inequivalent in the sense of the question.
Reading choices: a closure algebra is taken in the McKinsey-Tarski sense (Boolean algebra with
a Kuratowski closure operator); generation is under complement, join and closure, from which
meet, bottom and top are derived; since the bottom element is a lower bound of everything,
no lower bound is read as no nonzero lower bound; decreasing is taken in the strict sense
(which also makes every term nonzero); the set `S` is uncountable in the sense
`¬ S.Countable`; an uncountable family of pairwise inequivalent sequences is exactly an
uncountable number of sequences after factoring out the equivalence.
Asks left out: none (the informal remark about limit points in a completion is not formalized).
How it is settled: proved in the proof file. The algebra is the algebra of sets of finite
binary words generated, under Boolean operations and up-closure for the suffix order (the
binary tree), by the set of words of even length and the set of words beginning with false;
it contains every singleton and hence every cone, and the cones along the uncountably many
infinite branches give pairwise inequivalent strictly decreasing sequences with empty
intersection.
-/

namespace OMA.S_mo_359476

theorem main :
    ∃ (B : Type) (_ : BooleanAlgebra B) (c : B → B),
      (c ⊥ = ⊥ ∧ (∀ x, x ≤ c x) ∧ (∀ x, c (c x) = c x) ∧ ∀ x y, c (x ⊔ y) = c x ⊔ c y) ∧
      (∃ G : Finset B, ∀ T : Set B, (∀ g ∈ G, g ∈ T) → (∀ x ∈ T, xᶜ ∈ T) →
        (∀ x ∈ T, ∀ y ∈ T, x ⊔ y ∈ T) → (∀ x ∈ T, c x ∈ T) → ∀ x, x ∈ T) ∧
      ∃ S : Set (ℕ → B), ¬ S.Countable ∧
        (∀ f ∈ S, StrictAnti f ∧ ∀ b, (∀ n, b ≤ f n) → b = ⊥) ∧
        ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
          ¬ ((∀ n, ∃ m, g m ≤ f n) ∧ (∀ n, ∃ m, f m ≤ g n)) := by sorry

end OMA.S_mo_359476
