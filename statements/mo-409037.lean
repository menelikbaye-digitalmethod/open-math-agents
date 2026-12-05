import Mathlib

/-!
# The Tarski-Lindenbaum theorem of the middle value

Source: https://mathoverflow.net/questions/409037
Credit: @xor2k

The question quotes the following theorem from E. Casari, La Matematica della Verita (2006),
attributed there to Tarski and Lindenbaum (1926) and stated without proof:
  If A ⊆ B ⊆ C and A' ⊆ C' and f : A → A', g : C → C' are bijections, then there is a
  bijection h : B → B', for some B' such that A' ⊆ B' ⊆ C'.
and asks:
  Does the MV theorem follow from the KT theorem or from the CBS theorem?
  What is the significance of the MV theorem?

What is stated: the MV theorem itself, as quoted. The two questions of the post (whether it
follows from the Knaster-Tarski or the Cantor-Schroeder-Bernstein theorem, and its significance)
are about derivability and meaning and are not stated.

Conventions:
* A, B, C are subsets of a type α and A', C' are subsets of a type β (in possibly different
  universes); a bijection between two sets is an equivalence `≃` of the corresponding subtypes.
* The statement is proved in Lean, that is, with the axiom of choice; the question whether a
  choice-free proof via Knaster-Tarski or Cantor-Schroeder-Bernstein exists is not addressed.
-/

namespace OMA.S_mo_409037

universe u v

/-- The theorem of the middle value: if `A ⊆ B ⊆ C`, `A' ⊆ C'`, and there are bijections
`A → A'` and `C → C'`, then there is a set `B'` with `A' ⊆ B' ⊆ C'` and a bijection `B → B'`. -/
theorem main : ∀ (α : Type u) (β : Type v) (A B C : Set α) (A' C' : Set β),
    A ⊆ B → B ⊆ C → A' ⊆ C' → (A ≃ A') → (C ≃ C') →
    ∃ B' : Set β, A' ⊆ B' ∧ B' ⊆ C' ∧ Nonempty (B ≃ B') := by
  sorry

end OMA.S_mo_409037
