import Mathlib

/-!
# Domino problems and virtual freeness

Conjecture 1 in Nicolás Bitar, *Contributions to the Domino Problem: Seeding,
Recurrence and Satisfiability*, https://arxiv.org/abs/2312.08911.

An input specifies the size of the alphabet and a list of forbidden triples.
The triples record two letter indices and a generator index. Letter indices
outside the alphabet never occur in a configuration. The seeded and recurrent
inputs also specify the designated letter. ComputablePred expresses the
existence of a decision algorithm on these finite inputs. As specified in
Section 2, the ambient group is infinite.
-/

namespace OMA.S_arxiv_2312_08911

universe u

abbrev DominoInput (d : ℕ) := ℕ × List (ℕ × ℕ × Fin d)

def AvoidsForbidden {G : Type u} [Group G] {d : ℕ} (s : Fin d → G)
    (input : DominoInput d) (x : G → Fin input.1) : Prop :=
  ∀ (g : G) (i : Fin d), ((x g).val, (x (g * s i)).val, i) ∉ input.2

def Domino {G : Type u} [Group G] {d : ℕ} (s : Fin d → G)
    (input : DominoInput d) : Prop :=
  ¬ ∃ x : G → Fin input.1, AvoidsForbidden s input x

def SeededDomino {G : Type u} [Group G] {d : ℕ} (s : Fin d → G)
    (input : DominoInput d × ℕ) : Prop :=
  ∃ x : G → Fin input.1.1, AvoidsForbidden s input.1 x ∧ (x 1).val = input.2

def RecurrentDomino {G : Type u} [Group G] {d : ℕ} (s : Fin d → G)
    (input : DominoInput d × ℕ) : Prop :=
  ∃ x : G → Fin input.1.1, AvoidsForbidden s input.1 x ∧
    {g : G | (x g).val = input.2}.Infinite

def VirtuallyFree (G : Type u) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H

theorem main : ∀ (G : Type u) [Group G] [Infinite G] (d : ℕ) (s : Fin d → G),
    Subgroup.closure (Set.range s) = ⊤ →
    (VirtuallyFree G ↔ ComputablePred (Domino s)) ∧
    (VirtuallyFree G ↔ ComputablePred (SeededDomino s)) ∧
    (VirtuallyFree G ↔ ComputablePred (RecurrentDomino s)) := by
  sorry

end OMA.S_arxiv_2312_08911
