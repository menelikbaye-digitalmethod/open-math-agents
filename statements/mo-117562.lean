import Mathlib

/-!
# The transposition graph of S_n for n = 2 and n = 3

Question: let G_n be the graph with vertex set S_n (permutations of an n-element set) where two
permutations are adjacent iff one is obtained from the other by applying a transposition. The
question lists G_1 = K_1, G_2 = K_2, G_3 = K_{3,3} and asks what G_n looks like in general.

Source: https://mathoverflow.net/questions/117562
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes: this formalizes only the explicit small cases G_2 = K_2 and G_3 = K_{3,3} from
the question (not the general structure of G_n). Two permutations s, t of Fin n are adjacent iff
t = s * swap i j for some i != j. For n = 2 any two distinct permutations are adjacent (and there
are two permutations). For n = 3 the even and the odd permutations form two classes of size 3 and
s, t are adjacent iff they have different sign (complete bipartite graph on 3 + 3 vertices).
-/

namespace OMA.S_mo_117562

/-- Adjacency in the transposition graph on the permutations of `Fin n`. -/
def Adj (n : ℕ) (s t : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ t = s * Equiv.swap i j

theorem main :
    (Fintype.card (Equiv.Perm (Fin 2)) = 2 ∧
      ∀ s t : Equiv.Perm (Fin 2), Adj 2 s t ↔ s ≠ t) ∧
    ((Finset.univ.filter (fun s : Equiv.Perm (Fin 3) => Equiv.Perm.sign s = 1)).card = 3 ∧
      (Finset.univ.filter (fun s : Equiv.Perm (Fin 3) => Equiv.Perm.sign s = -1)).card = 3 ∧
      ∀ s t : Equiv.Perm (Fin 3), Adj 3 s t ↔ Equiv.Perm.sign s ≠ Equiv.Perm.sign t) := by sorry

end OMA.S_mo_117562
