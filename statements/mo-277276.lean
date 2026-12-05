import Mathlib

/-!
# Counting moves that preserve a bipartite neighborhood

WiFO215, MathOverflow question 277276 (CC BY-SA 3.0).
https://mathoverflow.net/questions/277276/moving-subsets-of-bipartite-graph
Jon Noel, Timothy Chow and Peter Heinig asked for clarification. The author
specifies that the quantity to preserve is the size of the right neighborhood.

The move is literally insertion followed by erasure. The set U lets one count
all ordered choices in the question (U = univ) or only exchanges with a new
vertex (U = univ ∖ S). Pairs are written (removed vertex, inserted vertex).

Lean statement and proof by @astrobiopunk with Codex.
-/

namespace OMA.S_mo_277276

open Finset

def hood {l r : ℕ} (N : Fin l → Finset (Fin r)) (S : Finset (Fin l)) := S.biUnion N

def boundary {l r : ℕ} (N : Fin l → Finset (Fin r)) (S : Finset (Fin l)) :=
  univ.filter fun u => ((N u) ∩ hood N S).Nonempty

/-- Right vertices whose unique neighbor in S is v, for v ∈ S. -/
def exclusive {l r : ℕ} (N : Fin l → Finset (Fin r)) (S : Finset (Fin l)) (v : Fin l) :=
  (N v).filter fun y => ∀ w ∈ S, w ≠ v → y ∉ N w

def added {l r : ℕ} (N : Fin l → Finset (Fin r)) (v u : Fin l) : Finset (Fin r) :=
  if u = v then ∅ else N u

def moves {l r : ℕ} (N : Fin l → Finset (Fin r)) (S U : Finset (Fin l)) :=
  (S ×ˢ (boundary N S ∩ U)).filter fun vu =>
    (hood N ((insert vu.2 S).erase vu.1)).card = (hood N S).card

def regular {l r : ℕ} (N : Fin l → Finset (Fin r)) (dl dr : ℕ) : Prop :=
  (∀ v, (N v).card = dl) ∧ (∀ y, (univ.filter (fun v => y ∈ N v)).card = dr)

theorem main :
    (∀ (l r : ℕ) (N : Fin l → Finset (Fin r)) (S U : Finset (Fin l)),
      (moves N S U).card = ∑ v ∈ S, ((boundary N S ∩ U).filter fun u =>
        (added N v u \ hood N S).card = (exclusive N S v \ added N v u).card).card) ∧
    (∀ (l r dl dr : ℕ) (N : Fin l → Finset (Fin r)) (S : Finset (Fin l)),
      regular N dl dr → S.card * dl ≤ (hood N S).card * dr) ∧
    (∃ (N : Fin 10 → Finset (Fin 5)) (S T Z : Finset (Fin 10)),
      regular N 2 4 ∧ S.card = 3 ∧ T.card = 3 ∧ Z.card = 3 ∧
      (hood N S).card = 4 ∧ (hood N T).card = 4 ∧
      (moves N S univ).card = 15 ∧ (moves N T univ).card = 16 ∧
      (moves N S (univ \ S)).card = 15 ∧ (moves N T (univ \ T)).card = 13 ∧
      (moves N Z (univ \ Z)).card = 0) := by
  sorry

end OMA.S_mo_277276
