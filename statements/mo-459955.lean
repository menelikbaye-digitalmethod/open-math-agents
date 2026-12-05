import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Card

/-!
# Normal subgroups of pure braid groups stable under strand bifurcation
Source: https://mathoverflow.net/questions/459955

We use the Artin presentation of the full braid group, with zero-based crossing
indices. Words are read in traversal order, so the product of the endpoint
transpositions sends final positions to initial positions. An ambient subgroup lies
in the pure braid group when each of its braids has a representative word with
identity endpoint permutation.

Bifurcation is encoded on words. The tracked strand is replaced by two adjacent
copies, and a crossing involving it becomes two crossings of the same sign.
Quantifying over pure words tests both inclusions for the standard bifurcation
map on every pure braid. Normality is in the full braid group at every level.

The question asks for further examples beyond the sequences of m-loose braids.
We ask for a sequence distinct from every such sequence. The deletion test runs
over every mask retaining exactly m strands. When m exceeds the strand count,
the test requires the braid to be the identity, as in the question.
-/

namespace OMA.S_mo_459955

/-- The index of an adjacent crossing in a braid on `n` strands. -/
abbrev Crossing (n : ℕ) := {i : ℕ // i + 1 < n}

/-- The distant commutation relators and adjacent Artin relators. -/
def artinRelations (n : ℕ) : Set (FreeGroup (Crossing n)) :=
  {r | (∃ i j : Crossing n, i.val + 1 < j.val ∧
      r = (FreeGroup.of i * FreeGroup.of j) * (FreeGroup.of j * FreeGroup.of i)⁻¹) ∨
    (∃ i j : Crossing n, i.val + 1 = j.val ∧
      r = (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)}

abbrev Braid (n : ℕ) := PresentedGroup (artinRelations n)

/-- A signed word, with `true` denoting a positive crossing. -/
abbrev Word (n : ℕ) := List (Crossing n × Bool)

def signedGenerator {G : Type*} [Group G] {α : Type*} (g : α → G) (s : α × Bool) : G :=
  if s.2 then g s.1 else (g s.1)⁻¹

def wordValue {G : Type*} [Group G] {α : Type*} (g : α → G)
    (w : List (α × Bool)) : G :=
  (w.map (signedGenerator g)).prod

def braidValue {n : ℕ} (w : Word n) : Braid n :=
  wordValue PresentedGroup.of w

/-- Endpoint permutations are extended by the identity outside the strand indices. -/
def swapAt (i : ℕ) : Equiv.Perm ℕ := Equiv.swap i (i + 1)

def wordPermutation {n : ℕ} (w : Word n) : Equiv.Perm ℕ :=
  wordValue (fun i : Crossing n ↦ swapAt i.val) w

/-- One crossing after bifurcating the strand currently in position `k`. -/
def cloneCrossing {n : ℕ} (k : ℕ) (s : Crossing n × Bool) : Word (n + 1) :=
  let low : Crossing (n + 1) := ⟨s.1.val, by have := s.1.property; omega⟩
  let high : Crossing (n + 1) := ⟨s.1.val + 1, by have := s.1.property; omega⟩
  if k = s.1.val then [(high, s.2), (low, s.2)]
  else if k = s.1.val + 1 then [(low, s.2), (high, s.2)]
  else if k < s.1.val then [(high, s.2)]
  else [(low, s.2)]

def cloneWord {n : ℕ} (k : ℕ) : Word n → Word (n + 1)
  | [] => []
  | s :: w => cloneCrossing k s ++ cloneWord (swapAt s.1.val k) w

/-- The signed word obtained by deleting the strands that the mask omits.
For a mask retaining exactly `m` strands, the rank check holds whenever both
crossing strands are kept. The rank counts only retained strands strictly to
their left. -/
def deleteWord {n m : ℕ} (keep : Fin n → Bool) : Word n → Word m
  | [] => []
  | (i, sign) :: w =>
    let left : Fin n := ⟨i.val, by have := i.property; omega⟩
    let right : Fin n := ⟨i.val + 1, i.property⟩
    let rest := deleteWord (keep ∘ Equiv.swap left right) w
    let rank := (Finset.univ.filter fun j : Fin n ↦ j < left ∧ keep j = true).card
    if keep left && keep right then
      if h : rank + 1 < m then (⟨rank, h⟩, sign) :: rest else rest
    else rest

/-- The deletion test for an `m`-loose braid. A mask moves with its strands. -/
def mLoose {n : ℕ} (m : ℕ) (b : Braid n) : Prop :=
  if n < m then b = 1
  else ∀ (w : Word n) (keep : Fin n → Bool), braidValue w = b →
    (Finset.univ.filter fun j ↦ keep j = true).card = m →
    braidValue (deleteWord (m := m) keep w) = 1

theorem main :
    ∃ H : (n : ℕ) → Subgroup (Braid n),
      (∀ n, (H n).Normal) ∧
      (∀ n, ∀ b ∈ H n, ∃ w : Word n, braidValue w = b ∧ wordPermutation w = 1) ∧
      (∀ n (k : Fin n) (w : Word n), wordPermutation w = 1 →
        (braidValue (cloneWord k.val w) ∈ H (n + 1) ↔ braidValue w ∈ H n)) ∧
      (∀ m : ℕ, ∃ n, ∃ w : Word n, wordPermutation w = 1 ∧
        ¬ (braidValue w ∈ H n ↔ mLoose m (braidValue w))) := by sorry

end OMA.S_mo_459955
