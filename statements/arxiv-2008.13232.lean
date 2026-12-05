import Mathlib

namespace OMA.S_arxiv_2008_13232

abbrev Vertex (α : List ℕ) := Fin (α.sum + 1)

/-- The order ideal condition on the alternating covering relations. -/
def IsFenceIdeal (α : List ℕ) (A : Finset (Vertex α)) : Prop :=
  ∀ j : Fin α.length, ∀ x y : Vertex α,
    let start := (α.take j.val).sum
    start ≤ x.val → x.val < start + α.get j → y.val = x.val + 1 →
      if j.val % 2 = 0 then (y ∈ A → x ∈ A) else (x ∈ A → y ∈ A)

abbrev FenceIdeal (α : List ℕ) := {A : Finset (Vertex α) // IsFenceIdeal α A}

noncomputable def rankCount (α : List ℕ) (k : ℕ) : ℕ :=
  {A : FenceIdeal α | A.val.card = k}.ncard

def SymmetricRanks (α : List ℕ) : Prop :=
  let n := α.sum + 1
  ∀ k ≤ n, rankCount α k = rankCount α (n - k)

/-- Read the ranks from alternating ends, in the order of the interlacing inequalities. -/
def interlacedRank (n : ℕ) (reverseRanks : Bool) (i : ℕ) : ℕ :=
  let k := if i % 2 = 0 then i / 2 else n - i / 2
  if reverseRanks then n - k else k

def Interlacing (α : List ℕ) (reverseRanks : Bool) : Prop :=
  let n := α.sum + 1
  ∀ i < n, rankCount α (interlacedRank n reverseRanks i) ≤
    rankCount α (interlacedRank n reverseRanks (i + 1))

/-- The shift of twice the allowed chain center, prescribed by Conjecture 1.4. -/
def PrescribedShift (α : List ℕ) (shift : ℤ) : Prop :=
  if α.length = 1 then shift = 0
  else if α.length % 2 = 0 then shift = -1
  else if α.headD 0 > (α.getLast?).getD 0 then shift = -1
  else if α.headD 0 < (α.getLast?).getD 0 then shift = 1
  else
    let inner := (α.drop 1).dropLast
    (SymmetricRanks inner ∧ shift = 0) ∨
      (¬ SymmetricRanks inner ∧
        ((Interlacing inner false ∧ shift = -1) ∨ (Interlacing inner true ∧ shift = 1)))

/-- A partition into saturated chains with the prescribed endpoint-rank sums. -/
def HasCenteredChains (α : List ℕ) : Prop :=
  ∃ (shift : ℤ) (c : ℕ) (label : FenceIdeal α → Fin c) (lo hi : Fin c → ℕ),
    PrescribedShift α shift ∧
    (∀ A B : FenceIdeal α, label A = label B → A.val.card ≤ B.val.card → A.val ⊆ B.val) ∧
    ∀ i : Fin c, lo i ≤ hi i ∧
      (((lo i : ℤ) + (hi i : ℤ) = (α.sum : ℤ) + 1) ∨
        ((lo i : ℤ) + (hi i : ℤ) = (α.sum : ℤ) + 1 + shift)) ∧
      ∀ k : ℕ, (lo i ≤ k ∧ k ≤ hi i) ↔ ∃ A : FenceIdeal α, label A = i ∧ A.val.card = k

/-- Conjecture 1.5 of https://arxiv.org/html/2008.13232. -/
theorem main :
    ∀ α : List ℕ, α ≠ [] → (∀ a ∈ α, 0 < a) → HasCenteredChains α := by
  sorry

end OMA.S_arxiv_2008_13232
