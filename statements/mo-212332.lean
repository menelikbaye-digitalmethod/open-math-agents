import Mathlib

/-!
# Minimum weight of a partial Latin rectangle with autotopism group C_2 and autoparatopism group S_3

Source: https://mathoverflow.net/questions/212332
-- Credit: @max-otc

Question: what is the minimum weight (number of non-empty cells) of a partial Latin rectangle
with autotopism group isomorphic to `C_2` and autoparatopism group isomorphic to `S_3`?

Conventions:
* A partial Latin rectangle is `L : Fin r → Fin s → Option (Fin n)` (`none` is the empty cell),
  with each symbol occurring at most once in each row and column. Each row, each column and each
  symbol occurs at least once.
* The weight is the number of non-empty cells.
* Let `ι = Fin r ⊕ Fin s ⊕ Fin n` be the disjoint union of the row, column and symbol sets. The
  cell `(i, j, k)` with `L i j = some k` is encoded as the 3-element subset
  `{inl i, inr (inl j), inr (inr k)}` of `ι`.
* A paratopism is a permutation of `ι` that maps each of the three blocks (rows, columns,
  symbols) onto a block. It is an autotopism if it maps each block to itself. Both are
  automorphisms when the set of encoded cells is preserved. These form subgroups of `Perm ι`.
  Since every row, column and symbol is used, this encoding is faithful.
* The claim is that the minimum weight exists. Its value is the answer to the question.
-/

open scoped Pointwise

namespace OMA.S_mo_212332

/-- Disjoint union of the row, column and symbol index sets. -/
abbrev Idx (r s n : ℕ) := Fin r ⊕ Fin s ⊕ Fin n

/-- Which block (row = 0, column = 1, symbol = 2) an element belongs to. -/
def tag {r s n : ℕ} : Idx r s n → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- The block of index `t`. -/
def blk {r s n : ℕ} (t : Fin 3) : Set (Idx r s n) := {x | tag x = t}

/-- The set of three blocks. -/
def blocks (r s n : ℕ) : Set (Set (Idx r s n)) := Set.range (fun t : Fin 3 => blk t)

/-- Partial Latin rectangle conditions, including the non-emptiness conditions (a), (b), (c). -/
def IsPLR {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) : Prop :=
  (∀ i j j', j ≠ j' → ∀ k, L i j = some k → L i j' ≠ some k) ∧
  (∀ i i' j, i ≠ i' → ∀ k, L i j = some k → L i' j ≠ some k) ∧
  (∀ i, ∃ j, (L i j).isSome) ∧
  (∀ j, ∃ i, (L i j).isSome) ∧
  (∀ k, ∃ i j, L i j = some k)

/-- Number of non-empty cells. -/
def weight {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin r × Fin s => (L p.1 p.2).isSome).card

/-- The cells of `L` encoded as 3-element subsets of `Idx r s n`. -/
def cells {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) : Set (Set (Idx r s n)) :=
  {c | ∃ i j k, L i j = some k ∧
    c = {Sum.inl i, Sum.inr (Sum.inl j), Sum.inr (Sum.inr k)}}

/-- Autotopism group: permutations of rows, columns, symbols preserving `L`. -/
def autotopismGroup {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) :
    Subgroup (Equiv.Perm (Idx r s n)) :=
  (⨅ t : Fin 3, MulAction.stabilizer (Equiv.Perm (Idx r s n)) (blk t : Set (Idx r s n))) ⊓
    MulAction.stabilizer (Equiv.Perm (Idx r s n)) (cells L)

/-- Autoparatopism group: autotopisms composed with conjugations (coordinate permutations). -/
def autoparatopismGroup {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) :
    Subgroup (Equiv.Perm (Idx r s n)) :=
  MulAction.stabilizer (Equiv.Perm (Idx r s n)) (blocks r s n) ⊓
    MulAction.stabilizer (Equiv.Perm (Idx r s n)) (cells L)

/-- The minimum weight of a partial Latin rectangle with autotopism group `≅ C_2` and
autoparatopism group `≅ S_3` exists. -/
theorem main :
    ∃ m : ℕ, IsLeast
      {w : ℕ | ∃ (r s n : ℕ) (L : Fin r → Fin s → Option (Fin n)),
        IsPLR L ∧
        Nonempty (autotopismGroup L ≃* Multiplicative (ZMod 2)) ∧
        Nonempty (autoparatopismGroup L ≃* Equiv.Perm (Fin 3)) ∧
        weight L = w} m := by
  sorry

end OMA.S_mo_212332
