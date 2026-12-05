import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Minimum arbitrary swaps to group a word

Source: https://mathoverflow.net/questions/358849
Credit: @davidNbreslauer

A swap exchanges any two positions. The letters can occur in any block order.
The first conclusion gives an executable minimum for every finite word. The second
gives an exact polynomial-size reduction from the prescribed-target clique token
swapping problem to free-order grouping. The reduction uses one row per color,
N active candidate columns and 2N+1 fixed guard columns. This is the combinatorial
part of the NP-completeness classification when the alphabet is part of the input.
Bonnet et al. prove hardness of the prescribed-target problem; Yamanaka et al.
give a fixed-parameter algorithm in the alphabet size for that problem.
-/

namespace OMA.S_mo_358849

/-- Apply the swaps from left to right. Colors follow the positions being exchanged. -/
def Exec {I C : Type*} [DecidableEq I] (s : I → C) (p : List (I × I)) : I → C :=
  match p with
  | [] => s
  | (a,b) :: xs => Exec (s ∘ Equiv.swap a b) xs

/-- The source word can reach the prescribed target in at most k arbitrary swaps. -/
def Within {I C : Type*} [DecidableEq I] (s t : I → C) (k : ℕ) : Prop :=
  ∃ p : List (I × I), p.length ≤ k ∧ Exec s p = t

/-- All positions between two equal letters carry the same letter. -/
abbrev Grouped {n m : ℕ} (w : Fin n → Fin m) : Prop :=
  ∀ i j l : Fin n, i ≤ j → j ≤ l → w i = w l → w j = w i

/-- Try every next pair of positions, stopping as soon as the word is grouped. -/
def search {n m : ℕ} (w : Fin n → Fin m) (k : ℕ) : Bool :=
  match k with
  | 0 => decide (Grouped w)
  | k+1 => decide (Grouped w ∨ ∃ a b : Fin n, search (w ∘ Equiv.swap a b) k = true)

/-- The smallest successful budget, including n as a guaranteed upper bound. -/
def minimum {n m : ℕ} (w : Fin n → Fin m) : ℕ :=
  let good := (Finset.range n).filter fun k => search w k = true
  (insert n good).min' (Finset.insert_nonempty n good)

/-- The reduction lays out m consecutive rows with n candidate and 2n+1 guard columns. -/
abbrev Cell (n m : ℕ) := Fin m × (Fin n ⊕ Fin (2*n+1))

/-- Place original token i in column i of its target row and fill the other cells with the row color. -/
def padded {n m : ℕ} (s t : Fin n → Fin m) : Cell n m → Fin m
  | (c, Sum.inl i) => if t i = c then s i else c
  | (c, Sum.inr _) => c

/-- Order all cells first by row, then by column rank. -/
def RowLE {m : ℕ} {B : Type*} (rank : B → ℕ) (x y : Fin m × B) : Prop :=
  x.1 < y.1 ∨ x.1 = y.1 ∧ rank x.2 ≤ rank y.2

/-- The intervening-position grouping condition for a word in row-major order. -/
def RowGrouped {m : ℕ} {B : Type*} (rank : B → ℕ) (w : Fin m × B → Fin m) : Prop :=
  ∀ x y z, RowLE rank x y → RowLE rank y z → w x = w z → w y = w x

/-- Read candidate columns before guard columns in each row. -/
def cellRank (n : ℕ) : Fin n ⊕ Fin (2*n+1) → ℕ := Sum.elim Fin.val (fun j => n + j.val)

/-- The exact minimum for arbitrary words and a reduction for unrestricted block order. -/
theorem main :
    (∀ {n m : ℕ} (w : Fin n → Fin m),
      IsLeast {k : ℕ | ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p)} (minimum w)) ∧
    ∀ {n m : ℕ} (s t : Fin n → Fin m), (∃ π : Equiv.Perm (Fin n), s = t ∘ π) →
      ∀ k : ℕ, k ≤ n → Fintype.card (Cell n m) = m * (3*n+1) ∧
        ((∃ p : List (Cell n m × Cell n m), p.length ≤ k ∧
            RowGrouped (cellRank n) (Exec (padded s t) p)) ↔ Within s t k) := by
  sorry

end OMA.S_mo_358849
