import Mathlib

/-!
# Candy-sharing cats: perpetual motion machines of sizes 2, 4, 6 and 8

Source: https://mathoverflow.net/questions/446985
Credit: @zarnab222-dev

An M machine is the cats 1, ..., M sitting in a circle in some order with some distribution of
candies. While some cat n holds exactly n candies, the smallest such cat shares: it gives one
candy to each of the next cats clockwise until it runs out or every other cat got one, that is,
to the next min(n, M - 1) cats. A machine where there is always a next sharer is an M-PMM.
The question states: We know 2,4,6,8-PMM exist. This states that claim.
Conventions: ord lists the labels of the cats in clockwise order (position i + 1 follows
position i, and position 0 follows the last one), c lists their candies in the same order;
ord must be a permutation of 1, ..., M. run t is the state after t sharings, or none once
no cat qualifies; IsPMM says run t exists for every t.
-/

namespace OMA.S_mo_446985

/-- The position of the sharer: among the labels 1, 2, ..., M in increasing order the first
label n whose cat holds exactly n candies, returned as the position of that cat. -/
def sharer (ord c : List ℕ) : Option ℕ :=
  ((List.range' 1 ord.length).find? (fun n => c.getD (ord.idxOf n) 0 == n)).map
    (fun n => ord.idxOf n)

/-- The cat at position i shares: it gives one candy to each of the next min(n, M - 1) cats
clockwise, where n is its label. -/
def share (ord c : List ℕ) (i : ℕ) : List ℕ :=
  (List.range ord.length).map fun j =>
    if j = i then c.getD j 0 - min (ord.getD i 0) (ord.length - 1)
    else if 1 ≤ (j + ord.length - i) % ord.length ∧
        (j + ord.length - i) % ord.length ≤ min (ord.getD i 0) (ord.length - 1)
      then c.getD j 0 + 1
      else c.getD j 0

/-- The state after the next sharing, or none if no cat qualifies. -/
def next (ord c : List ℕ) : Option (List ℕ) := (sharer ord c).map (share ord c)

/-- The state after t sharings, or none if the process stopped before. -/
def run (ord c : List ℕ) : ℕ → Option (List ℕ)
  | 0 => some c
  | t + 1 => (run ord c t).bind (next ord)

/-- The machine (ord, c) is a perpetual motion machine: there is always a next sharer. -/
def IsPMM (ord c : List ℕ) : Prop := ∀ t : ℕ, (run ord c t).isSome

theorem main : ∀ M ∈ ({2, 4, 6, 8} : Finset ℕ), ∃ ord c : List ℕ,
    ord.Perm (List.range' 1 M) ∧ c.length = M ∧ IsPMM ord c := by
  sorry

end OMA.S_mo_446985
