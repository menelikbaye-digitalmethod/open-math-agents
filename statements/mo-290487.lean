import Mathlib

/-!
# Equidistribution of two anchored 123-pattern statistics

Source: FindStat, https://mathoverflow.net/questions/290487 (CC BY-SA).
The maps are FindStat Mp00068 and Mp00089.
Credit: @SantaDemolisher
-/

namespace OMA.S_mo_290487

/-- Words store the values 1 through n and use zero-based list indices. -/
abbrev Word := List ℕ

def entry (w : Word) (i : ℕ) : ℕ := w[i]?.getD 0

def positions (w : Word) := List.range w.length

def leftMin (w : Word) (i : ℕ) : Bool :=
  (List.range i).all fun j => entry w i < entry w j

def rightRecords (cmp : ℕ → ℕ → Bool) (w : Word) : ℕ :=
  ((positions w).filter fun i =>
    (positions w).all fun j => j ≤ i || cmp (entry w i) (entry w j)).length

/-- Keep the left-to-right minima in place and fill the other positions with
the remaining values in decreasing order (Simion–Schmidt). -/
def simionSchmidt (w : Word) : Word :=
  let holes := (positions w).filter fun i => !(leftMin w i)
  let values := (holes.map (entry w)).mergeSort (fun a b => a ≥ b)
  (positions w).map fun i =>
    if leftMin w i then entry w i else entry values ((holes.filter (· < i)).length)

/-- In FindStat's left-to-right multiplication convention the long cycle acts
first, followed by the inverse permutation. -/
def invKreweras (w : Word) : Word :=
  (positions w).map fun i => w.idxOf ((i + 1) % w.length + 1) + 1

/-- Increasing triples whose first two positions are the first two positions of w. -/
def anchoredTwo (w : Word) : ℕ :=
  ((positions w).filter fun k =>
    1 < k && entry w 0 < entry w 1 && entry w 1 < entry w k).length

/-- Increasing triples whose first position is the first position of w. -/
def anchoredOne (w : Word) : ℕ :=
  ((positions w).map fun j =>
    ((positions w).filter fun k => 0 < j && j < k &&
      entry w 0 < entry w j && entry w j < entry w k).length).sum

def leftStats (w : Word) : ℕ × ℕ × ℕ × ℕ :=
  (anchoredTwo w, entry w 0,
   ((positions w).filter fun i => i + 1 < w.length &&
     entry w (i + 1) == entry w i + 1).length,
   ((positions w).filter (leftMin w)).length)

def rightStats (w : Word) : ℕ × ℕ × ℕ × ℕ :=
  let v := invKreweras (simionSchmidt w)
  (anchoredOne v, rightRecords (fun a b => a > b) v,
   ((positions w).filter fun i => entry w i == i + 2).length,
   rightRecords (fun a b => a < b) w)

/-- Multiplicities are the coefficients of the corresponding generating function. -/
def distribution {α : Type} (n : ℕ) (f : Word → α) : Multiset α :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).val.map fun π =>
    f (List.ofFn fun i => (π i).val + 1)

theorem main :
    (∀ n : ℕ, distribution n anchoredTwo =
      distribution n (fun w => anchoredOne (invKreweras (simionSchmidt w)))) ∧
    (∀ n : ℕ, 0 < n → distribution n leftStats = distribution n rightStats) := by
  sorry

end OMA.S_mo_290487
