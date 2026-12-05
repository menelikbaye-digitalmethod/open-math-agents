import Mathlib

/-!
# Semi-planar partition monoid, Question 2

Source: https://mathoverflow.net/questions/125751
Credit: @harryxo

Question 2 asks which subsets of conditions (A)–(E) determine a monoid under
diagram composition. The update says every nonempty proper subset fails to
give a monoid, even among perfect matchings. The statement asserts the failure
of closure for some row size for each such subset, using perfect matchings.

Formalization notes
* The upper and lower rows use vertices `0, …, k - 1` and `k, …, 2*k - 1`.
  A matching is a list giving the partner of each vertex, with a fixed-point-free
  involution as its partner function.
* Composition stacks the first matching above the second, identifies their
  middle rows, and follows edges from each exterior vertex to its partner.
  The path has at most `k` middle vertices, since a path from the exterior
  cannot enter a cycle in the stacked matching. Closed middle components have
  no exterior vertex and do not contribute to the partition.
* `Holds` indexes (A)–(E) by `0, …, 4`. Two distinct edges in a perfect matching
  cannot have all four endpoints equivalent. Thus each condition forbids its
  specified configuration of two distinct edges.
-/

namespace OMA.S_mo_125751

def partner (k : ℕ) (d : List ℕ) (a : ℕ) : ℕ := d[a]?.getD (2 * k)

def IsMatching (k : ℕ) (d : List ℕ) : Bool :=
  decide (d.length = 2 * k ∧ ∀ a : Fin (2 * k),
    partner k d a < 2 * k ∧ partner k d a ≠ a ∧ partner k d (partner k d a) = a)

def follow (k : ℕ) (upper lower : List ℕ) : ℕ → Bool → ℕ → ℕ
  | 0, _, _ => 2 * k
  | fuel + 1, true, a =>
      let b := partner k upper a
      if b < k then b else follow k upper lower fuel false (b - k)
  | fuel + 1, false, a =>
      let b := partner k lower a
      if k ≤ b then b else follow k upper lower fuel true (k + b)

def compose (k : ℕ) (upper lower : List ℕ) : List ℕ :=
  (List.range (2 * k)).map fun a => follow k upper lower (k + 1) (decide (a < k)) a

def Holds (k : ℕ) (d : List ℕ) (condition : Fin 5) : Bool :=
  match condition.val with
  | 0 => decide (∀ a b c : Fin k, a < b → b < c → partner k d a = c →
      partner k d b < k → (a : ℕ) < partner k d b ∧ partner k d b < c)
  | 1 => decide (∀ a b c : Fin k, a < b → b < c → partner k d (k + a) = k + c →
      k ≤ partner k d (k + b) → k + a < partner k d (k + b) ∧ partner k d (k + b) < k + c)
  | 2 => decide (∀ a b c : Fin k, a < b → b < c → partner k d a = c → partner k d b < k)
  | 3 => decide (∀ a b c : Fin k, a < b → b < c → partner k d (k + a) = k + c →
      k ≤ partner k d (k + b))
  | _ => decide (∀ a c : Fin k, a < c → k ≤ partner k d a → k ≤ partner k d c →
      partner k d a ≤ partner k d c)

theorem main : ∀ selected : Finset (Fin 5), selected.Nonempty → selected ≠ Finset.univ →
    ∃ (k : ℕ) (upper lower : List ℕ), IsMatching k upper = true ∧ IsMatching k lower = true ∧
      (∀ c ∈ selected, Holds k upper c = true ∧ Holds k lower c = true) ∧
      ∃ c ∈ selected, Holds k (compose k upper lower) c = false := by
  sorry

end OMA.S_mo_125751
