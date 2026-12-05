import Mathlib

/-! Source: https://mathoverflow.net/questions/106542 (the main question). -/

namespace OMA.S_mo_106542

open Finset

structure CrossInstance (X I J : Type) [DecidableEq X] (t : ℕ) where
  rows : I → Finset X
  cols : J → Finset X
  rowAntichain : ∀ i j, rows i ⊆ rows j → i = j
  colAntichain : ∀ i j, cols i ⊆ cols j → i = j
  rowWidth : ∀ i, (rows i).card ≤ t
  colWidth : ∀ j, (cols j).card ≤ t
  rowCover : ∀ x, ∃ i, x ∈ rows i
  colCover : ∀ x, ∃ j, x ∈ cols j
  cross : ∀ i j, ∃ x, x ∈ rows i ∧ x ∈ cols j

def count {X I : Type} [DecidableEq X] [Fintype I] (f : I → Finset X) (x : X) : ℕ :=
  (univ.filter fun i => x ∈ f i).card

/-- With fixed logarithmic width and polynomial family-size bounds, the maximum
popularity times the width tends to infinity as the width parameter grows. -/
theorem main : ∀ K D C : ℕ, ∃ T : ℕ, ∀ t ≥ T,
    ∀ (X I J : Type) [Fintype X] [DecidableEq X] [Fintype I] [Fintype J],
    2 ^ t ≤ Fintype.card X ^ K →
    Fintype.card I + Fintype.card J ≤ Fintype.card X ^ D →
    ∀ A : CrossInstance X I J t, ∃ x : X,
      C * Fintype.card I < t * count A.rows x ∨
      C * Fintype.card J < t * count A.cols x := by sorry

end OMA.S_mo_106542
