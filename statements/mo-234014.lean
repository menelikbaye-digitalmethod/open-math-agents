import Mathlib

namespace OMA.S_mo_234014

/-- The Artin presentation uses one generator for each adjacent pair of strands.
We choose right twists as the positive generators, so a positive exponent counts
the consecutive right twists in MathOverflow question 234014. -/
def braidRelations (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | ∃ i j : Fin (n - 1),
    let a := FreeGroup.of i
    let b := FreeGroup.of j
    (i.val + 2 ≤ j.val ∧ r = (a * b) * (b * a)⁻¹) ∨
    (i.val + 1 = j.val ∧ r = (a * b * a) * (b * a * b)⁻¹)}

abbrev Braid (n : ℕ) := PresentedGroup (braidRelations n)

abbrev Word (n : ℕ) := List (Fin (n - 1) × Bool)

def evalWord {n : ℕ} : Word n → Braid n
  | [] => 1
  | (i, positive) :: rest =>
    (if positive then PresentedGroup.of i else (PresentedGroup.of i)⁻¹) * evalWord rest

/-- A reduced word has minimum length among all words for the same braid. -/
def IsReducedFor {n : ℕ} (v : Word n) (b : Braid n) : Prop :=
  evalWord v = b ∧ ∀ t : Word n, evalWord t = b → v.length ≤ t.length

/-- The longest block of consecutive copies of one positive generator has length
zero when there are no positive letters. -/
def longestRun {n : ℕ} : Word n → ℕ
  | [] => 0
  | x :: xs =>
    max (if x.2 then 1 + (xs.takeWhile (· == x)).length else 0) (longestRun xs)

noncomputable def RT {n : ℕ} (b : Braid n) : ℕ :=
  sSup {k | ∃ v : Word n, IsReducedFor v b ∧ longestRun v = k}

/-- Question 1 asks whether the maximum positive exponent over the reduced words
of a braid is subadditive under braid multiplication. -/
theorem main : ∀ (n : ℕ) (u w : Braid n), RT (u * w) ≤ RT u + RT w := by
  sorry

end OMA.S_mo_234014
