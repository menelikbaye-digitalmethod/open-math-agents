import Mathlib

/-! # Problem 1.8 from Kirby's list
Source: https://mathoverflow.net/questions/465848

This is the conjecture as displayed in the question: the appended letter
is positive regardless of the sign of the last letter.
-/
namespace OMA.S_mo_465848

/-- Artin relators, with the indices of the standard generators starting at zero. -/
def rels (n : ℕ) : Set (FreeGroup (Fin (n-1))) :=
  {r | (∃ i j : Fin (n-1), i.val + 1 < j.val ∧
    r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹) ∨
    (∃ i j : Fin (n-1), j.val = i.val + 1 ∧
    r = (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)}

abbrev Braid (n : ℕ) := PresentedGroup (rels n)

def gen (n : ℕ) (i : Fin (n-1)) : Braid n := PresentedGroup.of i

/-- Evaluation of a signed word; `true` denotes a positive crossing. -/
def value {n : ℕ} (w : List (Fin (n-1) × Bool)) : Braid n :=
  (w.map fun a => if a.2 then gen n a.1 else (gen n a.1)⁻¹).prod

def Minimal {n : ℕ} (w : List (Fin (n-1) × Bool)) : Prop :=
  ∀ v : List (Fin (n-1) × Bool), value v = value w → w.length ≤ v.length

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (u : List (Fin (n-1) × Bool))
  (i : Fin (n-1)) (ε : Bool), Minimal (u ++ [(i, ε)]) →
  Minimal ((u ++ [(i, ε)]) ++ [(i, true)]) := by sorry

end OMA.S_mo_465848
