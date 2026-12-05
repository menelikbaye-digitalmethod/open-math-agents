import Mathlib

/-! # Three table-seating diagonal formulas, OEIS A326411

Witold Tatkiewicz's entry counts preserved neighboring pairs around a round
table. Rotation and reflection identify equivalent arrangements.
This file tests the polynomials with the variable n as printed in the entry.
Source: https://oeis.org/A326411
-/

namespace OMA.S_oeis_a326411

/-- The n seats are numbered cyclically. Keeping the original pair {a,b}
means that a and b were consecutive in this cyclic order. -/
def oldPair (n a b : Nat) : Bool :=
  decide ((a+1)%n=b ∨ (b+1)%n=a)

def shared (n : Nat) (p : List Nat) : Nat :=
  (((0::p).zip (p++[0])).countP (fun ab => oldPair n ab.1 ab.2))

/-- Anchor guest 0 to remove rotations. Of the two possible traversals,
keep the one with the smaller of 0's two neighbors first. -/
def table (n k : Nat) : Nat :=
  if n<3 then if k=n then 1 else 0 else
    (((List.range (n-1)).map (·+1)).permutations'.filter fun p =>
      decide (p.headD 0 < p.getLastD 0) && decide (shared n p=k)).length

def fourth (n : ℚ) := 25/24*n^4+23/12*n^3-169/24*n^2+85/12*n-3
def fifth (n : ℚ) := 26/15*n^5+25/6*n^4-83/6*n^3+221/6*n^2-299/10*n+13
def sixth (n : ℚ) := 707/240*n^6+2037/240*n^5-413/16*n^4+2233/16*n^3-
  2777/15*n^2+3739/20*n-57

theorem main : (∀ n : Nat, 5<n → (table n (n-4):ℚ)=fourth n) ∧
    (∀ n : Nat, 5<n → (table n (n-5):ℚ)=fifth n) ∧
    (∀ n : Nat, 6<n → (table n (n-6):ℚ)=sixth n) := by
  sorry

end OMA.S_oeis_a326411
