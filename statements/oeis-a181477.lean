import Mathlib.Init

/-!
# A181477. Distinct monomials of Schur polynomials in five variables

Source: https://oeis.org/A181477. Credit: @darad124.

Use the standard tableau definition of a Schur polynomial. Collect equal
monomials within each shape, then add the support sizes over shapes.
Zero-padding a partition leaves its array of cells unchanged.
-/

namespace OMA.S_oeis_a181477

/-- Coefficient of degree d in the product of (1 - x^w)⁻¹ over the weights. -/
def coeff : List Nat → Nat → Nat
  | [], d => if d = 0 then 1 else 0
  | w :: ws, d => ((List.range (d / w + 1)).map fun j => coeff ws (d - j*w)).sum

def a (d : Nat) := coeff (List.replicate 5 1 ++ List.replicate 10 2) d

/-- Nonincreasing positive row lengths of total n, bounded by cap. -/
def shapes : Nat → Nat → Nat → List (List Nat)
  | 0, _, n => if n = 0 then [[]] else []
  | h+1, cap, n =>
    if n = 0 then [[]] else
      (List.range (min cap n)).flatMap fun j =>
        (shapes h (j+1) (n-(j+1))).map ((j+1) :: ·)

/-- Weakly increasing words of given length with letters from lo through 5. -/
def rowWords : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | r+1, lo => ((List.range (6-lo)).flatMap fun j =>
      (rowWords r (lo+j)).map ((lo+j) :: ·))

/-- Join weakly increasing rows, requiring strict increase down every column. -/
def tableaux : List Nat → List (List (List Nat))
  | [] => [[]]
  | r :: rs => (rowWords r 1).flatMap fun row =>
      ((tableaux rs).filter fun lower =>
        (row.zip (lower.headD [])).all fun (x,y) => x < y).map (row :: ·)

def supportSize (shape : List Nat) : Nat :=
  ((tableaux shape).map fun t =>
    (List.range 5).map fun i => t.flatten.count (i+1)).eraseDups.length

def monomials (n : Nat) := ((shapes 5 n n).map supportSize).sum

theorem main : ∀ n : Nat, 0 < n → a (n-1) = monomials n := by
  sorry

end OMA.S_oeis_a181477
