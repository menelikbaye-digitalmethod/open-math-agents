import Mathlib

/-!
# Six abacus types for self-conjugate 7-core partitions

Kathrin Bringmann, Ben Kane, and Joshua Males, *On t-core and self-conjugate
(2t−1)-core partitions in arithmetic progressions*, Proposition 4.7.
https://arxiv.org/abs/2005.07020

Each packed abacus is specified by its seven runner counts from Table 1.
The doubled partition size is twice the sum of the bead positions minus
`s * (s - 1)`, where `s` is the number of beads. The proposition gives
a sum-of-three-squares test for each of the six packed abacus types.
-/

namespace OMA.S_arxiv_2005_07020

def twiceSize (m : Fin 7 → ℤ) : ℤ :=
  let s := ∑ j, m j
  (∑ j : Fin 7, (7 * m j * (m j - 1) + 2 * (j.val : ℤ) * m j)) - s * (s - 1)

def runners (a b r : ℤ) (k : Fin 6) : Fin 7 → ℤ :=
  (![![(0 : ℤ), a, b, r, 2*r-b, 2*r-a, 2*r],
      ![0, 2*r+1, a, b, r, 2*r-b, 2*r-a],
      ![0, a, 2*r+1-a, 2*r+1, b, r, 2*r-b],
      ![0, a, b, 2*r+1-b, 2*r+1-a, 2*r+1, r],
      ![0, r+1, 2*r+2, a, b, 2*r+1-b, 2*r+1-a],
      ![0, a, r+1, 2*r+2-a, 2*r+2, b, 2*r+1-b]] : Fin 6 → Fin 7 → ℤ) k

def squares (a b r : ℤ) : Fin 6 → ℤ :=
  ![(7*r+3)^2 + (7*r+2-7*a)^2 + (7*r+1-7*b)^2,
    (7*r+4)^2 + (7*r+2-7*a)^2 + (7*r+1-7*b)^2,
    (7*r+5)^2 + (7*r+4-7*a)^2 + (7*r+1-7*b)^2,
    (7*r+6)^2 + (7*r+5-7*a)^2 + (7*r+4-7*b)^2,
    (7*r+8)^2 + (7*r+5-7*a)^2 + (7*r+4-7*b)^2,
    (7*r+9)^2 + (7*r+8-7*a)^2 + (7*r+4-7*b)^2]

theorem main : ∀ (n a b r : ℕ) (k : Fin 6),
    (∀ j, 0 ≤ runners a b r k j) →
    (twiceSize (runners a b r k) = 2 * (n : ℤ) ↔
      7 * (n : ℤ) + 14 = squares a b r k) := by
  sorry

end OMA.S_arxiv_2005_07020
