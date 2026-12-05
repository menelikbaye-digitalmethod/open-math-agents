import Mathlib

/-!
# Maximum order of chordal rings with even diameter

Sources: OEIS A371396 and Conjecture 1 in Reyes, Dalfó and Fiol (2024),
https://doi.org/10.3390/sym16091135.

Write the vertex labels on the two bipartition sides as 2i and 2i+1,
giving each vertex residue label -i modulo m. An odd chord parameter c
in the OEIS convention then gives steps 0, 1, and (1+c)/2 from the even
side to the odd side. Every integer d occurs as (1+c)/2. The graph has
2m vertices, and its extended diameter agrees with its usual diameter.
-/

namespace OMA.S_oeis_a371396

abbrev RingVertex (m : ℕ) := Bool × ZMod m

def step (m : ℕ) (d : ℤ) (i : Fin 3) : ZMod m :=
  if i = 0 then 1 else if i = 1 then d else 0

def RingGraph (m : ℕ) (d : ℤ) : SimpleGraph (RingVertex m) where
  Adj u v := match u.1, v.1 with
    | false, true => ∃ i, v.2 = u.2 + step m d i
    | true, false => ∃ i, u.2 = v.2 + step m d i
    | _, _ => False
  symm := ⟨by rintro ⟨b,x⟩ ⟨c,y⟩ h; cases b <;> cases c <;> exact h⟩
  loopless := ⟨by rintro ⟨b,x⟩; cases b <;> exact id⟩

def ordersAtDiameter (k : ℕ) : Set ℕ :=
  {n | ∃ (m : ℕ) (d : ℤ), 0 < m ∧ n = 2*m ∧ (RingGraph m d).ediam = (k : ℕ∞)}

def Claim : Prop :=
  ∀ r : ℕ, 2 ≤ r → IsGreatest (ordersAtDiameter (2*r)) (6*r^2-2*r)

theorem main : Claim := by
  sorry

end OMA.S_oeis_a371396
