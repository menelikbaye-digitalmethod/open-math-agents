import Mathlib

/-! Barcucci, Del Lungo, Pergola and Pinzani's active-site succession rule
for S^5 counts permutations avoiding 321 and the barred pattern 7(1-bar)823456.
A state h denotes h+2 active sites. Its children have states
0,...,h-1, min(h,3), h+1, including multiplicities. The root of the
generating tree is the length-one permutation. Index zero is the empty permutation.
The OEIS inverse Motzkin transform substitutes x/(1+x+x²) without a prefactor:
the inverse substitution is xM(x), where M=1+xM+x²M². -/
namespace OMA.S_oeis_a152718
open Finset PowerSeries

def children {R : Type*} [AddCommMonoid R] (f : ℕ → R) (h : ℕ) : R :=
  (∑ i ∈ range h, f i) + f (min h 3) + f (h+1)

def descendants : ℕ → ℕ → ℚ
  | 0 => fun _ => 1
  | n+1 => children (descendants n)

def permCount : ℕ → ℚ
  | 0 => 1
  | n+1 => descendants n 0

def a : ℕ → ℚ
  | 0 | 1 | 2 | 3 => 1
  | 4 => 2
  | 5 => 4
  | n+6 => 2*a (n+5)-a (n+4)+2*a (n+3)-a (n+2)+a (n+1)

noncomputable def kernel : ℚ⟦X⟧ := X * (1+X+X^2)⁻¹
noncomputable def g : ℚ⟦X⟧ := PowerSeries.mk permCount
noncomputable def f : ℚ⟦X⟧ := PowerSeries.mk a

def Statement : Prop :=
  PowerSeries.subst kernel g = f ∧
    (-1+2*X-X^2+2*X^3-X^4+X^5)*(f-1) = X*(-1+X+X^3)

theorem main : Statement := by sorry
end OMA.S_oeis_a152718
