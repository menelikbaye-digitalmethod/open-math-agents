import Mathlib

/-! # Convolution product of affine flag variety
https://mathoverflow.net/questions/82949

We test the proposed descent equation on the two skyscraper perverse sheaves at
the base flag. On loop-group representatives the support of their external
product pulls back to `base g ∧ base x`. The predicate `base` means membership
in the standard Iwahori (an integral loop upper triangular at zero).
`Twisted` presents the points of the proposed contracted product: the second
representative is taken modulo right Iwahori, and integral loops are balanced
between the two factors. Existence of the descended support asserted below is
a necessary condition even to define the proposed convolution.
-/
namespace OMA.S_mo_82949
open Matrix
abbrev O := PowerSeries ℂ
abbrev K := LaurentSeries ℂ
abbrev GO := GL (Fin 2) O
abbrev GK := GL (Fin 2) K
noncomputable def inc : GO →* GK := GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ ℂ)
def base (g : GK) : Prop := ∃ a : GO, inc a = g ∧ PowerSeries.constantCoeff (a.val 1 0) = 0
inductive Rel : GK × GK → GK × GK → Prop
| flag (g x i : GK) (hi : base i) : Rel (g,x*i) (g,x)
| balance (g x : GK) (h : GO) : Rel (g*inc h,x) (g,inc h*x)
abbrev Twisted := Quot Rel
theorem main : ∃ S : Set Twisted, ∀ g x : GK, Quot.mk Rel (g,x) ∈ S ↔ base g ∧ base x := by sorry
end OMA.S_mo_82949
