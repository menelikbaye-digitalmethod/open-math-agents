import Mathlib

/-!
# Elliptic curve with rank at least 6

Source: https://mathoverflow.net/questions/472713
Credit: @zarnab222-dev

The source recalls from Mestre's paper: let k be a field of characteristic zero and p in k[X] a
unit (monic) polynomial of degree 6; then there exists a unique unit polynomial g in k[X], of
degree 2, such that the polynomial r = p - g^3 is of degree <= 3.
Stated here exactly so, for every field K of characteristic zero, with unit polynomial read as
monic and degree as natDegree: for monic p with natDegree p = 6 there is exactly one monic g with
natDegree g = 2 and natDegree (p - g^3) <= 3.
-/

namespace OMA.S_mo_472713

open Polynomial

theorem main : ∀ (K : Type) [Field K] [CharZero K] (p : K[X]), p.Monic → p.natDegree = 6 →
    ∃! g : K[X], g.Monic ∧ g.natDegree = 2 ∧ (p - g ^ 3).natDegree ≤ 3 := by
  sorry

end OMA.S_mo_472713
