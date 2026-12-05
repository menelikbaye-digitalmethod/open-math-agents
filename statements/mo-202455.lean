import Mathlib
/-! # Does integral closure commute with pushforward?
https://mathoverflow.net/questions/202455

Affine chart presentation of the blowup of the plane at the origin. On the
x-chart take an ideal J which is the unit ideal after inverting v=y/x,
and on the y-chart take the unit ideal. These glue, and membership in the
direct image on the affine base is exactly contraction from the x-chart.
-/
namespace OMA.S_mo_202455
open Polynomial
abbrev R := Polynomial (Polynomial ℚ)
/-- Base variables x (inner), y (outer); chart variables v (inner), u (outer). -/
noncomputable def pull : R →+* R := eval₂RingHom (eval₂RingHom (C.comp C) X) (X * C X)
/-- Monic dependence equation with the coefficient of degree i in I^(n-i). -/
def dep (I : Ideal R) (z : R) : Prop := ∃ n : ℕ, 0 < n ∧ ∃ a : ℕ → R,
  (∀ i < n, a i ∈ I ^ (n-i)) ∧ z^n + ∑ i ∈ Finset.range n, a i * z^i = 0

theorem main : ∀ J : Ideal R, (∃ k : ℕ, (C X : R)^k ∈ J) → ∀ z : R,
  dep J (pull z) ↔ dep (J.comap pull) z := by sorry
end OMA.S_mo_202455
