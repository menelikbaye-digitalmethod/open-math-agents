import Mathlib

/-! # Degree of Chern class of logarithmic differentials
https://mathoverflow.net/questions/196106 -/

namespace OMA.S_mo_196106
open Polynomial

/-- In the affine coordinate `z`, the coefficient of the proposed form relative to
`dz` is `P'/P`. A logarithmic frame at a marked point `a` is `dz/(z-a)`;
at infinity, in coordinate `t=1/z`, it is `dt/t`. We describe the section
and its divisor using these local frames. The complement has Euler
characteristic `1 - s.card`, as in the question. -/
theorem main : ∀ (s : Finset ℂ), s.Nonempty →
    let P : ℂ[X] := ∏ a ∈ s, (X - C a)
    let N := derivative P
    (∀ z : ℂ, z ∉ s → N.eval z / P.eval z = ∑ a ∈ s, 1 / (z - a)) ∧
    (∀ a ∈ s, ∃ Q : ℂ[X], P = (X - C a) * Q ∧
      Q.eval a ≠ 0 ∧ N.eval a / Q.eval a = 1) ∧
    (∃ A B : ℂ[X], B.eval 0 = 1 ∧ A.eval 0 = -(s.card : ℂ) ∧
      ∀ t : ℂ, t ≠ 0 → t⁻¹ ∉ s →
        A.eval t / B.eval t = -t⁻¹ * (N.eval t⁻¹ / P.eval t⁻¹)) ∧
    N = C (s.card : ℂ) * (N.roots.map (fun a => X - C a)).prod ∧
    (∀ z : ℂ, N.rootMultiplicity z = N.roots.count z) ∧
    (N.roots.card : ℤ) = -(1 - (s.card : ℤ)) := by
  sorry

end OMA.S_mo_196106
