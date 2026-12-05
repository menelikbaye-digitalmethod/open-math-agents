import Mathlib
/-! # A question on Castelnuovo-Mumford regularity
https://mathoverflow.net/questions/149734

A necessary special case of the proposed implication, on the projective line over ℚ.
We use the standard affine cover, with coordinates z and z⁻¹ and intersection
coordinate ring ℚ[z,z⁻¹]. The degree tuple `d` represents the split coherent sheaf
⊕ⱼ O(dⱼ). In the first frame, sections of its twist by t on the first and
second charts are Laurent polynomials with exponents ≥ 0 and ≤ dⱼ + t,
respectively. Morphisms are Laurent polynomial matrices preserving these chart
sections; the two affine restrictions test short exactness. On this affine
cover, coherent cohomology is computed by Čech cohomology, so H¹ vanishes
exactly when the chart sections span the overlap sections, and Hⁱ = 0 for i > 1.
Consequently `reg d m` is precisely m-regularity for this sheaf. -/
namespace OMA.S_mo_149734
abbrev L := LaurentPolynomial ℚ
abbrev Sec (r : ℕ) := Fin r → L
def localSec {r} (d : Fin r → ℤ) (t : ℤ) (v : Bool) (a : Sec r) :=
 ∀ j k, (if v then d j + t < k else k < 0) → (a j).coeff k = 0
def reg {r} (d : Fin r → ℤ) (m : ℤ) := ∀ a : Sec r, ∃ b c : Sec r,
 localSec d (m-1) false b ∧ localSec d (m-1) true c ∧ a = b + c
def SES {r s u} (d : Fin r → ℤ) (e : Fin s → ℤ) (f : Fin u → ℤ)
 (i : Sec r →ₗ[L] Sec s) (p : Sec s →ₗ[L] Sec u) := ∀ t v,
 (∀ a, localSec d t v a → localSec e t v (i a)) ∧
 (∀ b, localSec e t v b → localSec f t v (p b)) ∧ Function.Injective i ∧
 (∀ b, localSec e t v b → (p b = 0 ↔ ∃ a, localSec d t v a ∧ i a = b)) ∧
 (∀ c, localSec f t v c → ∃ b, localSec e t v b ∧ p b = c)
theorem main : ∀ {r s u} (d : Fin r → ℤ) (e : Fin s → ℤ) (f : Fin u → ℤ)
 (i : Sec r →ₗ[L] Sec s) (p : Sec s →ₗ[L] Sec u) (m : ℤ), SES d e f i p → reg f (m-1) → reg e m → reg d m := by sorry
end OMA.S_mo_149734
