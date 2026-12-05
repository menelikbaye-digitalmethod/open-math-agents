import Mathlib

/-! # A problem on Kazhdan–Lusztig theorem
https://mathoverflow.net/questions/414436

Work in the fraction field of the character ring (or any field model).
`s` is the simple reflection, `a` the root character and `x` a weight character.
The inverse-character convention substitutes `x⁻¹` for `x` and `a` for `a⁻¹`
in the multiplication operator on the right-hand side of Bernstein's relation.
-/
namespace OMA.S_mo_414436

def hecke {K : Type*} [Field K] (s : K ≃+* K) (a q f : K) : K :=
  (f - s f) / (a - 1) - q * ((f - a * s f) / (a - 1))

theorem main : ∀ {K : Type*} [Field K] (s : K ≃+* K) (a q x : K),
    a ≠ 0 → a ≠ 1 → s a = a⁻¹ → s q = q → x ≠ 0 →
    (∀ f : K, hecke s a q (x⁻¹ * f) = (s x)⁻¹ * hecke s a q f +
      (q - 1) * ((x⁻¹ - (s x)⁻¹) / (1 - a)) * f) ∧
    (q ≠ 1 → s x ≠ x → a ≠ -1 → ¬ ∀ f : K,
      hecke s a q (x * f) = s x * hecke s a q f +
        (q - 1) * ((x - s x) / (1 - a⁻¹)) * f) := by sorry

end OMA.S_mo_414436
