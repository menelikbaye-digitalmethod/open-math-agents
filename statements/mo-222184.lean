import Mathlib

/-! # Solving Fredholm Integral Equations of the first kind
https://mathoverflow.net/questions/222184

The nonconstant symmetric difference kernel cos has explicit eigenfunctions and eigenvalues on every finite interval. -/
namespace OMA.S_mo_222184
 theorem main : ∀ a b : ℝ, a < b →
    let m := (a+b)/2
    let C := fun u : ℝ => Real.cos (u-m)
    let S := fun u : ℝ => Real.sin (u-m)
    let p := ((b-a) + Real.sin (b-a))/2
    let q := ((b-a) - Real.sin (b-a))/2
    let T := fun (g : ℝ → ℝ) (u : ℝ) => ∫ v in a..b, Real.cos (u-v) * g v
    0 < p ∧ 0 < q ∧
    (∀ u, T C u = p * C u) ∧ (∀ u, T S u = q * S u) ∧
    (∀ g, Continuous g → ∀ u, T g u = C u * (∫ v in a..b, C v * g v) + S u * (∫ v in a..b, S v * g v)) ∧
    (∀ g, Continuous g → ((∀ u, T g u = 0) ↔ (∫ v in a..b, C v * g v) = 0 ∧ (∫ v in a..b, S v * g v) = 0)) ∧
    (∀ l, l ≠ 0 → ((∃ g, Continuous g ∧ g ≠ 0 ∧ ∀ u, T g u = l * g u) ↔ l = p ∨ l = q)) := by sorry
end OMA.S_mo_222184
