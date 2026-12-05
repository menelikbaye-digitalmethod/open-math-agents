import Mathlib
/-! # Can the intermediate Chern classes be expressed as Euler classes?
https://mathoverflow.net/questions/349741

Cohomological obstruction formulation: use the mod-two cohomology rings of
BU(2) and BU(n), indexed starting at c₁. The operators represent Sq²; the
only values required are the Wu formula Sq² c₂ = c₁ c₂ + c₃ (c₃=0
in rank two). A classifying map of a two-plane bundle with Euler class c₂
would induce the indicated pullback, commuting with Sq² by naturality.
-/
namespace OMA.S_mo_349741
abbrev H (n : ℕ) := MvPolynomial (Fin n) (ZMod 2)
open MvPolynomial
theorem main : ∀ (n : ℕ) (hn : 3 ≤ n),
  let a : H 2 := X 0
  let b : H 2 := X 1
  let x : H n := X ⟨0, by omega⟩
  let y : H n := X ⟨1, by omega⟩
  let z : H n := X ⟨2, by omega⟩
  ∀ (S : H 2 → H 2) (T : H n → H n), S b = a*b → T y = x*y+z →
  ¬ ∃ f : H 2 →+* H n, f b = y ∧ ∀ p, f (S p) = T (f p) := by sorry
end OMA.S_mo_349741
