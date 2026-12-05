import Mathlib
/-! # Question about Clifford volume element
https://mathoverflow.net/questions/420964

Pointwise orthonormal-frame formula. The inputs `d i` are the values of the
covariant derivatives; the induced connection on forms preserves form degree.
-/
namespace OMA.S_mo_420964
open CliffordAlgebra
abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Forms (m : ℕ) := ExteriorAlgebra ℝ (V m)
abbrev grades (m : ℕ) := evenOdd (0 : QuadraticForm ℝ (V m))
theorem main : ∀ (m : ℕ), 0 < m → ∀ (Q : QuadraticForm ℝ (V m)), (∀ v, Q v = -(‖v‖ ^ 2)) → ∀ (e : OrthonormalBasis (Fin m) ℝ (V m))
    (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℝ (Forms m)),
    (∀ (i : Fin m) (p : ZMod 2) (x : Forms m), x ∈ grades m p →
      ρ (ι Q (e i)) x ∈ grades m (1 + p)) →
    let g := fun i => ι Q (e i)
    let l := List.finRange m
    let w := (l.map g).prod
    let W := (l.map (fun i => ρ (g i))).prod
    ρ w = W ∧ (∀ i, w * g i ∈ evenOdd Q ((m : ZMod 2) + 1)) ∧
    (Odd m → ∀ i, w * g i ∈ even Q) ∧
    (∀ (d : Fin m → Forms m), (∀ i, d i ∈ grades m 0) →
      (∑ i, W (ρ (g i) (d i))) ∈ grades m ((m : ZMod 2) + 1)) := by sorry
end OMA.S_mo_420964
