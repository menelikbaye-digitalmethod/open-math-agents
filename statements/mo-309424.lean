import Mathlib

/-! # Geometric meaning of the chi-square “measure of association”
Source: https://mathoverflow.net/questions/309424 -/

namespace OMA.S_mo_309424
open scoped BigOperators Classical

theorem main : ∀ {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (ht : ∑ j, ∑ i, p i j = 1),
    let r : I → ℝ := fun i => ∑ j, p i j
    let c : J → ℝ := fun j => ∑ i, p i j
    let q : I × J → ℝ := fun a => r a.1 * c a.2
    let S := {a : I × J // 0 < q a}
    let chi : ℝ := ∑ a : S, (p a.val.1 a.val.2 - q a.val)^2 / q a.val
    let embed : (S → ℝ) → EuclideanSpace ℝ S :=
      fun f => WithLp.toLp 2 (fun a => Real.sqrt (q a.val) * f a)
    chi = dist (embed (fun a => p a.val.1 a.val.2 / q a.val)) (embed (fun _ => 1)) ^ 2 ∧
    (chi = 0 ↔ ∀ i j, p i j = r i * c j) ∧
    (chi = 0 ↔ ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧
      ∀ i j, p i j = c j * v i) ∧
    (∀ l u : ℝ, 0 < l → 0 < u → (∀ a : S, l ≤ q a.val ∧ q a.val ≤ u) →
      (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2) / u ≤ chi ∧
      chi ≤ (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2) / l) := by sorry

end OMA.S_mo_309424
