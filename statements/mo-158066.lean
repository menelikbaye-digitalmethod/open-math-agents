import Mathlib

/-!
# MathOverflow 158066: A curious class in the Hochschild cohomology of graded algebras

Source: https://mathoverflow.net/questions/158066
Credit: @YevhenDiachenko0

For a `ℤ`-graded algebra `A` (here over a field `k` of characteristic zero, graded by
`𝒜 : ℤ → Submodule k A` with Mathlib's `GradedAlgebra`), the post considers the `(1,0)`-cochain
`δ(x) = |x| · x` (extended linearly) and claims: `δ` is a Hochschild cocycle (a derivation);
for every `p`-cochain `y` of internal degree `q` the Gerstenhaber bracket
`[δ, y] = δ ∘ y - ∑ᵢ y(…, δ aᵢ, …)` (no Koszul signs, as `δ` has arity 1 and degree 0) equals
`q · y` already at the cochain level; and the class `{δ} ∈ HH^{1,0}(A)` is non-trivial, as a
phenomenon of the graded setting (in the ungraded case `δ = 0`, so we assume `δ ≠ 0`).
A class in `HH^{1,0}` is trivial iff the cochain is `x ↦ a x - x a` for some `a` of degree `0`.
The post asks whether there is any mistake; `main` is the conjunction of the three claims.
-/

namespace OMA.S_mo_158066

/-- The cochain `δ(x) = |x| · x` on a `ℤ`-graded `k`-algebra, extended linearly:
`δ = ∑ᵢ i · (projection onto 𝒜 i)`. -/
noncomputable def eulerDer {k A : Type} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] : A →ₗ[k] A :=
  (DirectSum.toModule k ℤ A (fun i => (i : k) • (𝒜 i).subtype)).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem main : ∀ (k : Type) [Field k] [CharZero k] (A : Type) [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜],
    -- `δ` is a Hochschild 1-cocycle (a derivation)
    (∀ x y : A, eulerDer 𝒜 (x * y) = eulerDer 𝒜 x * y + x * eulerDer 𝒜 y) ∧
    -- `[δ, y] = q • y` at the cochain level for every `p`-cochain `y` of internal degree `q`
    (∀ (p : ℕ) (q : ℤ) (y : MultilinearMap k (fun _ : Fin p => A) A),
      (∀ (d : Fin p → ℤ) (a : Fin p → A), (∀ i, a i ∈ 𝒜 (d i)) → y a ∈ 𝒜 (∑ i, d i + q)) →
      ∀ a : Fin p → A,
        eulerDer 𝒜 (y a) - ∑ i, y (Function.update a i (eulerDer 𝒜 (a i))) = (q : k) • y a) ∧
    -- the class of `δ` in `HH^{1,0}(A)` is non-trivial whenever `δ ≠ 0`
    (eulerDer 𝒜 ≠ 0 → ¬ ∃ a ∈ 𝒜 0, ∀ x, eulerDer 𝒜 x = a * x - x * a) := by
  sorry

end OMA.S_mo_158066
