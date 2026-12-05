import Mathlib

/-!
# MathOverflow 295932: A question on separable algebras

Source: https://mathoverflow.net/questions/295932
Credit: @YevhenDiachenko0

Let `A` be a finite dimensional algebra over a field `k`, and let `∑ i, u i ⊗ v i` in `A ⊗[k] A` be a
separability idempotent: `∑ i, (a * u i) ⊗ v i = ∑ i, u i ⊗ (v i * a)` for all `a`, and
`∑ i, u i * v i = 1` (such an element exists exactly when `A` is separable).  Then `∑ i, u i * x * v i`
lies in the centre `C` of `A` for every `x`.  With `T_C` the trace form of `C` over `k`, the question
asks whether `t(x) = T_C(∑ i, u i * x * v i)` is symmetric (`t(xy) = t(yx)`) and non-degenerate
(the form `(x, y) ↦ t(xy)` is non-degenerate, stated here as: `t(xy) = 0` for all `y` forces `x = 0`).

Conventions: the element of `A ⊗ A` is given as a finite sum of pure tensors indexed by `Fin n`
(every tensor has this shape); the question lets one choose any such element, so the statement
quantifies over all of them.  `t` gets the junk value `0` when the sum is not central, which never
happens under the hypotheses.
-/

namespace OMA.S_mo_295932

open scoped TensorProduct

open Classical in
/-- The linear form `t(x) = T_C(∑ i, u i * x * v i)`, where `C` is the centre of `A` and `T_C` is the
trace form of `C` over `k`.  (Junk value `0` if the sum is not central; under the hypotheses of `main`
it always is central.) -/
noncomputable def t (k A : Type) [Field k] [Ring A] [Algebra k A] (n : ℕ) (u v : Fin n → A) : A → k :=
  fun x =>
    if h : ∑ i, u i * x * v i ∈ Subalgebra.center k A then
      Algebra.trace k (Subalgebra.center k A) ⟨∑ i, u i * x * v i, h⟩ else 0

theorem main : ∀ (k A : Type) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (n : ℕ) (u v : Fin n → A),
    (∀ a : A, ∑ i, (a * u i) ⊗ₜ[k] v i = ∑ i, u i ⊗ₜ[k] (v i * a)) →
    ∑ i, u i * v i = 1 →
    (∀ x y : A, t k A n u v (x * y) = t k A n u v (y * x)) ∧
    (∀ x : A, (∀ y : A, t k A n u v (x * y) = 0) → x = 0) := by
  sorry

end OMA.S_mo_295932
