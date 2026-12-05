import Mathlib

/-!
# Approximate partials and approximate differentiability

Source: https://mathoverflow.net/questions/506535
Credit: @bry789123-star

The post starts from a standard theorem, which is what is stated here: let `f` be a function from
an open set `U` in `ℝ^n` to `ℝ^m` and `a ∈ U`; if the first-order partials of `f` exist on `U`
and are continuous at `a`, then `f` is differentiable at `a`.
The post's own question (the analogue for approximate partials and approximate differentiability)
is not what is stated.
-/

namespace OMA.S_mo_506535

theorem main : ∀ (n m : ℕ) (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin m → ℝ))
    (a : Fin n → ℝ), IsOpen U → a ∈ U →
    (∀ x ∈ U, ∀ i : Fin n,
      DifferentiableAt ℝ (fun t : ℝ => f (Function.update x i t)) (x i)) →
    (∀ i : Fin n,
      ContinuousAt (fun x : Fin n → ℝ => deriv (fun t : ℝ => f (Function.update x i t)) (x i)) a) →
    DifferentiableAt ℝ f a := by
  sorry

end OMA.S_mo_506535
