import Mathlib

/-!
# The uniform “probability” on $\mathbf{N}$: What occurs beyond logarithmic density?

Source: https://mathoverflow.net/questions/379228
Credit: @bry789123-star

The post states that any positive linear form on C_b(Z) (real bounded functions on Z) which is
invariant by translation and maps the constant function 1 to 1 must give the set of even
integers “probability” 1/2 and every finite set “probability” 0 (value of the form on the
indicator function). Both of these stated facts are formalised here. The post's actual question,
about how far canonical notions of density on N can be extended, is not what is stated.
-/

namespace OMA.S_mo_379228

theorem main : ∀ L : BoundedContinuousFunction ℤ ℝ →ₗ[ℝ] ℝ,
    (∀ f : BoundedContinuousFunction ℤ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ L f) →
    (∀ (f g : BoundedContinuousFunction ℤ ℝ) (k : ℤ), (∀ x, g x = f (x + k)) → L g = L f) →
    L 1 = 1 →
    (∀ e : BoundedContinuousFunction ℤ ℝ, (∀ x, e x = if Even x then 1 else 0) → L e = 1 / 2) ∧
    (∀ (S : Finset ℤ) (e : BoundedContinuousFunction ℤ ℝ), (∀ x, e x = if x ∈ S then 1 else 0) → L e = 0) := by
  sorry

end OMA.S_mo_379228
