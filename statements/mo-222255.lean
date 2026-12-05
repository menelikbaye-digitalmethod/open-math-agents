import Mathlib

/-!
# Characterizing (up to permutations) finite sequences of real numbers

Source: https://mathoverflow.net/questions/222255 (Fabio, 30 October 2015).

For a finite sequence `S = {x₁, …, x_N}` of real numbers and a function `f : ℝ → ℝ`, the
question considers `c(λ) = ∑ᵢ f(xᵢ - λ)` for `λ ∈ ℝ` and asks for the functions `f` for which `c`
determines `S` uniquely up to a permutation of its elements. It records the intuition that any
monotonic, non-constant `f` works, and asks whether that is true. `main` states that intuition:
for every length `N` and every monotone, non-constant `f`, two sequences `x, y` of length `N` with
the same function `c` agree up to a permutation.

Conventions: a sequence of length `N` is a map `Fin N → ℝ`; agreement up to a permutation means
`y = x ∘ σ` for some permutation `σ` of `Fin N`. Monotone means non-decreasing (`Monotone f`).
-/

namespace OMA.S_mo_222255

/-- `c(λ) = ∑ᵢ f(xᵢ - λ)`. -/
def c {N : ℕ} (f : ℝ → ℝ) (x : Fin N → ℝ) (t : ℝ) : ℝ := ∑ i, f (x i - t)

/-- Every monotone, non-constant `f` identifies finite sequences up to permutation. -/
theorem main :
    ∀ (N : ℕ) (f : ℝ → ℝ), Monotone f → (∃ a b, f a ≠ f b) →
      ∀ x y : Fin N → ℝ, c f x = c f y → ∃ σ : Equiv.Perm (Fin N), y = x ∘ σ := by
  sorry

end OMA.S_mo_222255
