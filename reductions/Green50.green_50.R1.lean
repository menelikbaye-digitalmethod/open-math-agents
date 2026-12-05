import FormalConjectures.GreensOpenProblems.«50»

/-!
# Green's problem 50: an integer core

`green_50` bounds the dimension of a coset in `10A` below by `n - C log₂(1/α)`, with a real
constant `C` and the density `α = |A| / 2^n`. In the integer core `H2` the constant is a positive
natural number and the bound is `2^n |A|^C ≤ 2^(d + C n)` for the dimension `d`, which is
`n - C (n - log₂|A|) ≤ d` after taking `log₂`. `H1` is the bridge: taking `log₂` of the integer
inequality and using `log₂(1/α) = n - log₂|A|` gives the real bound.
-/

-- Credit: @dogaozden

namespace OMA.R_Green50_green_50_R1

open scoped Pointwise

/-- Integer core: a positive integer constant `C` such that every nonempty `A ⊆ 𝔽₂ⁿ` has a coset
`v + W ⊆ 10A` with `2^n |A|^C ≤ 2^(dim W + C n)`. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ∀ A : Finset (𝔽₂ n), A.Nonempty →
    ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n),
      v +ᵥ (W : Set (𝔽₂ n)) ⊆ ↑(10 • A) ∧
      2 ^ n * A.card ^ C ≤ 2 ^ (Module.finrank (ZMod 2) W + C * n)

/-- Bridge: the integer core implies Problem 50 as stated. -/
def H1 : Prop :=
  (∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ∀ A : Finset (𝔽₂ n), A.Nonempty →
    ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n),
      v +ᵥ (W : Set (𝔽₂ n)) ⊆ ↑(10 • A) ∧
      2 ^ n * A.card ^ C ≤ 2 ^ (Module.finrank (ZMod 2) W + C * n)) →
    ∃ C > (0 : ℝ), ∀ n : ℕ, ∀ A : Finset (𝔽₂ n),
    A.Nonempty →
    let α : ℝ := A.dens
    ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n),
      v +ᵥ (W : Set (𝔽₂ n)) ⊆ ↑(10 • A) ∧
      (n : ℝ) - C * Real.logb 2 (1 / α) ≤ Module.finrank (ZMod 2) W

theorem main : H1 → H2 → type_of% @Green50.green_50 := fun h1 h2 => h1 h2

end OMA.R_Green50_green_50_R1
