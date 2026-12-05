import Mathlib

/-!
# Can algebraic functions be identified with actual functions?

Source: https://mathoverflow.net/questions/496984
Credit: @yhay81

The question asks whether finitely many algebraic functions over `ℂ(X₁, …, Xₙ)` can be
realised as holomorphic functions on a dense open subset `U ⊆ ℂⁿ`. It notes that this works
with a nonempty Zariski open `U` for rational functions, "but we cannot hope for that in
general, e.g., `√X` cannot be defined on a nonempty Zariski open (aka cofinite) subset
of `ℂ`."

That claim is stated here: there is no finite set `F ⊆ ℂ` and no function `g` that is
holomorphic on the cofinite set `ℂ \ F` with `g(z)² = z` for every `z ∉ F`.

Not stated here: the main question about dense open sets in `ℂⁿ` (answered yes in a comment
by an argument through the Nullstellensatz and branched coverings).
-/

namespace OMA.S_mo_496984

theorem main :
    ¬ ∃ (F : Finset ℂ) (g : ℂ → ℂ),
        DifferentiableOn ℂ g (↑F)ᶜ ∧ ∀ z : ℂ, z ∉ F → g z ^ 2 = z := by
  sorry

end OMA.S_mo_496984
