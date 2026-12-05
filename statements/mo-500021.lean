import Mathlib

/-!
# Differences of consecutive Ramsey numbers

Source: https://mathoverflow.net/questions/500021
Credit: @jarrettbranch

Let `R(s,t)` be the minimum `n` such that every red/blue colouring of the edges of `K_n` has a red
`K_s` or a blue `K_t`. The question: *Does it holds that R(a,t) - R(a-1,t) ≤ R(b+1,t) - R(b,t) for
3 ≤ a ≤ b ≤ t-1?*

Conventions:
* A colouring of `K_n` is a graph `G` on `Fin n` (the red edges); the blue edges form `Gᶜ`.
  `R s t` is the least `n` such that every `G` has an `s`-clique or `Gᶜ` has a `t`-clique.
* The differences are taken in `ℤ`.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_500021

/-- The Ramsey number `R(s,t)`. -/
noncomputable def R (s t : ℕ) : ℕ :=
  sInf {n | ∀ G : SimpleGraph (Fin n), ¬ G.CliqueFree s ∨ ¬ Gᶜ.CliqueFree t}

/-- The question of mo-500021, in the affirmative. -/
theorem main : ∀ a b t : ℕ, 3 ≤ a → a ≤ b → b + 1 ≤ t →
    (R a t : ℤ) - R (a - 1) t ≤ (R (b + 1) t : ℤ) - R b t := by
  sorry

end OMA.S_mo_500021
