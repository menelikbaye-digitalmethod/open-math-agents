import Mathlib

/-!
# Can the stupid salesman do better?

Source: https://mathoverflow.net/questions/116970
Credit: @jarrettbranch

The question: *Consider n points x_1,...,x_n on the unit circle S^1 ⊂ ℂ. Suppose these are ordered
such that Σ |x_i - x_{i+1}| (indices modulo n) is maximal for all possible permutation of indices
... Let c_i := |x_i - x_{i+1}| ... and σ a permutation such that c_{σ(1)} ≥ ... ≥ c_{σ(n)}. For an
arbitrary point z ∈ S^1 define d_i := |z - x_i| and let τ be a permutation such that
d_{τ(1)} ≥ ... ≥ d_{τ(n)}. The question is: Is there a choice for z such that for all i = 1...n the
inequalities d_{τ(i)} ≤ c_{σ(i)} hold?*

Conventions:
* There are `m + 1` points (covering every `n ≥ 1`), indexed by `Fin (m+1)`; `i + 1` is taken mod
  `m + 1`. The ordering is maximal when no permutation `π` of the indices gives a longer closed tour
  `Σ |x_{π i} - x_{π(i+1)}|`.
* For two families sorted decreasingly, `d_(i) ≤ c_(i)` for every `i` is equivalent to: for every
  threshold `t`, at most as many `d_i` as `c_i` are `≥ t`. `main` uses this form, which avoids
  choosing the sorting permutations.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_116970

/-- The length of the closed tour visiting `x` in the order `π`. -/
noncomputable def tour {m : ℕ} (x : Fin (m + 1) → ℂ) (π : Equiv.Perm (Fin (m + 1))) : ℝ :=
  ∑ i, ‖x (π i) - x (π (i + 1))‖

/-- The question of mo-116970, in the affirmative: if the order of the points is a longest tour,
some `z` on the circle has sorted distances dominated by the sorted tour edges. -/
theorem main : ∀ (m : ℕ) (x : Fin (m + 1) → ℂ), (∀ i, ‖x i‖ = 1) →
    (∀ π : Equiv.Perm (Fin (m + 1)), tour x π ≤ tour x (Equiv.refl _)) →
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ t : ℝ,
      (Finset.univ.filter (fun i => t ≤ ‖z - x i‖)).card ≤
        (Finset.univ.filter (fun i => t ≤ ‖x i - x (i + 1)‖)).card := by
  sorry

end OMA.S_mo_116970
