import Mathlib

/-!
# Uniform closure of subspaces of Baire class 1

Source: https://mathoverflow.net/questions/117837
Credit: @ssepic

For a linear subspace `A ⊆ C([0,1])`, `B_1(A)` is the set of all bounded functions
`f : [0,1] → ℝ` that are pointwise sequential limits `f(t) = lim f_n(t)` (`t ∈ [0,1]`) with
`f_n ∈ A`. The source's main request (to describe explicitly a uniformly closed `A` with
`B_1(A)` not uniformly complete, whose existence is attributed to McWilliams) is a request
for a construction, not a claim. The precise yes/no question it poses is its test case,
stated here:

  Let `A ⊂ C([0,1])` be a linearly isometric copy of `ℓ_1`. Must `B_1(A)` necessarily be a
  uniformly closed subspace of the Baire-1 functions?

We state the affirmative answer: for every linear subspace `A` of `C([0,1], ℝ)` (sup norm)
that is linearly isometric to `ℓ_1 = ℓ¹(ℕ, ℝ)`, the set `B_1(A)` is closed under uniform
limits of sequences. (The source's second test case, the disk algebra on the circle, is a
separate question and is not stated here.)

Conventions: functions are real-valued (`C([0,1])` of the source); `[0,1]` is
`unitInterval`; "uniformly closed" means: if `g_k ∈ B_1(A)` and `g_k → f` uniformly on
`[0,1]`, then `f ∈ B_1(A)`.
-/

namespace OMA.S_mo_117837

open Filter Topology

/-- `B_1(A)`: bounded functions on `[0,1]` that are pointwise limits of sequences in `A`. -/
def B1 (A : Submodule ℝ C(unitInterval, ℝ)) : Set (unitInterval → ℝ) :=
  {f | (∃ C : ℝ, ∀ t, |f t| ≤ C) ∧
    ∃ g : ℕ → C(unitInterval, ℝ), (∀ n, g n ∈ A) ∧
      ∀ t, Tendsto (fun n => g n t) atTop (𝓝 (f t))}

/-- If `A ⊆ C([0,1])` is a linearly isometric copy of `ℓ_1`, then `B_1(A)` is uniformly
closed. -/
theorem main :
    ∀ A : Submodule ℝ C(unitInterval, ℝ),
      Nonempty (lp (fun _ : ℕ => ℝ) 1 ≃ₗᵢ[ℝ] A) →
      ∀ (g : ℕ → unitInterval → ℝ) (f : unitInterval → ℝ),
        (∀ k, g k ∈ B1 A) → TendstoUniformly g f atTop → f ∈ B1 A := by
  sorry

end OMA.S_mo_117837
