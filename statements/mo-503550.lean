import Mathlib

/-!
# The order-universality number of permutations is at least the bounding number

Source: https://mathoverflow.net/questions/503550
Credit: Sudharsan Rajendiran

For an infinite set U of naturals let e_U be its increasing enumeration, and for a permutation
α of ℕ let α_U = e_(α[U])⁻¹ ∘ α ∘ e_U (the pattern of α restricted to U). The asker defines
𝔬 as the least size of a family A of permutations of ℕ such that every permutation b equals α_U
for some α ∈ A and some infinite U, and writes: I suspect that we have 𝔬 ≥ 𝔟, where 𝔟 is the
unbounding number. We state this suspected inequality.

Formalisation conventions.
* e_U n is `Nat.nth (· ∈ U) n`; the index of a natural x in α[U] = α '' U is the number of
  elements of α '' U below x, so α_U n = |α[U] ∩ [0, α (e_U n))|.
* 𝔟 is the least cardinality of a family F of functions ℕ → ℕ with no g eventually dominating
  every member of F (f ≤* g meaning f n ≤ g n for all large n).
-/

namespace OMA.S_mo_503550

/-- The pattern `α_U = e_(α[U])⁻¹ ∘ α ∘ e_U` of a permutation `α` on the set `U`. -/
noncomputable def pattern (α : Equiv.Perm ℕ) (U : Set ℕ) (n : ℕ) : ℕ :=
  ((α '' U) ∩ Set.Iio (α (Nat.nth (· ∈ U) n))).ncard

/-- The cardinal characteristic 𝔬 of the question. -/
noncomputable def frakO : Cardinal :=
  sInf {κ : Cardinal | ∃ A : Set (Equiv.Perm ℕ), Cardinal.mk A = κ ∧
    ∀ b : Equiv.Perm ℕ, ∃ α ∈ A, ∃ U : Set ℕ, U.Infinite ∧ ∀ n, b n = pattern α U n}

/-- The unbounding number 𝔟. -/
noncomputable def frakB : Cardinal :=
  sInf {κ : Cardinal | ∃ F : Set (ℕ → ℕ), Cardinal.mk F = κ ∧
    ¬ ∃ g : ℕ → ℕ, ∀ f ∈ F, ∀ᶠ n in Filter.atTop, f n ≤ g n}

theorem main : frakB ≤ frakO := by
  sorry

end OMA.S_mo_503550
