import Mathlib

/-!
# The range of `z ↦ (∏_{j ≠ k} (z_j - z_k))_k`

Source: https://mathoverflow.net/questions/163851 (asked by swalker)
Credit: formalized by @fabiengrilleau

For `z = (z₁, …, z_m) ∈ ℂ^m` let `b_k(z) = ∏_{j ≠ k} (z_j - z_k)`. The question, as now edited:

  What is the range of the map `ℂ^m → ℂ^m`, `(z₁, …, z_m) ↦ (b₁, …, b_m)`?

The first version of the question took distinct `z_i` and `a_i = 1 / b_i`, and asked for the range
of the point `[a₁ : ⋯ : a_m]` of `ℙ^{m-1}`. A comment says that a later edit changed this meaning.
The asker did not say which reading was meant. No answer was posted. When the page and its comments
were read on 2026-11-30 UTC, the comments only discussed the two readings.

This statement is a partial answer, for both readings.
* For `m ≥ 2` and distinct `z_i`, all `b_k` are nonzero and `∑ 1 / b_k = 0`. This is the classical
  identity of Lagrange interpolation. If two `z_i` are equal, then two coordinates `b_k` are `0`.
  So the range lies in the set `Allowed m` of the `β` such that either all `β_k ≠ 0` and
  `∑ 1 / β_k = 0`, or two coordinates of `β` are `0`.
* For `m = 3` the range is exactly `Allowed 3`. With `β = 1 / w`, this shows that every point
  `[w₁ : w₂ : w₃]` with all `w_i ≠ 0` and `∑ w_i = 0` is some `[a₁ : a₂ : a₃]`.
* For `m = 4` the analogue fails for both readings. The point `[1 : -1 : 1 : -1]` has nonzero
  coordinates with sum `0`, but it is not `[a₁ : ⋯ : a₄]` for any distinct `z_i`. Likewise
  `(1, -1, 1, -1) ∈ Allowed 4` is not in the range.
A full description for `m = 4` and the cases `m ≥ 5` are not formalized. The results for `m = 3`
and `m = 4` and their proofs are this submission's own.

Formalization. `b z k` is `∏ j ∈ Finset.univ.erase k, (z j - z k)` for `z : Fin m → ℂ`, and
distinct means `Function.Injective z`. A point `[w]` of `ℙ^{m-1}` equals `[a]` exactly when
`w = c • a` for some `c`. So the claim on `[1 : -1 : 1 : -1]` says that no injective `z` and no
`c : ℂ` give `w_k = c * (b z k)⁻¹` for all `k`.
-/

namespace OMA.S_mo_163851

/-- `b z k = ∏_{j ≠ k} (z j - z k)`. -/
def b {m : ℕ} (z : Fin m → ℂ) (k : Fin m) : ℂ :=
  ∏ j ∈ Finset.univ.erase k, (z j - z k)

/-- The `β` with all coordinates nonzero and `∑ 1 / β_k = 0`, or with two coordinates `0`. -/
def Allowed (m : ℕ) : Set (Fin m → ℂ) :=
  {β | (∀ k, β k ≠ 0) ∧ ∑ k, (β k)⁻¹ = 0} ∪ {β | ∃ p q, p ≠ q ∧ β p = 0 ∧ β q = 0}

theorem main :
    (∀ m, 2 ≤ m → ∀ z : Fin m → ℂ, Function.Injective z →
      (∀ k, b z k ≠ 0) ∧ ∑ k, (b z k)⁻¹ = 0) ∧
    (∀ m, 2 ≤ m → Set.range (b (m := m)) ⊆ Allowed m) ∧
    Set.range (b (m := 3)) = Allowed 3 ∧
    (¬ ∃ (z : Fin 4 → ℂ) (c : ℂ), Function.Injective z ∧
      ∀ k, (![1, -1, 1, -1] : Fin 4 → ℂ) k = c * (b z k)⁻¹) ∧
    (![1, -1, 1, -1] : Fin 4 → ℂ) ∉ Set.range (b (m := 4)) := by
  sorry

end OMA.S_mo_163851
