import OMAStatements.S_mo_360868
import Mathlib

/-!
# An explicit certificate for `X_1 X_2 + 1` in the quadratic module of the simplex

With `u = X_1`, `v = X_2`, `w = 1 - X_1 - X_2` (so `u + v + w = 1`):
`X_1 X_2 + 1 = u v (u + v + w) + (u + v + w)^3`, and this cubic form is `s₁ u + s₂ v + s₃ w` with

* `s₁ = u^2 + (2v + w)^2 + w^2 + w^2`,
* `s₂ = v^2 + (u + w)^2 + u^2 + u^2 + u^2 + w^2 + w^2`,
* `s₃ = w^2 + 2 ((u + v)/2)^2 + (3u/2)^2 + (u/2)^2 + (3v/2)^2 + (v/2)^2`,

and `s₀ = 0`. Below `h` is the constant polynomial `1/2`, with `h^2 * 4 = 1`.
-/

open MvPolynomial OMA.S_mo_360868 in
theorem OMA.solution : type_of% @OMA.S_mo_360868.main := by
  obtain ⟨u, hu⟩ : ∃ u : MvPolynomial (Fin 2) ℝ, u = X 0 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : MvPolynomial (Fin 2) ℝ, v = X 1 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : MvPolynomial (Fin 2) ℝ, h = C (1 / 2) := ⟨_, rfl⟩
  have h4 : h ^ 2 * 4 = 1 := by
    rw [hh, ← map_pow, show (4 : MvPolynomial (Fin 2) ℝ) = C 4 from (map_ofNat C 4).symm,
      ← map_mul]
    norm_num
  rw [← hu, ← hv]
  obtain ⟨w, hw⟩ : ∃ w : MvPolynomial (Fin 2) ℝ, w = 1 - u - v := ⟨_, rfl⟩
  rw [← hw]
  refine ⟨0, u ^ 2 + (2 * v + w) ^ 2 + w ^ 2 + w ^ 2,
    v ^ 2 + (u + w) ^ 2 + u ^ 2 + u ^ 2 + u ^ 2 + w ^ 2 + w ^ 2,
    w ^ 2 + (h * (u + v)) ^ 2 + (h * (u + v)) ^ 2 + (3 * (h * u)) ^ 2 + (h * u) ^ 2 +
      (3 * (h * v)) ^ 2 + (h * v) ^ 2, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, fun i => i.elim0, by simp⟩
  · refine ⟨4, ![u, 2 * v + w, w, w], ?_⟩
    simp [Fin.sum_univ_succ]
    try ring
  · refine ⟨7, ![v, u + w, u, u, u, w, w], ?_⟩
    simp [Fin.sum_univ_succ]
    try ring
  · refine ⟨7, ![w, h * (u + v), h * (u + v), 3 * (h * u), h * u, 3 * (h * v), h * v], ?_⟩
    simp [Fin.sum_univ_succ]
    try ring
  · rw [hw]
    linear_combination (-((1 - u - v) * (3 * u ^ 2 + u * v + 3 * v ^ 2))) * h4
