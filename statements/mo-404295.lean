import Mathlib

open scoped BigOperators

namespace OMA.S_mo_404295

abbrev Segment := Set.Icc (0 : ℝ) 1
abbrev Tests := C(Segment, ℝ)

noncomputable def gaussianSample (a c : ℝ) (n : ℕ) : Tests :=
  ⟨fun x => Real.exp (-c * (a*(n : ℝ)-(x : ℝ))^2), by fun_prop⟩

theorem main :
    (∀ a c : ℝ, 0 < a → 0 < c →
      Dense ((Submodule.span ℝ (Set.range (gaussianSample a c))) : Set Tests)) ∧
    (∀ (a R : ℝ) (k : ℝ → ℝ), 0 < a → (∀ t, R < |t| → k t = 0) →
      ∃ S : Finset ℤ, ∀ n : ℤ, n ∉ S → ∀ x : Segment, k (a*(n : ℝ)-(x : ℝ)) = 0) ∧
    (∀ (S : Finset ℤ) (L : ℤ → Tests →ₗ[ℝ] ℝ), (∀ n ∉ S, L n = 0) →
      ∃ u : Tests, u ≠ 0 ∧ ∀ n, L n u = 0) := by
  sorry

end OMA.S_mo_404295
