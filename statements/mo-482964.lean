import Mathlib

/-!
# Optimizing a bound involving Sibson Rényi mutual information

Source: https://mathoverflow.net/questions/482964
Credit: @romechenko

The input is a finite channel, restricted to the positive support of
the input law. The variable s = 1/alpha compactifies the optimization,
with s = 0 giving the order-infinity limit. An explicit interval and
Lipschitz constant give a grid search with a certified additive error
in the logarithm of the bound.
-/

open scoped BigOperators

namespace OMA.S_mo_482964

def IsPMF {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

noncomputable def infinityBound {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] (W : A → B → ℝ) : ℝ := by
  classical
  exact ∑ y, Finset.univ.sup' Finset.univ_nonempty (fun x => W x y)

noncomputable def sibson {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (W : A → B → ℝ) (alpha : ℝ) : ℝ :=
  alpha / (alpha - 1) *
    Real.log (∑ y, (∑ x, p x * (W x y) ^ alpha) ^ alpha⁻¹)

noncomputable def logObjective {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] (p : A → ℝ) (W : A → B → ℝ) (s : ℝ) : ℝ :=
  if s = 0 then Real.log (infinityBound W)
  else Real.log (∑ y, (∑ x, p x * (W x y) ^ s⁻¹) ^ s) / (1 - s) -
    Real.log (1 - s) / 2

theorem main :
    ∀ (A B : Type*) [Fintype A] [Fintype B] [Nonempty A]
      (p : A → ℝ) (W : A → B → ℝ) (m : ℝ),
      IsPMF p → (∀ x, IsPMF (W x)) → 0 < m → (∀ x, m ≤ p x) →
      let limitBound := infinityBound W
      let η := (2 * limitBound ^ 2)⁻¹
      let L := (2 * η)⁻¹ + Real.log (1 / m) / η + Real.log limitBound / η ^ 2
      let value := logObjective p W
      (∀ alpha : ℝ, 1 < alpha →
        value alpha⁻¹ =
          Real.log (Real.sqrt (alpha / (alpha - 1)) * Real.exp (sibson p W alpha))) ∧
      (∀ s t : ℝ, s ∈ Set.Icc 0 (1 - η) → t ∈ Set.Icc 0 (1 - η) →
        |value s - value t| ≤ L * |s - t|) ∧
      ∃ s₀ ∈ Set.Icc (0 : ℝ) (1 - η),
        (∀ s ∈ Set.Icc (0 : ℝ) (1 - η), value s₀ ≤ value s) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) 1, value s₀ ≤ value s) ∧
        (∀ ε : ℝ, 0 < ε → ∃ s ∈ Set.Ioo (0 : ℝ) 1, value s ≤ value s₀ + ε) ∧
        (∀ N : ℕ, 0 < N → ∃ j : Fin (N + 1),
          value ((j.val : ℝ) * (1 - η) / (N : ℝ)) ≤ value s₀ + L / (N : ℝ)) := by
  sorry

end OMA.S_mo_482964
