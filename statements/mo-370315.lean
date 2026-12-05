import Mathlib

/-! Source: https://mathoverflow.net/questions/370315 -/

namespace OMA.S_mo_370315

open scoped ENNReal

/-- Unconditionally convergent infinitary addition in a Hausdorff topological additive monoid is preserved by arbitrary regrouping. -/
theorem main : ∀ {R ι : Type*} {J : ι → Type*} [AddCommMonoid R] [TopologicalSpace R]
  [T3Space R] [ContinuousAdd R],
  (∀ f : ι → R, Summable f) → (∀ f : (Σ i, J i) → R, Summable f) →
  (∀ i, ∀ g : J i → R, Summable g) →
  ∃ (sumOuter : (ι → R) → R) (sumInner : ∀ i, (J i → R) → R)
    (sumTotal : ((Σ i, J i) → R) → R),
    (∀ f, HasSum f (sumOuter f)) ∧
    (∀ i g, HasSum g (sumInner i g)) ∧
    (∀ h, HasSum h (sumTotal h)) ∧
    (∀ h, sumTotal h = sumOuter (fun i => sumInner i (fun j => h ⟨i, j⟩))) := by sorry

end OMA.S_mo_370315
