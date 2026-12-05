import Mathlib
/-! # Hamiltonian dynamics on cotangent bundle
https://mathoverflow.net/questions/373344

Work in canonical coordinates `(q,p)` on `T*ℝ` with both submanifolds equal to `{0}`.
We exhibit an autonomous Hamiltonian depending only on momentum and a complete flow
for which neither the chord endpoints nor their action values form a compact set.
-/
namespace OMA.S_mo_373344
abbrev Phase := ℝ × ℝ
def fiber : Set Phase := {x | x.1 = 0}
def ends (F : ℝ → Phase → Phase) := F 1 '' fiber ∩ fiber
noncomputable def action (H : ℝ → ℝ) (F : ℝ → Phase → Phase) (x : Phase) : ℝ :=
  let z := fun t => F t (F (-1) x)
  ∫ t in (0 : ℝ)..1, (z t).2 * deriv (fun s => (z s).1) t - H (z t).2

theorem main : ∃ (H : ℝ → ℝ) (F : ℝ → Phase → Phase),
    ContDiff ℝ ⊤ H ∧ ContDiff ℝ ⊤ (fun y : ℝ × Phase => F y.1 y.2) ∧
    (∀ x, F 0 x = x) ∧ (∀ s t x, F (s+t) x = F s (F t x)) ∧
    (∀ t x, HasDerivAt (fun s => F s x) (deriv H (F t x).2, 0) t) ∧
    ¬ IsCompact (ends F) ∧ ¬ IsCompact (action H F '' ends F) := by sorry
end OMA.S_mo_373344
