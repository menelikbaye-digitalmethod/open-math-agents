import Mathlib

/-! # Dynamics of fiberwise starshaped hypersurfaces of Hamiltonian flows on T*M
https://mathoverflow.net/questions/385435

Test the asserted positive time change on the cotangent bundle of the real line,
in canonical coordinates. The two smooth graphs of opposite sign bound a
fiberwise starshaped domain, with transverse radial field on the boundary.
-/
namespace OMA.S_mo_385435
open scoped ContDiff
abbrev Phase := ℝ × ℝ
noncomputable def ham (H : Phase → ℝ) (x : Phase) : Phase :=
  (deriv (fun p => H (x.1,p)) x.2, -deriv (fun q => H (q,x.2)) x.1)
def FlowOf (H : Phase → ℝ) (F : ℝ → Phase → Phase) : Prop :=
  (∀ x, F 0 x = x) ∧ (∀ t x, HasDerivAt (fun s => F s x) (ham H (F t x)) t)
def Defines (H : Phase → ℝ) (a b : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ H ∧ (∀ x : Phase, H x = 1 ↔ x.2 = a x.1 ∨ x.2 = b x.1) ∧
  ∀ x, H x = 1 → ham H x ≠ 0

theorem main : ∀ (a b : ℝ → ℝ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
    (∀ q, a q < 0 ∧ 0 < b q) → ∀ H G F K, Defines H a b → Defines G a b →
    FlowOf H F → FlowOf G K → ∃ σ : ℝ → Phase → ℝ,
    ∀ r ∈ ({a,b} : Set (ℝ → ℝ)), ContDiff ℝ ∞ (fun y : ℝ × ℝ => σ y.1 (y.2,r y.2)) ∧
    ∀ t q, (0 < t → 0 < σ t (q,r q)) ∧ K t (q,r q) = F (σ t (q,r q)) (q,r q) := by sorry
end OMA.S_mo_385435
