import Mathlib

/-! The double cover in the classical limit of U_q(sl₂)
https://mathoverflow.net/questions/392169

Presentations are specified by their generator assignments in every target algebra.
Use the divided generator T=(K-1)/(q-1) and keep K inverse. -/
namespace OMA.S_mo_392169
variable {A : Type*} [Ring A] [Algebra ℚ A]
def K (q : ℚ) (T : A) := 1 + (q-1) • T
def Family (q : ℚ) (T J E F : A) : Prop :=
  K q T * J = 1 ∧ J * K q T = 1 ∧
  T*E-E*T = (q+1) • (E*K q T) ∧
  T*F-F*T = (-(q+1)/q^2) • (F*K q T) ∧
  E*F-F*E = (q/(q+1)) • (T*(1+J))
def DJ (q : ℚ) (k J E F : A) : Prop :=
  k*J=1 ∧ J*k=1 ∧ k*E=q^2 • (E*k) ∧ k*F=(1/q^2) • (F*k) ∧
  (q-q⁻¹) • (E*F-F*E)=k-J
theorem main : ∀ (A : Type*) [Ring A] [Algebra ℚ A],
  (∀ (q : ℚ), q ≠ 0 → q ≠ 1 → q ≠ -1 → ∀ k J E F : A,
    DJ q k J E F ↔ Family q ((q-1)⁻¹ • (k-1)) J E F) ∧
  (∀ T J E F : A, Family 1 T J E F ↔ J=1 ∧ T*E-E*T=2*E ∧ T*F-F*T=-(2*F) ∧ E*F-F*E=T) := by sorry
end OMA.S_mo_392169
