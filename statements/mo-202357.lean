import Mathlib
/-! # Show that the symplectic action 1-form on loop space is closed
https://mathoverflow.net/questions/202357

Two-parameter plot formulation, in coefficients after pullback by the family
x(s,r,t). A,B,C are ω(x_t,x_s), ω(x_t,x_r), ω(x_s,x_r);
P,Q are the s,r coefficients of the pullback of ι_X ω = dH.
The two coordinate closedness conditions below are those of these pulled-back
forms (pullback commutes with exterior differentiation). The conclusion is
the sr coefficient of dα on the arbitrary plot. -/
namespace OMA.S_mo_202357
abbrev Coeff := ℝ → ℝ → ℝ → ℝ
noncomputable def ds (f : Coeff) (s r t : ℝ) := deriv (fun z => f z r t) s
noncomputable def dr (f : Coeff) (s r t : ℝ) := deriv (fun z => f s z t) r
noncomputable def dt (f : Coeff) (s r t : ℝ) := deriv (f s r) t
def Reg (f : Coeff) := ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
theorem main : ∀ (A B C P Q : Coeff), Reg A → Reg B → Reg C → Reg P → Reg Q →
 (∀ s r t, dt C s r t - ds B s r t + dr A s r t = 0) →
 (∀ s r t, ds Q s r t - dr P s r t = 0) → (∀ s r, C s r 1 = C s r 0) →
 ∀ s r, deriv (fun z => ∫ t in (0:ℝ)..1, B z r t - Q z r t) s -
 deriv (fun z => ∫ t in (0:ℝ)..1, A s z t - P s z t) r = 0 := by sorry
end OMA.S_mo_202357
