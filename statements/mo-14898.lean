import Mathlib
/-! # Relation between full elliptic integrals of the first and third kind
https://mathoverflow.net/questions/14898 -/
namespace OMA.S_mo_14898
noncomputable def P (n m : ℝ) := ∫ x in (0:ℝ)..Real.pi/2, 1 / ((1-n*(Real.sin x)^2)*Real.sqrt (1-m*(Real.sin x)^2))
noncomputable def M (a b c : ℝ) := (1+a+b-c)*(1+a-b+c)*(1-a+b+c)*(-1+a+b+c)/(16*a*b*c)
noncomputable def N (a b c : ℝ) := (1+a-b+c)*(-1+a+b+c)/(4*a*c)
noncomputable def R (a b c : ℝ) := (1-a+b+c)*(-1+a+b+c)/(4*a*c)
theorem main : ∀ a b c : ℝ, 0<a → 0<b → 0<c → a≠c → b≠c → a≠1 → b≠1 → 0<M a b c → M a b c<1 → N a b c<1 → N a b c*(a-c)^2/(1-b)^2<1 → R a b c<1 → R a b c*(b-c)^2/(1-a)^2<1 →
  2*((1+a+b-c)*(1-a-b+c)*(a-b))/((a-c)*(b-c))*P 0 (M a b c) + (1-a-b+c)*(1+a-b-c)*P (N a b c) (M a b c) + ((a+c)*(1+b)*(1-a-b+c)*(-1-a+b+c))/((a-c)*(-1+b))*P (N a b c*(a-c)^2/(1-b)^2) (M a b c) + (1-a-b+c)*(-1+a+b+c)*P (R a b c) (M a b c) + ((1+a)*(b+c)*(-1-a+b+c)*(-1+a+b-c))/((1-a)*(c-b))*P (R a b c*(b-c)^2/(1-a)^2) (M a b c) = 0 := by sorry
end OMA.S_mo_14898
