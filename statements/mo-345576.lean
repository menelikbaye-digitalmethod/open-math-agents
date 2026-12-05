import Mathlib

/-! # Exactness of sequences preserved under resolution of singularities
https://mathoverflow.net/questions/345576

Use the affine quadric cone, with coordinate ring Q[u,uv,uv²], and the
u-chart Q[u,v] of the vertex blowup (the minimal resolution). Here u is
the outer polynomial variable. The subring of the cone is specified by
its monomials u^i v^j with j ≤ 2i. Test middle exactness of the Koszul
complex on u and uv², of ranks 1,2,1. Exactness on the resolution would
in particular imply exactness on this affine chart.
-/
namespace OMA.S_mo_345576
open Polynomial
abbrev Chart := Polynomial (Polynomial ℚ)
def Cone (p : Chart) : Prop := ∀ i, (p.coeff i).natDegree ≤ 2*i
noncomputable def u : Chart := X
noncomputable def v : Chart := C X
noncomputable def w : Chart := u * v^2

def MidExact (S : Chart → Prop) : Prop := ∀ a b, S a → S b →
  (u*a + w*b = 0 ↔ ∃ c, S c ∧ a = -(w*c) ∧ b = u*c)

theorem main : MidExact Cone → MidExact (fun _ => True) := by sorry
end OMA.S_mo_345576
