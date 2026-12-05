import Mathlib
/-!
# The contractible mapping-cone extension
For an additive differential d with d²=0, the cone differential
D(a,b)=(d(a)+b,−d(b)) extends d on the first summand, has D²=0,
and admits the contracting homotopy H(a,b)=(0,a). This supplies the
basic acyclic-extension construction underlying the question; the
additional symmetric-group and grading conditions are not addressed.
Source: https://mathoverflow.net/questions/241877
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_241877

def coneD {M : Type*} [AddCommGroup M] (d : M →+ M) (x : M × M) : M × M :=
  (d x.1 + x.2, -d x.2)

def coneH {M : Type*} [AddCommGroup M] (x : M × M) : M × M := (0,x.1)

theorem main : ∀ {M : Type*} [AddCommGroup M] (d : M →+ M),
  (∀ x, d (d x) = 0) →
  (∀ x, coneD d (coneD d x) = 0) ∧
  (∀ x, coneD d (coneH x) + coneH (coneD d x) = x) ∧
  (∀ x, coneD d (x,0) = (d x,0)) := by sorry
end OMA.S_mo_241877