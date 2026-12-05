import Mathlib
/-! # Computing tangent spaces of resolutions to Slodowy slices
https://mathoverflow.net/questions/172624

Use moving-frame coordinates: a lifted adapted basis is obtained from the old one by `1+εA`, and a vector over the dual numbers is a pair of coefficients. The second equivalence gives the redundancy in these coordinates.
-/
namespace OMA.S_mo_172624
abbrev W (n : ℕ) := Fin n → ℂ
abbrev E (n : ℕ) := Module.End ℂ (W n)
def liftLevel {n} (U : Submodule ℂ (W n)) (A : E n) : Set (W n × W n) := {p | p.1 ∈ U ∧ p.2 - A p.1 ∈ U}
def act {n} (x B : E n) (p : W n × W n) := (x p.1, x p.2 + B p.1)
theorem main : ∀ {n : ℕ} (V : Fin (n+1) → Submodule ℂ (W n)) (_ : Monotone V) (_ : ∀ i, Module.finrank ℂ (V i) = i.val) (e f x : E n) (_ : LinearMap.trace ℂ (W n) x = 0) (_ : (x-e)*f = f*(x-e)) (_ : ∀ (i : Fin n) v, v ∈ V i.succ → x v ∈ V i.castSucc) (A B C : E n),
 ((LinearMap.trace ℂ (W n) B = 0 ∧ (∀ p, act (x-e) B (act f 0 p) = act f 0 (act (x-e) B p)) ∧ (∀ (i : Fin n) p, p ∈ liftLevel (V i.succ) A → act x B p ∈ liftLevel (V i.castSucc) A)) ↔ LinearMap.trace ℂ (W n) B = 0 ∧ B*f = f*B ∧ ∀ (i : Fin n) v, v ∈ V i.succ → (B - (A*x-x*A)) v ∈ V i.castSucc) ∧ ((∀ i, liftLevel (V i) A = liftLevel (V i) C) ↔ ∀ i v, v ∈ V i → (A-C) v ∈ V i) := by sorry
end OMA.S_mo_172624
