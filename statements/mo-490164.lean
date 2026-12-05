import Mathlib
/-! # ADHM construction and elliptic equations
https://mathoverflow.net/questions/490164

Pointwise principal-symbol criterion in a unitary coframe on the complex threefold
ℂP³. Write x for the (0,1) part of the real cotangent direction (ignoring a common i).
Use cyclic components 23,31,12 for two-forms. On endomorphism-valued forms these
symbols act on each bundle coefficient separately. At an integrable Dolbeault
operator the curvature linearization is the induced Dolbeault differential on
endomorphisms: the connection terms are order zero and do not affect these symbols.
The shortened target means compatibility at the symbol level, not that the
kernel on global sections is a vector subbundle of the two-forms.
-/
namespace OMA.S_mo_490164
abbrev V := ℂ × ℂ × ℂ
def w0 (x : V) (a : ℂ) : V := (x.1*a,x.2.1*a,x.2.2*a)
def w1 (x y : V) : V := (x.2.1*y.2.2-x.2.2*y.2.1,x.2.2*y.1-x.1*y.2.2,x.1*y.2.1-x.2.1*y.1)
def w2 (x y : V) : ℂ := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2
def c (x : V) : V := ((starRingEnd ℂ) x.1,(starRingEnd ℂ) x.2.1,(starRingEnd ℂ) x.2.2)
/-- Exact Dolbeault symbols, and the gauge-fixed symbol isomorphism onto the
compatible target (not surjective onto all scalars and two-forms). -/
theorem main : ∀ x : V, x ≠ 0 → Function.Injective (w0 x) ∧
    (∀ y, w1 x y = 0 ↔ ∃ a, w0 x a = y) ∧ Function.Surjective (w2 x) ∧
    (∀ a z, w2 x z = 0 ↔ ∃! y, w2 (c x) y = a ∧ w1 x y = z) ∧
    ¬ Function.Surjective (fun y => (w2 (c x) y, w1 x y)) := by sorry
end OMA.S_mo_490164
