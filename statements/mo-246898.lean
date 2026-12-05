import Mathlib
/-! # Classification of real nilpotent orbits using real parabolic subalgebras?
https://mathoverflow.net/questions/246898

Rank-one instance of the proposed orbit invariant, for the connected real adjoint action (represented by SL₂(ℝ)). Levi subalgebras in type A₁ are centralizers of toral sets: every proper Levi is the centralizer of a nonzero semisimple element. For a traceless two-by-two matrix regular semisimplicity over ℂ is equivalent to nonzero determinant (distinct characteristic roots).
-/
namespace OMA.S_mo_246898
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def sl : Set M := {x | x.trace = 0}
def br (x y : M) := x*y-y*x
def triple (e h f : M) : Prop := e ∈ sl ∧ h ∈ sl ∧ f ∈ sl ∧ br h e = 2 • e ∧ br h f = -(2 • f) ∧ br e f = h
def levi (L : Set M) := L = sl ∨ ∃ t ∈ sl, t.det ≠ 0 ∧ L = {x | x ∈ sl ∧ x*t=t*x}
def minimal (e : M) (L : Set M) := levi L ∧ e ∈ L ∧ ∀ K, levi K → e ∈ K → K ⊆ L → L ⊆ K
def par (h : M) := Submodule.span ℝ {x : M | x ∈ sl ∧ ∃ r : ℝ, 0 ≤ r ∧ br h x = r • x}
theorem main : ∀ e h f e' h' f' : M, IsNilpotent e → IsNilpotent e' → triple e h f → triple e' h' f' → (∃ L, minimal e L ∧ minimal e' L) → par h = par h' → ∃ g : M, g.det = 1 ∧ g*e=e'*g := by sorry
end OMA.S_mo_246898
