import Mathlib
/-! # Generating K-types for disconnected K
https://mathoverflow.net/questions/391582

Specialize to G = ℝ₊ˣ ⋊ D₄, with the signed permutation group of the plane acting on the split torus by inversion for coordinate swaps and trivially for diagonal signs. This is a real reductive linear group (a finite extension of a split torus), with maximal compact D₄. Use its defining two-dimensional K-type. Below d and r generate K (one diagonal reflection and the coordinate swap). On the two weight spaces of V the Lie generator has eigenvalues +1,-1 respectively; thus a polynomial acts by the displayed evaluations. The swap exchanges these weight spaces, so the invariant polynomials are precisely those fixed by X ↦ -X. -/
namespace OMA.S_mo_391582
abbrev S := ℂ × ℂ
abbrev V := S × S
def d (s : S) : S := (s.1,-s.2)
def r (s : S) : S := (s.2,s.1)
def D (v : V) : V := (d v.1,d v.2)
def R (v : V) : V := (r v.2,r v.1)
def iso : Submodule ℂ V := ⨆ (f : S →ₗ[ℂ] V) (_ : ∀ s, f (d s) = D (f s) ∧ f (r s) = R (f s)), f.range
def act (p : Polynomial ℂ) (v : V) : V := (p.eval 1 • v.1,p.eval (-1) • v.2)
theorem main : (∀ M : Submodule ℂ S, (∀ s ∈ M, d s ∈ M ∧ r s ∈ M) → M = ⊥ ∨ M = ⊤) → ∀ W : Submodule ℂ V, W ≤ iso → (∀ w ∈ W, D w ∈ W ∧ R w ∈ W) → Submodule.span ℂ {v | ∃ p w, w ∈ W ∧ v = act p w} = ⊤ → iso = Submodule.span ℂ {v | ∃ p : Polynomial ℂ, p.comp (-Polynomial.X) = p ∧ ∃ w ∈ W, v = act p w} := by sorry
end OMA.S_mo_391582
