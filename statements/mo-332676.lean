import Mathlib

/-!
# Bertini type theorem for very ample line bundle
Source: https://mathoverflow.net/questions/332676

Homogeneous-coordinate counterexample to guaranteed smoothness, with the singular locus of a general section. Use the quadric threefold Q in P⁴ defined by x₀x₁−x₂². For a quadric the Jacobian criterion says that its projective singular points are the nonzero isotropic vectors whose polar form annihilates the ambient space, modulo scalars; for a section restrict the ambient space to the hyperplane. The first conclusion computes Sing Q: it is exactly the vertex line. In particular this rank-three quadric is normal (irreducible hypersurface regular in codimension one). The second conclusion rules out smooth sections and the third computes Sing of a section on the dense open chart h₄ ≠ 0: it is one projective point, of codimension two on the quadric surface.
-/
namespace OMA.S_mo_332676
abbrev V := Fin 5 → ℂ
def q (x : V) := x 0 * x 1 - x 2 ^ 2
def hyper (h x : V) := ∑ i, h i * x i
def singularOn (W : Set V) (x : V) : Prop := x ≠ 0 ∧ x ∈ W ∧ q x = 0 ∧ ∀ y ∈ W, q (x+y) - q x - q y = 0

theorem main :
    (∀ x, singularOn Set.univ x ↔ x ≠ 0 ∧ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) ∧
    (∀ h : V, h ≠ 0 → ∃ x, singularOn {v | hyper h v = 0} x) ∧
    (∀ h : V, h 4 ≠ 0 → ∃ p : V, p ≠ 0 ∧ ∀ x, singularOn {v | hyper h v = 0} x ↔ ∃ c : ℂ, c ≠ 0 ∧ x = c • p) := by sorry
end OMA.S_mo_332676
