import Mathlib
/-! # What comes next in the sequence symmetric, exterior, divided powers?
https://mathoverflow.net/questions/404063

Counterexample to the suspension pattern for an ordinary next algebra functor.
Use the free module Z and weight 2. The free simplicial model K(Z,1) has
q-simplices Z^q (bar construction). On a free module the divided square
is the symmetric tensors: symmetric integral coefficient matrices, acted
on by f via X ↦ f X fᵀ. In simplicial degree 1 all elements are cycles
(the degree zero group vanishes). In degree 2 the faces are projection to
the second factor, addition, and projection to the first factor. Thus the
quotient below is H₁ of the Dold-Puppe derived divided square on Z[1].
For any proposed next ordinary functor its derived value on the free Z
is concentrated in degree zero, so after [2] its H₁ is the zero group.
-/
namespace OMA.S_mo_404063
abbrev Sym2 := {X : Matrix (Fin 2) (Fin 2) ℤ // X.IsSymm}
def face (v : Fin 2 → ℤ) (X : Sym2) : ℤ := ∑ i, ∑ j, v i * X.val i j * v j
def boundary (X : Sym2) : ℤ := face ![0,1] X - face ![1,1] X + face ![1,0] X
abbrev H1 := ℤ ⧸ AddSubgroup.closure (Set.range boundary)

theorem main : ¬ Nonempty (H1 ≃+ Unit) := by sorry
end OMA.S_mo_404063
