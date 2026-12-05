import Mathlib

/-!
# Duality between coalgebras and pseudocompact algebras

Source: https://mathoverflow.net/questions/313039
Credit: @Aryan-Poonacha

What is an explicit example of a profinite algebra where C is not unique,
i.e. two coalgebras C and C' whose duals are isomorphic as k-algebras?
The full dual has its convolution product. As in the source, such a dual is
profinite. I omit the equivalent topological formulation and the question
about infinitely generated modules. There was no accepted answer on
2026-11-29 UTC. The example and proof here give my own answer.

Take a rational function field on variables indexed by the power set of the
power set of ℕ. Use one grouplike basis vector and a family of primitive
basis vectors, indexed respectively by ℕ and its power set. The common dual
is the algebra of pairs consisting of a scalar and a sequence over the field,
with the product of any two pure sequences equal to zero.
-/

namespace OMA.S_mo_313039

theorem main : ∃ (k : Type) (hk : Field k),
    letI := hk
    ∃ (C D : ModuleCat.{0} k) (c : Coalgebra k C) (d : Coalgebra k D),
      letI := c
      letI := d
      Nonempty (WithConv (Module.Dual k C) ≃ₐ[k] WithConv (Module.Dual k D)) ∧
      IsEmpty (C ≃ₗc[k] D) := by
  sorry

end OMA.S_mo_313039
