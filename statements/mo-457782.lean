import Mathlib
/-! # Langlands dual of torus
https://mathoverflow.net/questions/457782

Work in lattice coordinates: `L` is the cocharacter lattice of the given split torus.
The proposed dual has coordinate algebra `k[L]`, Laurent polynomials in a basis of `L`.
A character, recorded by the pullback of the coordinate on G_m, is a counit-one
group-like element. The two equations below are the counit and comultiplication
equations in the monomial bases of k[L] and k[L × L]. -/
namespace OMA.S_mo_457782
variable (k L : Type) [Field k] [AddCommGroup L]
open Classical in
noncomputable def Characters := {f : AddMonoidAlgebra k L //
  f.coeff.sum (fun _ c => c) = 1 ∧ ∀ i j : L, f.coeff i * f.coeff j = (if i = j then f.coeff i else 0 : k)}

theorem main : ∀ [Module.Free ℤ L] [Module.Finite ℤ L],
  ∃ e : L ≃ Characters k L, (∀ l, (e l).1 = AddMonoidAlgebra.single l 1) ∧
    ∀ i j, (e (i+j)).1 = (e i).1 * (e j).1 := by sorry
end OMA.S_mo_457782
