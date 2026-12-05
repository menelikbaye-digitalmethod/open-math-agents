import Mathlib

/-! # A question regarding Corollary 4.12 in Mumford's “Analytic construction of deg. Ab. Var.”
https://mathoverflow.net/questions/418080

Counterexample to the proposed inference from divisibility alone: over the
one-point base Spec ℚ, take the additive algebraic group. On geometric points
its standard faithful unitriangular matrix representation displays the entire
group as unipotent (the coordinates and inverse coordinate are polynomial).
The last clause records what divisibility does imply about finite quotients
of the torsion, in particular the component group if torsion surjects onto it. -/

namespace OMA.S_mo_418080

theorem main :
    (let K := AlgebraicClosure ℚ
     let u := fun x : K => (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) K)
     Function.Injective u ∧ (∀ x y, u (x+y) = u x * u y) ∧
       (∃ x, u x ≠ 1) ∧
       (∀ p : ℕ, p.Prime → ∀ x : K, IsOfFinAddOrder x →
         ∃ y : K, IsOfFinAddOrder y ∧ p • y = x)) ∧
    (∀ (T C : Type) [CommGroup T] [Group C] [Finite C],
      ∀ f : T →* C, Function.Surjective f →
      (∀ p : ℕ, p.Prime → Function.Surjective (fun t : T => t ^ p)) →
      Subsingleton C) := by sorry

end OMA.S_mo_418080
