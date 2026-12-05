import Mathlib
/-! # Is Deligne's braiding functorial?
https://mathoverflow.net/questions/435936

Geometric-point formulation, with the Zariski topology on the source variety of pairs (not the product topology). The covers have finite kernel, and the normalized lifted commutators are regular. We use only the consequence of regularity that the pointwise quotient of the two composite morphisms is continuous.
-/
namespace OMA.S_mo_435936
def comm {A : Type*} [Group A] (a b : A) := a*b*a⁻¹*b⁻¹

theorem main : ∀ {G H S T : Type*} [Group G] [Group H] [Group S] [Group T]
    (ρ : S →* G) (σ : T →* H) (f : G →* H) (F : S →* T)
    (sq : ∀ s, σ (F s) = f (ρ s)) (fin : Finite σ.ker)
    (b : G → G → S) (c : H → H → T)
    (hb : ∀ x y, ρ (b x y) = comm x y) (hc : ∀ x y, σ (c x y) = comm x y)
    (nb : b 1 1 = 1) (nc : c 1 1 = 1)
    [TopologicalSpace (G × G)] [ConnectedSpace (G × G)] [TopologicalSpace T] [T1Space T]
    (reg : Continuous (fun p : G × G => F (b p.1 p.2) * (c (f p.1) (f p.2))⁻¹)),
    ∀ x y, F (b x y) = c (f x) (f y) := by sorry
end OMA.S_mo_435936
