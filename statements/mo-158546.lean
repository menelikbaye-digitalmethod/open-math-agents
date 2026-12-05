import Mathlib

/-! # Unramified Galois cohomology of number fields
https://mathoverflow.net/questions/158546

Use the Galois-group presentation: `Γ` is the absolute Galois group, `q`
is its quotient onto `Gal(k_S/k)`, `I` lists the inertia subgroups outside
`S`, `A` is the group of geometric points, and `B` its `ker q`-fixed group.
Inflation gives an injection into the unramified classes, with image exactly
the classes trivial on the whole kernel. We express classes via cocycles and
their twisting relation.
-/
namespace OMA.S_mo_158546
variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [TopologicalSpace A]
def IsCocycle (a : Γ →* MulAut A) (c : Γ → A) : Prop :=
  Continuous c ∧ ∀ x y, c (x * y) = c x * a x (c y)
def TrivialOn (a : Γ →* MulAut A) (c : Γ → A) (N : Subgroup Γ) : Prop :=
  ∃ t : A, ∀ n ∈ N, c n = t * (a n t)⁻¹

theorem main :
  ∀ {Γ Q A B : Type*} [Group Γ] [Group Q] [Group A] [Group B]
    [TopologicalSpace Γ] [TopologicalSpace Q] [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology A] [DiscreteTopology B]
    (q : Γ →* Q) (hq : Topology.IsQuotientMap q)
    (a : Γ →* MulAut A) (b : Q →* MulAut B)
    (ha : ∀ t : A, Continuous (fun x : Γ => a x t))
    (ι : B →* A) (hi : Function.Injective ι)
    (fixed : ∀ t : A, (∃ u : B, ι u = t) ↔ ∀ n ∈ q.ker, a n t = t)
    (equiv : ∀ (x : Γ) (u : B), a x (ι u) = ι (b (q x) u))
    (V : Type*) (I : V → Subgroup Γ) (hI : ∀ v, I v ≤ q.ker),
    (∀ d : Q → B, IsCocycle b d →
      IsCocycle a (fun x => ι (d (q x))) ∧
        ∀ v, TrivialOn a (fun x => ι (d (q x))) (I v)) ∧
    (∀ d e : Q → B, IsCocycle b d → IsCocycle b e →
      ((∃ t : A, ∀ x : Γ, ι (e (q x)) = t⁻¹ * ι (d (q x)) * a x t) ↔
      (∃ u : B, ∀ y : Q, e y = u⁻¹ * d y * b y u))) ∧
    (∀ c : Γ → A, IsCocycle a c →
      ((∃ d : Q → B, IsCocycle b d ∧
        ∃ t : A, ∀ x : Γ, ι (d (q x)) = t⁻¹ * c x * a x t) ↔
      TrivialOn a c q.ker)) := by sorry
end OMA.S_mo_158546
