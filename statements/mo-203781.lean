import Mathlib

/-! # The associated action on the transition functions
https://mathoverflow.net/questions/203781

We use the frame convention `Fᵢ gᵢⱼ = Fⱼ`. The calculation is local: on any
common open of the charts choose one reference frame, so the other frames
are represented by group elements `F`. `p` is pullback of group-valued
sections to the inverse-image open. For GL the section groups are GL of the
rings of functions, and `p` is induced by pullback on functions.
-/
namespace OMA.S_mo_203781

/-- Local frame calculation, allowing different groups of sections before
and after base change. `b` is a putative transition in the new frames. -/
def FrameRule {G H : Type*} [Group G] [Group H] (p : G →* H) : Prop :=
  ∀ (ι : Type*) (F : ι → G) (a : ι → H) (g : ι → ι → G),
    (∀ i j, F i * g i j = F j) →
    let t := fun i j => (a i)⁻¹ * p (g i j) * a j
    (∀ i j b, (p (F i) * a i) * b = p (F j) * a j ↔ b = t i j) ∧
    (∀ i j k, t i j * t j k = t i k)

/-- Besides the transition law and its matrix realization, a trivializing
open cover has a refinement permuted by the involution. Containment in a
member of the given cover is what allows its trivialization to restrict. -/
theorem main :
    (∀ {G H : Type*} [Group G] [Group H] (p : G →* H), FrameRule p) ∧
    (∀ {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n] [DecidableEq n]
      (s : R →+* S), ∃ p : Matrix.GeneralLinearGroup n R →* Matrix.GeneralLinearGroup n S,
      FrameRule p ∧ (∀ (g : Matrix.GeneralLinearGroup n R) (i j : n),
        ((p g).val i j) = s (g.val i j)) ∧
      (∀ a : Matrix.GeneralLinearGroup n S, ∃ c : MulAut (Matrix.GeneralLinearGroup n S),
        ∀ g, c (p g) = a⁻¹ * p g * a)) ∧
    (∀ {X ι : Type*} [TopologicalSpace X] (σ : X → X), Continuous σ → Function.Involutive σ →
      ∀ U : ι → Set X, (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      ∃ V : ι × ι → Set X, (∀ q, IsOpen (V q) ∧ V q ⊆ U q.1) ∧
        (∀ x, ∃ q, x ∈ V q) ∧ ∀ q, σ ⁻¹' V q = V q.swap) := by sorry

end OMA.S_mo_203781
