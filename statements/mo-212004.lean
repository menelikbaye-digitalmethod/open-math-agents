import Mathlib
/-! # Are all locally compact anisotropic groupoids etale up to equivalence?
https://mathoverflow.net/questions/212004

Partial result: suppose the endpoint map of the principal groupoid is an embedding.
Encode its arrows by a space A parametrizing the pairs in an equivalence relation;
the groupoid operations are then unique. The desired etale presentation is a unit
groupoid. Its equivalence bibundle is X, with anchors id and q: principality on
the nontrivial side is precisely the displayed kernel-pair homeomorphism.
-/
namespace OMA.S_mo_212004

theorem main : ∀ (X A : Type) [TopologicalSpace X] [TopologicalSpace A]
    [LocallyCompactSpace X] [LocallyCompactSpace A] (r : Setoid X) (s t : A → X),
    Topology.IsEmbedding (fun a => (s a, t a)) →
    (∀ x y, r.r x y ↔ ∃ a, s a = x ∧ t a = y) →
    IsOpenMap s → IsOpenMap t →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (q : X → Y),
      Continuous q ∧ IsOpenMap q ∧ Function.Surjective q ∧
      ∃ e : A ≃ₜ {p : X × X // q p.1 = q p.2}, ∀ a, (e a).val = (s a, t a) := by sorry
end OMA.S_mo_212004
