import Mathlib
/-! # Associated bundle construction and classifying space
https://mathoverflow.net/questions/323549

The pullback comparison in a functorial universal-bundle model, using left
principal actions. The relation is the orbit relation for the diagonal action
on the pullback times H, with inverse right multiplication on H. -/
namespace OMA.S_mo_323549
abbrev PB {X B E : Type*} (f : X → B) (π : E → B) := {p : X × E // f p.1 = π p.2}
def rel {X B E G H : Type*} [Group G] [Group H] [MulAction G E] (θ : G →* H) (f : X → B) (π : E → B) (a b : PB f π × H) : Prop := ∃ g : G, b.1.val.1 = a.1.val.1 ∧ b.1.val.2 = g • a.1.val.2 ∧ b.2 * θ g = a.2
 theorem main : ∀ {X BG BH EG EH G H : Type*} [TopologicalSpace X] [TopologicalSpace BG] [TopologicalSpace BH] [TopologicalSpace EG] [TopologicalSpace EH] [TopologicalSpace G] [TopologicalSpace H] [Group G] [Group H] [IsTopologicalGroup H] [MulAction G EG] [MulAction H EH] [ContinuousSMul H EH]
 (θ : G →* H) (π : C(EG,BG)) (ρ : C(EH,BH)) (Bθ : C(BG,BH)) (F : C(EG,EH)) (f : C(X,BG)) (divH : C({p : EH × EH // ρ p.1 = ρ p.2}, H)),
 (∀ e, ρ (F e) = Bθ (π e)) → (∀ (g : G) (e : EG), F (g • e) = θ g • F e) → (∀ (h : H) (e : EH), ρ (h • e) = ρ e) →
 (∀ e e', π e = π e' → ∃ g : G, e' = g • e) → (∀ (a b : H) (e : EH), a • e = b • e → a = b) →
 (∀ p, divH p • p.val.2 = p.val.1) →
 (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ s : C(U,EG), ∀ u, π (s u) = f u) →
 ∃ A : Quot (rel θ f π) ≃ₜ PB (fun x => Bθ (f x)) ρ, ∀ p h, (A (Quot.mk _ (p,h))).val = (p.val.1, h • F p.val.2) := by sorry
end OMA.S_mo_323549
