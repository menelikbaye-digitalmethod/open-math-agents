import Mathlib
/-! # Rejects and injectives
Source: https://mathoverflow.net/questions/136178

For any unital ring and two-sided ideal I, fix an injective hull H of the
left module R/I. The ideal I is the reject of an injective left module
if and only if I annihilates H. Essentiality of the hull embedding is
expressed by saying every nonzero cyclic submodule meets its image nontrivially.
The reject condition is written as vanishing of every map R → E.
-/
namespace OMA.S_mo_136178
universe u
theorem main : ∀ (R : Type u) [Ring R] (I : Ideal R) [I.IsTwoSided]
    (H : Type u) [AddCommGroup H] [Module R H] [Module.Injective R H]
    (j : (R ⧸ I) →ₗ[R] H), Function.Injective j →
    (∀ x : H, x ≠ 0 → ∃ (r : R) (q : R ⧸ I),
      r • x = j q ∧ j q ≠ 0) →
    ((∃ (E : Type u) (_ : AddCommGroup E) (_ : Module R E),
      Module.Injective R E ∧ ∀ a : R, a ∈ I ↔ ∀ f : R →ₗ[R] E, f a = 0) ↔
    (∀ a : R, a ∈ I → ∀ x : H, a • x = 0)) := by sorry
end OMA.S_mo_136178
