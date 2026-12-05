import Mathlib
/-! # Subrings of invariants in divided power algebras
https://mathoverflow.net/questions/79087 -/
namespace OMA.S_mo_79087
structure Envelope {A : Type} [CommRing A] (I : Ideal A) (B : Type) [CommRing B] where
  map : A →+* B
  K : Ideal B
  pd : DividedPowers K
  mem : I ≤ K.comap map
  universal : ∀ {C : Type} [CommRing C] (L : Ideal C) (q : DividedPowers L) (f : A →+* C), I ≤ L.comap f → ∃! h : B →+* C, h.comp map = f ∧ K ≤ L.comap h ∧ ∀ n b, b ∈ K → h (pd.dpow n b) = q.dpow n (h b)
def fixed {A : Type} [CommRing A] (σ : A ≃+* A) : Subring A where
  carrier := {x | σ x = x}
  one_mem' := map_one σ
  zero_mem' := map_zero σ
  neg_mem' := fun h => (map_neg σ _).trans (congrArg Neg.neg h)
  add_mem' := fun ha hb => (map_add σ _ _).trans (congrArg₂ _ ha hb)
  mul_mem' := fun ha hb => (map_mul σ _ _).trans (congrArg₂ _ ha hb)
theorem main : ∃ (A : Type) (_ : CommRing A) (σ : A ≃+* A) (I : Ideal A), (∀ x, σ (σ x) = x) ∧ (∀ x ∈ I, σ x ∈ I) ∧ ∀ (B C : Type) [CommRing B] [CommRing C] (E : Envelope I B) (F : Envelope (I.comap (fixed σ).subtype) C) (h : C →+* B), h.comp F.map = E.map.comp (fixed σ).subtype → ¬ Function.Injective h := by sorry
end OMA.S_mo_79087
