import Mathlib

/-! The homotopy type of the simplicial space obtained by free adding degeneracies to a semi-simplicial space.
https://mathoverflow.net/questions/363312 -/

namespace OMA.S_mo_363312

universe u
abbrev OrdinalMap (p q : ℕ) := Fin (p+1) →o Fin (q+1)
abbrev Delta (p : ℕ) := {t : Fin (p+1) → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}

noncomputable def push {p q : ℕ} (f : OrdinalMap p q) (t : Delta p) : Delta q :=
  ⟨fun j => ∑ i, if f i = j then t.val i else 0, by
    constructor
    · intro j
      exact Finset.sum_nonneg fun i _ => by split <;> simp_all [t.property.1 i]
    · rw [Finset.sum_comm]
      simpa using t.property.2⟩

structure Space where
  X : ℕ → Type u
  top : ∀ n, TopologicalSpace (X n)
  face : ∀ {p q}, (f : OrdinalMap p q) → Function.Injective f → X q → X p
  cont : ∀ {p q} (f : OrdinalMap p q) (h), @Continuous _ _ (top q) (top p) (face f h)
  ident : ∀ n (x : X n), face (OrderHom.id : OrdinalMap n n) Function.injective_id x = x
  comp : ∀ {p q r} (f : OrdinalMap p q) (g : OrdinalMap q r) (hf : Function.Injective f) (hg : Function.Injective g) (x : X r), face (g.comp f) (hg.comp hf) x = face f hf (face g hg x)

instance (X : Space) (n : ℕ) : TopologicalSpace (X.X n) := X.top n
abbrev FatCarrier (X : Space) := Σ n, X.X n × Delta n
abbrev FreeCarrier (X : Space) := Σ p, Σ q, Σ _ : {b : OrdinalMap p q // Function.Surjective b}, X.X q × Delta p

inductive FatRel (X : Space) : FatCarrier X → FatCarrier X → Prop
  | face {s q} (a : OrdinalMap s q) (ha : Function.Injective a) (x : X.X q) (t : Delta s) :
      FatRel X ⟨s, X.face a ha x, t⟩ ⟨q, x, push a t⟩

inductive FreeRel (X : Space) : FreeCarrier X → FreeCarrier X → Prop
  | simplex {r p q s} (g : OrdinalMap r p) (b : OrdinalMap p q) (hb : Function.Surjective b)
      (c : OrdinalMap r s) (hc : Function.Surjective c) (a : OrdinalMap s q) (ha : Function.Injective a)
      (h : b.comp g = a.comp c) (x : X.X q) (t : Delta r) :
      FreeRel X ⟨r, s, ⟨c, hc⟩, X.face a ha x, t⟩ ⟨p, q, ⟨b, hb⟩, x, push g t⟩

abbrev Fat (X : Space) := Quot (FatRel X)
abbrev FreeReal (X : Space) := Quot (FreeRel X)

theorem main : ∀ X : Space, ∃ e : FreeReal X ≃ₜ Fat X,
    ∀ (p q : ℕ) (b : OrdinalMap p q) (hb : Function.Surjective b) (x : X.X q) (t : Delta p),
      e (Quot.mk (FreeRel X) ⟨p, q, ⟨b, hb⟩, x, t⟩) = Quot.mk (FatRel X) ⟨q, x, push b t⟩ := by sorry

end OMA.S_mo_363312
