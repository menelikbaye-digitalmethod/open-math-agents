import Mathlib
/-! # Semidirect product of G-posets
https://mathoverflow.net/questions/270718
-/
namespace OMA.S_mo_270718
universe u
structure Obj (K : Type u) [Group K] where
  X : Type u
  [ord : PartialOrder X]
  act : K → X → X
  one : ∀ x, act 1 x = x
  mul : ∀ a b x, act (a*b) x = act a (act b x)
  mono : ∀ a, Monotone (act a)
instance {K} [Group K] (P : Obj K) : PartialOrder P.X := P.ord
structure Hom {K : Type u} [Group K] (P R : Obj K) where
  f : P.X → R.X
  mono : Monotone f
  eqv : ∀ a x, f (P.act a x) = R.act a (f x)
variable {G H : Type u} [Group G] [Group H] (φ : H →* MulAut G)
abbrev S := G ⋊[φ] H
def act (P : Obj G) (Q : Obj H) (s : S φ) (z : (H → P.X) × Q.X) : (H → P.X) × Q.X :=
  (fun t => P.act (φ t⁻¹ s.left) (z.1 (s.right⁻¹*t)), Q.act s.right z.2)
def map {P R : Obj G} {Q T : Obj H} (a : Hom P R) (b : Hom Q T) (z : (H → P.X) × Q.X) := (fun t => a.f (z.1 t), b.f z.2)
/-- A construction of the semidirect-product poset, its functoriality, and a
recognition criterion for objects equipped with two compatible observables. -/
theorem main :
 (∀ (P : Obj G) (Q : Obj H), (∀ z, act φ P Q 1 z = z) ∧ (∀ a b z, act φ P Q (a*b) z = act φ P Q a (act φ P Q b z)) ∧ ∀ a, Monotone (act φ P Q a)) ∧
 (∀ {P R : Obj G} {Q T : Obj H} (a : Hom P R) (b : Hom Q T), Monotone (map a b) ∧ ∀ s z, map a b (act φ P Q s z) = act φ R T s (map a b z)) ∧
 (∀ (P : Obj G) (Q : Obj H) (z : (H → P.X) × Q.X), map (⟨id, monotone_id, by intros; rfl⟩ : Hom P P) (⟨id, monotone_id, by intros; rfl⟩ : Hom Q Q) z = z) ∧
 (∀ {P R U : Obj G} {Q T V : Obj H} (a : Hom P R) (b : Hom Q T) (c : Hom R U) (d : Hom T V) z, map c d (map a b z) = map (⟨c.f ∘ a.f,c.mono.comp a.mono,by intro k x; simp [a.eqv,c.eqv]⟩ : Hom P U) (⟨d.f ∘ b.f,d.mono.comp b.mono,by intro k x; simp [b.eqv,d.eqv]⟩ : Hom Q V) z) ∧
 ∀ (X : Obj (S φ)) (P : Obj G) (Q : Obj H),
 (∃ e : X.X ≃o ((H → P.X) × Q.X), ∀ s x, e (X.act s x) = act φ P Q s (e x)) ↔
 ∃ (p : X.X → P.X) (q : X.X → Q.X),
 (∀ g x, p (X.act (SemidirectProduct.inl g) x) = P.act g (p x)) ∧
 (∀ (s : S φ) x, q (X.act s x) = Q.act s.right (q x)) ∧
 (let v := fun x t => p (X.act (SemidirectProduct.inr t⁻¹) x); (∀ f y, ∃ x, v x = f ∧ q x = y) ∧ ∀ x y, x ≤ y ↔ (∀ t, v x t ≤ v y t) ∧ q x ≤ q y) := by sorry
end OMA.S_mo_270718
