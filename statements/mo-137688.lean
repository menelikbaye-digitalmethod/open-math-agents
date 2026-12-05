import Mathlib
/-! # How can I think of an invertible profunctor (distributor)?
https://mathoverflow.net/questions/137688 -/
namespace OMA.S_mo_137688
open CategoryTheory
-- P x y is contravariant in x and covariant in y.
structure Dist (A B : Type) [Category.{0} A] [Category.{0} B] where
  val : A → B → Type
  act : ∀ {x x' y y'}, (x' ⟶ x) → (y ⟶ y') → val x y → val x' y'
  ident : ∀ {x y} (p : val x y), act (𝟙 x) (𝟙 y) p = p
  comp : ∀ {x x' x'' y y' y''} (f : x' ⟶ x) (g : x'' ⟶ x') (h : y ⟶ y') (k : y' ⟶ y'') (p : val x y), act g k (act f h p) = act (g ≫ f) (h ≫ k) p
-- The pairing exhibits the hom bifunctor as the coend composite.
structure CompositeHom {A B : Type} [Category.{0} A] [Category.{0} B] (P : Dist A B) (Q : Dist B A) where
  pair : ∀ {x b y}, P.val x b → Q.val b y → (x ⟶ y)
  natural : ∀ {x x' b y y'} (f : x' ⟶ x) (g : y ⟶ y') (p : P.val x b) (q : Q.val b y), pair (P.act f (𝟙 b) p) (Q.act (𝟙 b) g q) = f ≫ pair p q ≫ g
  slide : ∀ {x b c y} (h : b ⟶ c) (p : P.val x b) (q : Q.val c y), pair (P.act (𝟙 x) h p) q = pair p (Q.act h (𝟙 y) q)
  univ : ∀ (x y : A) (T : Type) (d : ∀ b, P.val x b → Q.val b y → T), (∀ {b c} (h : b ⟶ c) (p : P.val x b) (q : Q.val c y), d c (P.act (𝟙 x) h p) q = d b p (Q.act h (𝟙 y) q)) → ∃! u : (x ⟶ y) → T, ∀ b p q, u (@pair x b y p q) = d b p q

theorem main : ∀ (A B : Type) [Category.{0} A] [Category.{0} B] (P : Dist A B) (Q : Dist B A), CompositeHom P Q → CompositeHom Q P → Nonempty (A ≌ B) := by sorry
end OMA.S_mo_137688
