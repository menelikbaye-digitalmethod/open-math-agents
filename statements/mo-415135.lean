import Mathlib

/-! # Chain-level representability of simplicial cohomology
https://mathoverflow.net/questions/415135
-/
namespace OMA.S_mo_415135
open CategoryTheory Simplicial Opposite

abbrev Co (X : SSet.{0}) (G : Type) (n : ℕ) := X.obj (op ⦋n⦌) → G

def Normal {X : SSet.{0}} {G : Type} [AddCommGroup G] {n : ℕ} (c : Co X G n) : Prop :=
  ∀ k < n, ∀ (f : ⦋n⦌ ⟶ ⦋k⦌) (x : X.obj (op ⦋k⦌)), c (X.map f.op x) = 0

def d {X : SSet.{0}} {G : Type} [AddCommGroup G] {n : ℕ} (c : Co X G n) : Co X G (n+1) :=
  fun x => ∑ i : Fin (n+2), (-1 : ℤ)^i.val • c (X.map (SimplexCategory.δ i).op x)

abbrev Z (X : SSet.{0}) (G : Type) [AddCommGroup G] (n : ℕ) :=
  {c : Co X G n // Normal c ∧ ∀ x, d c x = 0}

def pull {X Y : SSet.{0}} {G : Type} [AddCommGroup G] {n : ℕ} (f : X ⟶ Y) (c : Z Y G n) : Z X G n :=
  ⟨fun x => c.val (f.app _ x), by
    constructor
    · intro k hk g x
      change c.val (f.app _ (X.map g.op x)) = 0
      rw [f.naturality_apply g.op]
      exact c.property.1 k hk g _
    · intro x
      simpa only [d, NatTrans.naturality_apply] using c.property.2 (f.app _ x)⟩

abbrev simplex (a : SimplexCategory) : SSet.{0} := yoneda.obj a

def K (G : Type) [AddCommGroup G] (n : ℕ) : SSet.{0} where
  obj a := Z (simplex a.unop) G n
  map f := ↾(pull (yoneda.map f.unop))
  map_id a := by ext c g; change c.val (g ≫ 𝟙 _) = c.val g; simp
  map_comp f g := by ext c h; change c.val (h ≫ _) = c.val ((h ≫ _) ≫ _); simp [Category.assoc]

/-- Relation of differing by a normalized coboundary. -/
def Related {X : SSet.{0}} {G : Type} [AddCommGroup G] (n : ℕ) : Z X G n → Z X G n → Prop :=
  match n with
  | 0 => fun a b => a = b
  | n+1 => fun a b => ∃ t : Co X G n, Normal t ∧ ∀ x, a.val x - b.val x = d t x

abbrev H (X : SSet.{0}) (G : Type) [AddCommGroup G] (n : ℕ) := Quot (@Related X G _ n)

/-- Restriction to a simplex gives the classifying map. Every cohomology
operation natural under pullback (expressed on representatives) is computed
by one lookup on the restricted input cocycle for each output simplex. -/
theorem main : ∀ (G : Type) [AddCommGroup G] (n : ℕ),
  ∃ E : ∀ X : SSet.{0}, Z X G n ≃ (X ⟶ K G n),
    (∀ X c (a : SimplexCategory) (x : X.obj (op a)) (t : ⦋n⦌ ⟶ a),
      (((E X c).app (op a) x).val t) = c.val (X.map t.op x)) ∧
    ∀ (B : Type) [AddCommGroup B] (j : ℕ) (T : ∀ X, H X G n → H X B j),
      (∀ X Y (f : X ⟶ Y) (c : Z Y G n) (v : Z Y B j),
        T Y (Quot.mk _ c) = Quot.mk _ v → T X (Quot.mk _ (pull f c)) = Quot.mk _ (pull f v)) →
      ∃ u : Z (K G n) B j, ∀ X c, T X (Quot.mk _ c) = Quot.mk _ (pull (E X c) u) := by sorry
end OMA.S_mo_415135
