import Mathlib
/-! # Problem with a proof in Wellfounded trees in categories
https://mathoverflow.net/questions/206926

Sets presented as setoids. A polynomial argument packages a label and an extensional function out of its fiber. W consists of hereditarily extensional raw trees. The constructor projects first the function and then the tree at each branch, and gives an initial algebra up to pointwise setoid equality.
-/
namespace OMA.S_mo_206926
variable {A B : Type} [Setoid A] [Setoid B]
abbrev Pos (f : B → A) (a : A) := {b : B // f b ≈ a}
inductive T (f : B → A) where
  | sup (a : A) (k : Pos f a → T f) : T f
inductive R {f : B → A} : T f → T f → Prop where
  | node {a a' : A} {k : Pos f a → T f} {k' : Pos f a' → T f} :
    a ≈ a' → (∀ i j, i.val ≈ j.val → R (k i) (k' j)) → R (.sup a k) (.sup a' k')
abbrev W (f : B → A) := {t : T f // R t t}
abbrev WR {f : B → A} (x y : W f) := R x.val y.val
abbrev P (f : B → A) (X : Type) (r : X → X → Prop) :=
  Σ a : A, {k : Pos f a → X // ∀ i j, i.val ≈ j.val → r (k i) (k j)}
def PR {f : B → A} {X : Type} {r : X → X → Prop} (u v : P f X r) : Prop :=
  u.1 ≈ v.1 ∧ ∀ i j, i.val ≈ j.val → r (u.2.val i) (v.2.val j)

theorem main : ∀ (f : B → A), (∀ i j, i ≈ j → f i ≈ f j) →
    Equivalence (WR (f := f)) ∧
    ∃ s : P f (W f) WR → W f,
      (∀ u, (s u).val = T.sup u.1 (fun i => (u.2.val i).val)) ∧
      (∀ u v, PR u v → WR (s u) (s v)) ∧
      ∀ (X : Type) (r : X → X → Prop), Equivalence r →
      ∀ h : P f X r → X, (∀ u v, PR u v → r (h u) (h v)) →
      ∃ fold : W f → X, ∃ e : ∀ x y, WR x y → r (fold x) (fold y),
        (∀ u, r (fold (s u)) (h ⟨u.1, ⟨fun i => fold (u.2.val i), fun i j q => e _ _ (u.2.property i j q)⟩⟩)) ∧
        ∀ (g : W f → X) (eg : ∀ x y, WR x y → r (g x) (g y)),
          (∀ u, r (g (s u)) (h ⟨u.1, ⟨fun i => g (u.2.val i), fun i j q => eg _ _ (u.2.property i j q)⟩⟩)) → ∀ w, r (g w) (fold w) := by sorry
end OMA.S_mo_206926
