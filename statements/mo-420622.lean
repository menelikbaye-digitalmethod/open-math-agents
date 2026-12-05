import Mathlib

/-! # Flasque sheaves on a site
https://mathoverflow.net/questions/420622

We test the proposed implication on the site of sets with involution, with jointly surjective equivariant covers. A family is encoded by the single map from its disjoint union. For an involutive abelian group M the sheaf U ↦ Hom_{C₂}(U,M) glues by ordinary function descent. Thus sections on the pairwise overlaps are exactly equivariant functions on pairs in the same fiber. -/
namespace OMA.S_mo_420622

structure Space where
  carrier : Type
  flip : carrier → carrier
  inv : Function.Involutive flip

structure Cover (Y X : Space) where
  p : Y.carrier → X.carrier
  eqv : ∀ y, p (Y.flip y) = X.flip (p y)
  onto : Function.Surjective p

def Sec (X : Space) (M : Type) (t : M → M) := {f : X.carrier → M // ∀ x, f (X.flip x) = t (f x)}

/-- Vanishing of Čech H¹: every equivariant 1-cocycle on the kernel pair of a cover is a coboundary. -/
def Flasque (M : Type) [AddCommGroup M] (t : M → M) : Prop :=
  ∀ (X Y : Space) (P : Cover Y X)
    (c : ∀ a b : Y.carrier, P.p a = P.p b → M),
    (∀ a b (h : P.p a = P.p b), c (Y.flip a) (Y.flip b) (by rw [P.eqv,P.eqv,h]) = t (c a b h)) →
    (∀ a b d (h : P.p a = P.p b) (k : P.p b = P.p d), c a b h + c b d k = c a d (h.trans k)) →
    ∃ f : Sec Y M t, ∀ a b h, c a b h = f.val b - f.val a

/-- Short exactness as sheaves: injectivity, sectionwise exactness in the middle, and local lifting at the right. -/
def SheafExact {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    (s : A → A) (t : B → B) (u : D → D) (i : A →+ B) (q : B →+ D) : Prop :=
  Function.Injective i ∧ (∀ a, i (s a) = t (i a)) ∧ (∀ b, q (t b) = u (q b)) ∧
  (∀ (X : Space) (g : Sec X B t), (∀ x, q (g.val x) = 0) ↔ ∃ f : Sec X A s, ∀ x, i (f.val x) = g.val x) ∧
  ∀ (X : Space) (g : Sec X D u), ∃ (Y : Space) (P : Cover Y X) (f : Sec Y B t), ∀ y, q (f.val y) = g.val (P.p y)

theorem main : ∀ (A B D : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    (s : A →+ A) (t : B →+ B) (u : D →+ D) (i : A →+ B) (q : B →+ D),
    Function.Involutive s → Function.Involutive t → Function.Involutive u →
    SheafExact s t u i q → Flasque A s → Flasque B t → Flasque D u := by sorry

end OMA.S_mo_420622
