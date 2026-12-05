import Mathlib

namespace OMA.S_arxiv_1906_01636

/-- A commutative square with left edge `f` and right edge `g` has a diagonal filler. -/
def Lifts {A B X Y : Type*} [Group A] [Group B] [Group X] [Group Y]
    (f : A →* B) (g : X →* Y) : Prop :=
  ∀ (u : A →* X) (v : B →* Y), g.comp u = v.comp f →
    ∃ l : B →* X, l.comp f = u ∧ g.comp l = v

/-- Theorem 2.2, group cases 3, 4 and 6, of Masha Gavrilovich, *Formulating
basic notions of finite group theory via the lifting property*
(https://arxiv.org/abs/1906.01636). Right lifting against (1 → ℤ) detects
surjections, against (ℤ → 1) detects injections, and against abelianization
of the two-generator free group detects abelian groups via their terminal map. -/
theorem main :
    (∀ (G H : Type*) [Group G] [Group H] (f : G →* H),
      (Lifts (1 : PUnit →* Multiplicative ℤ) f ↔ Function.Surjective f) ∧
      (Lifts (1 : Multiplicative ℤ →* PUnit) f ↔ Function.Injective f)) ∧
    (∀ (G : Type*) [Group G],
      Lifts (Abelianization.of : FreeGroup Bool →* Abelianization (FreeGroup Bool))
        (1 : G →* PUnit) ↔ ∀ x y : G, x * y = y * x) := by
  sorry

end OMA.S_arxiv_1906_01636
