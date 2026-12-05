import Mathlib

/-!
# Crowned sections of horizon two are nice

Frank a Campo, *A recursive approach for the determination of the nice
sections of width three which have a 4-crown stack as retract*, Proposition 4.1.
https://arxiv.org/abs/2510.05640

Use independent labels on the three points of each level. Between consecutive
levels the matching, or the missing matching in a six-crown, can be labeled
by equality. At a level distance of at least two every pair is comparable.
The first and last adjacent pairs are crowns. Niceness says that no point
has a unique upper cover or a unique lower cover.
-/

namespace OMA.S_arxiv_2510_05640

abbrev Point (n : ℕ) := Fin (n + 1) × Fin 3

def sectionLT {n : ℕ} (crown : ℕ → Bool) (x y : Point n) : Prop :=
  x.1.val + 2 ≤ y.1.val ∨
    x.1.val + 1 = y.1.val ∧
      if crown x.1.val then x.2 ≠ y.2 else x.2 = y.2

def Covers {n : ℕ} (crown : ℕ → Bool) (x y : Point n) : Prop :=
  sectionLT crown x y ∧ ¬ ∃ z, sectionLT crown x z ∧ sectionLT crown z y

theorem main : ∀ (n : ℕ) (crown : ℕ → Bool), 2 ≤ n →
    crown 0 = true → crown (n - 1) = true →
    (∀ x : Point n, ¬ ∃! y, Covers crown x y) ∧
    (∀ x : Point n, ¬ ∃! y, Covers crown y x) := by
  sorry

end OMA.S_arxiv_2510_05640
