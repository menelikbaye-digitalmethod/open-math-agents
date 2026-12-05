import Mathlib

/-!
# Duality of singular-height and regular-segment morphisms

Christoph Dorn, *Associative n-categories*, Lemma 2.1.2.10.
https://arxiv.org/abs/1812.10586

Index the singular heights and regular segments of an interval separately,
starting each index at zero. The ambidexterity condition (2.1.2.8) then
characterizes the regular dual by comparing a singular index with a regular
index. The mutually inverse hom-set correspondences preserve identities
and reverse composition, expressing the stated identity-on-objects isomorphism.
-/

namespace OMA.S_arxiv_1812_10586

abbrev Singular (m n : ℕ) := Fin m →o Fin n

abbrev Regular (m n : ℕ) :=
  { g : Fin (m + 1) →o Fin (n + 1) // g 0 = 0 ∧ g (Fin.last m) = Fin.last n }

def IsDual {m n : ℕ} (f : Singular m n) (g : Regular n m) : Prop :=
  ∀ (i : Fin m) (j : Fin (n + 1)), (f i).val < j.val ↔ i.val < (g.val j).val

def regularId (m : ℕ) : Regular m m :=
  ⟨OrderHom.id, rfl, rfl⟩

def regularComp {m n k : ℕ} (g : Regular n m) (h : Regular k n) : Regular k m :=
  ⟨g.val.comp h.val, by
    change g.val (h.val 0) = 0
    rw [h.property.1, g.property.1], by
    change g.val (h.val (Fin.last k)) = Fin.last m
    rw [h.property.2, g.property.2]⟩

theorem main :
    (∀ m n, ∀ f : Singular m n, ∃! g : Regular n m, IsDual f g) ∧
    (∀ m n, ∀ g : Regular n m, ∃! f : Singular m n, IsDual f g) ∧
    (∀ m, IsDual (OrderHom.id : Singular m m) (regularId m)) ∧
    (∀ {m n k} {f : Singular m n} {g : Regular n m}
      {f' : Singular n k} {g' : Regular k n},
      IsDual f g → IsDual f' g' → IsDual (f'.comp f) (regularComp g g')) := by
  sorry

end OMA.S_arxiv_1812_10586
