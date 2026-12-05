import Mathlib

namespace OMA.S_arxiv_2505_17325

structure Palette where
  colorCount : ℕ
  positive : 0 < colorCount
  allowed : Fin colorCount → Fin colorCount → Fin colorCount → Prop

abbrev Palette.Color (P : Palette) := Fin P.colorCount

def Colorable {n : ℕ} (E : Finset (Finset (Fin n))) (P : Palette) : Prop :=
  ∃ (order : Equiv.Perm (Fin n)) (color : Fin n → Fin n → P.Color),
    ∀ i j k : Fin n, i < j → j < k → {order i, order j, order k} ∈ E →
      P.allowed (color i j) (color i k) (color j k)

def SymmetricAllowed (P : Palette) (x y z : P.Color × Bool) : Prop :=
  ∃ a b c : P.Color, P.allowed a b c ∧
    ((x, y, z) = ((a, false), (b, false), (c, false)) ∨
     (x, y, z) = ((a, true), (c, false), (b, false)) ∨
     (x, y, z) = ((b, false), (a, false), (c, true)) ∨
     (x, y, z) = ((b, true), (c, true), (a, false)) ∨
     (x, y, z) = ((c, false), (a, true), (b, true)) ∨
     (x, y, z) = ((c, true), (b, true), (a, true)))

abbrev ProductColor {r : ℕ} (P : Fin r → Palette) (q : Fin r) :=
  {f : (i : Fin r) → (P i).Color × Bool // (f q).2 = false}

def ProductAllowed {r : ℕ} (P : Fin r → Palette) (q : Fin r)
    (x y z : ProductColor P q) : Prop :=
  (P q).allowed (x.val q).1 (y.val q).1 (z.val q).1 ∧
    ∀ i : Fin r, i ≠ q → SymmetricAllowed (P i) (x.val i) (y.val i) (z.val i)

def HasHom {r : ℕ} (P : Fin r → Palette) (q : Fin r) (Q : Palette)
    (reverse : Bool) : Prop :=
  ∃ h : ProductColor P q → Q.Color, ∀ x y z : ProductColor P q,
    ProductAllowed P q x y z →
      if reverse then Q.allowed (h z) (h y) (h x) else Q.allowed (h x) (h y) (h z)

/-- Corollary 17 on the separation of two families of palettes. -/
theorem main :
    ∀ (r s : ℕ), 0 < r → ∀ (P : Fin r → Palette) (Q : Fin s → Palette),
      (∃ (n : ℕ) (E : Finset (Finset (Fin n))),
        (∀ e ∈ E, e.card = 3) ∧
        (∀ i : Fin r, Colorable E (P i)) ∧
        (∀ j : Fin s, ¬ Colorable E (Q j))) ↔
      (∀ (q : Fin r) (j : Fin s), ¬ HasHom P q (Q j) false ∧ ¬ HasHom P q (Q j) true) := by
  sorry

end OMA.S_arxiv_2505_17325
