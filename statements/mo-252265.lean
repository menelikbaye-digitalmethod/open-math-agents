import Mathlib

/-! # Classifying space of algebraic groups
https://mathoverflow.net/questions/252265

The index poset of all standard parabolics has greatest element G. We prove the
terminal-index homotopy equivalence for every diagram of simplicial sets, hence
also for the singular complexes of the classifying spaces BP. -/

namespace OMA.S_mo_252265
open CategoryTheory Opposite

/-- n-simplices of the diagonal simplicial replacement (Bousfield-Kan hocolim). -/
abbrev Replacement (I : Type*) [PartialOrder I] (F : I ⥤ SSet)
    (n : SimplexCategory) :=
  Σ c : Fin (n.len + 1) →o I, (F.obj (c 0)).obj (op n)

/-- Simplicial operators of the diagonal replacement. -/
def restrict {I : Type*} [PartialOrder I] (F : I ⥤ SSet)
    {m n : SimplexCategory} (a : m ⟶ n) (x : Replacement I F n) :
    Replacement I F m :=
  ⟨x.1.comp a.toOrderHom,
    (F.map (homOfLE (x.1.monotone (Fin.zero_le (a.toOrderHom 0))))).app (op m)
      ((F.obj (x.1 0)).map a.op x.2)⟩

def augment {I : Type*} [PartialOrder I] [OrderTop I] (F : I ⥤ SSet)
    (n : SimplexCategory) (x : Replacement I F n) : (F.obj ⊤).obj (op n) :=
    (F.map (homOfLE (show x.1 0 ≤ (⊤ : I) from le_top))).app (op n) x.2

def includeTop {I : Type*} [PartialOrder I] [OrderTop I] (F : I ⥤ SSet)
    (n : SimplexCategory) (z : (F.obj ⊤).obj (op n)) : Replacement I F n :=
  ⟨⟨fun _ => ⊤, fun _ _ _ => le_rfl⟩, z⟩

/-- The canonical augmentation hocolim F → F(top) and terminal-chain section
are simplicial and inverse up to simplicial homotopy. A simplex of the homotopy
parameter Δ[1] is a monotone map [n] → [1]. -/
theorem main : ∀ (I : Type) [PartialOrder I] [OrderTop I] (F : I ⥤ SSet.{0}),
    (∀ (m n : SimplexCategory) (a : m ⟶ n) x, augment F m (restrict F a x) = (F.obj ⊤).map a.op (augment F n x)) ∧
    (∀ (m n : SimplexCategory) (a : m ⟶ n) z, restrict F a (includeTop F n z) = includeTop F m ((F.obj ⊤).map a.op z)) ∧
    (∀ n z, augment F n (includeTop F n z) = z) ∧
    ∃ H : ∀ n : SimplexCategory, (Fin (n.len + 1) →o Fin 2) →
        Replacement I F n → Replacement I F n,
      (∀ (m n : SimplexCategory) (a : m ⟶ n) t x,
        restrict F a (H n t x) = H m (t.comp a.toOrderHom) (restrict F a x)) ∧
      (∀ n x, H n ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ x = x) ∧
      (∀ n x, H n ⟨fun _ => 1, fun _ _ _ => le_rfl⟩ x = includeTop F n (augment F n x)) := by
  sorry
end OMA.S_mo_252265
