import Mathlib

/-!
# Complements of strong graph products

Source: https://mathoverflow.net/questions/241536 (Shahrooz Janbaz).

The question asks for infinitely many pairs of finite graphs with edges
for which complementing a product is isomorphic to complementing the
first factor before taking the product. We use the strong product named
in the question. Unbounded pair orders express infinitude up to
isomorphism, since each bound leaves only finitely many simple graphs.
-/

namespace OMA.S_mo_241536

/-- Distinct pairs are adjacent when in each coordinate the entries are
equal or adjacent in the corresponding factor. -/
def StrongProduct {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ G.Adj p.1 q.1) ∧ (p.2 = q.2 ∨ H.Adj p.2 q.2)
  symm := ⟨by
    intro p q h
    exact ⟨Ne.symm h.1, h.2.1.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ G.symm.symm p.1 q.1),
      h.2.2.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ H.symm.symm p.2 q.2)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem main :
    ∀ N : ℕ, ∃ (V W : Type) (fV : Fintype V) (fW : Fintype W)
      (G : SimpleGraph V) (H : SimpleGraph W),
      N < max (@Fintype.card V fV) (@Fintype.card W fW) ∧
      (∃ u v, G.Adj u v) ∧ (∃ u v, H.Adj u v) ∧
      Nonempty ((StrongProduct G H)ᶜ ≃g StrongProduct Gᶜ H) := by
  sorry

end OMA.S_mo_241536
