import Mathlib

/-!
Source: https://mathoverflow.net/questions/388671

To find square roots of a finite function f, make a graph of candidate
assignments x ↦ y. Adjacent assignments have different sources and agree
with f wherever their composition is specified. The cliques of size |S|
are in bijection with the square roots of f.
-/

namespace OMA.S_mo_388671

def Assignment {S : Type*} (f : S → S) :=
  { p : S × S // p.2 = p.1 → f p.1 = p.1 }

def compatibility {S : Type*} (f : S → S) : SimpleGraph (Assignment f) where
  Adj p q :=
    p.val.1 ≠ q.val.1 ∧
      (p.val.2 = q.val.1 → q.val.2 = f p.val.1) ∧
      (q.val.2 = p.val.1 → p.val.2 = f q.val.1)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Represents {S : Type*} {f : S → S} (c : Finset (Assignment f)) (g : S → S) : Prop :=
  ∀ p : Assignment f, p ∈ c ↔ g p.val.1 = p.val.2

theorem main :
    ∀ (S : Type) [Fintype S] (f : S → S),
      (∀ (g : S → S), (∀ x, g (g x) = f x) →
        ∃ c, (compatibility f).IsNClique (Fintype.card S) c ∧ Represents c g) ∧
      (∀ c : Finset (Assignment f), (compatibility f).IsNClique (Fintype.card S) c →
        ∃! g : S → S, (∀ x, g (g x) = f x) ∧ Represents c g) := by sorry

end OMA.S_mo_388671
