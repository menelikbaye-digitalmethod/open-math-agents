import Mathlib

/-!
# Direct products of hom-incomparable graph cores

Source: https://mathoverflow.net/questions/203291
Credit: @leyanpan

This states the definite sufficiency question in the post. A common direct
factor is taken in the structural sense, up to graph isomorphism, as in
the author's discussion at https://cleare.st/math/graph-homs-and-cores.
We allow loops in the factorization category mentioned there. The two
input graphs and their direct product are simple graphs.
-/

namespace OMA.S_mo_203291

/-- In a finite graph an injective endomorphism is an automorphism. -/
def IsCore {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ f : G →g G, Function.Injective f

/-- Adjacency in the direct product requires adjacency in both factors. -/
def directProduct {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj u v := G.Adj u.1 v.1 ∧ H.Adj u.2 v.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun u h => G.loopless.irrefl u.1 h.1⟩

/-- The symmetric relation R occurs as a direct factor of G. -/
def HasDirectFactor {n a : ℕ} (G : SimpleGraph (Fin n)) (R : Fin a → Fin a → Prop) :
    Prop :=
  ∃ (b : ℕ) (S : Fin b → Fin b → Prop) (e : Fin n ≃ Fin a × Fin b),
    Std.Symm S ∧
      ∀ u v, G.Adj u v ↔ R (e u).1 (e v).1 ∧ S (e u).2 (e v).2

def DirectCoprime {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    Prop :=
  ¬ ∃ (a : ℕ) (R : Fin a → Fin a → Prop),
    1 < a ∧ Std.Symm R ∧ HasDirectFactor G R ∧ HasDirectFactor H R

theorem main :
    ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
      IsCore G → IsCore H → ¬ Nonempty (G →g H) → ¬ Nonempty (H →g G) →
        DirectCoprime G H → IsCore (directProduct G H) := by
  sorry

end OMA.S_mo_203291
