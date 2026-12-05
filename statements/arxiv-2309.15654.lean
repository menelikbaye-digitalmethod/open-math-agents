import Mathlib

/-!
# Attainment of oligomorphic valued constraint costs

Manuel Bodirsky, Žaneta Semanišinová, and Carsten Lutz,
*The Complexity of Resilience Problems via Valued Constraint Satisfaction*, Lemma 3.3.
https://arxiv.org/abs/2309.15654
On a nonempty countable domain, an oligomorphic automorphism group makes every finite
sum of atomic costs attain its infimum. The costs are rational or infinite, and the
atoms include valued equality and the empty relation.
-/

namespace OMA.S_arxiv_2309_15654

inductive Atom {S : Type*} (arity : S → ℕ) (n : ℕ)
  | relation (r : S) (vars : Fin (arity r) → Fin n)
  | equal (i j : Fin n)
  | empty (i : Fin n)

noncomputable def atomicCost {S C : Type*} {arity : S → ℕ} {n : ℕ}
    (value : (r : S) → (Fin (arity r) → C) → WithTop ℚ)
    (a : Fin n → C) : Atom arity n → WithTop ℚ
  | .relation r vars => value r (a ∘ vars)
  | .equal i j => by
      classical
      exact if a i = a j then 0 else ⊤
  | .empty _ => ⊤

def Preserves {S C : Type*} {arity : S → ℕ}
    (value : (r : S) → (Fin (arity r) → C) → WithTop ℚ) (e : Equiv.Perm C) : Prop :=
  ∀ r a, value r (e ∘ a) = value r a

def tupleOrbits {S C : Type*} {arity : S → ℕ}
    (value : (r : S) → (Fin (arity r) → C) → WithTop ℚ) (n : ℕ) : Setoid (Fin n → C) where
  r a b := ∃ e : Equiv.Perm C, Preserves value e ∧ e ∘ a = b
  iseqv := by
    refine ⟨fun a => ⟨Equiv.refl C, fun _ _ => rfl, rfl⟩, ?_, ?_⟩
    · rintro a b ⟨e, he, rfl⟩
      refine ⟨e.symm, fun r x => ?_, funext fun i => e.symm_apply_apply (a i)⟩
      simpa [Function.comp_def] using (he r (e.symm ∘ x)).symm
    · rintro a b c ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
      exact ⟨e.trans f, fun r x => (hf r (e ∘ x)).trans (he r x), rfl⟩

theorem main :
    ∀ {S C : Type*} [Finite S] [Countable C] [Nonempty C]
    (arity : S → ℕ) (value : (r : S) → (Fin (arity r) → C) → WithTop ℚ)
    (oligomorphic : ∀ n, Finite (Quotient (tupleOrbits value n)))
    (n m : ℕ) (atoms : Fin m → Atom arity n),
    ∃ a : Fin n → C,
      IsLeast (Set.range fun b : Fin n → C => ∑ i, atomicCost value b (atoms i))
        (∑ i, atomicCost value a (atoms i)) := by
  sorry

end OMA.S_arxiv_2309_15654
