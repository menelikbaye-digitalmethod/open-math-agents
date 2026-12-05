import Mathlib
/-! # Fong's Causal Theories: is the causal category also a bimonad?
https://mathoverflow.net/questions/282181 -/
namespace OMA.S_mo_282181

def atom {V : Type} (v : V) : Multiset V := {v}
def subst {V W : Type} (s : Multiset V) (f : V → Multiset W) := s.bind f

/-- Singleton insertion and unordered substitution satisfy the Kleisli monad laws on Set.
There is no natural counit for this same endofunctor, even on nonempty sets. -/
theorem main :
    (∀ (V W : Type) (v : V) (f : V → Multiset W), subst (atom v) f = f v) ∧
    (∀ (V : Type) (s : Multiset V), subst s atom = s) ∧
    (∀ (V W U : Type) (s : Multiset V) (f : V → Multiset W) (g : W → Multiset U),
      subst (subst s f) g = subst s (fun x => subst (f x) g)) ∧
    ¬ ∃ ε : (V : Type) → [Nonempty V] → Multiset V → V,
      ∀ (V W : Type) [Nonempty V] [Nonempty W] (f : V → W) (s : Multiset V),
        ε W (s.map f) = f (ε V s) := by sorry
end OMA.S_mo_282181
