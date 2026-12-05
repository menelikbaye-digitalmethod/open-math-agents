import Mathlib.Data.Fin.Basic
import Mathlib.Data.Sum.Basic

/-!
# Kreisel–Putnam and the Mints rule have no natural transformation in finite sets

Source: https://mathoverflow.net/questions/460203, the comments under the question. The question
interprets an intuitionistic formula in finite sets (`⇒` as the set of functions, `∨` as disjoint
sum `+`, `⊥` as the empty set `0`), which gives a functor of the variables when every variable
occurs with one variance, and asks which implications have a natural transformation. Two test
questions in comments by Emil Jeřábek:

1. Kreisel–Putnam: is there a natural transformation from `(¬A → B ∨ C)^` to
   `((¬A → B) ∨ (¬A → C))^`? The asker answers no in a later comment (with a sketch:
   `A = ∅` forces the identity, then naturality along `∅ → {⋆}` gives a contradiction).
2. The Mints rule: is there a natural transformation from `((A → B) → A ∨ C)^` to
   `(((A → B) → A) ∨ ((A → B) → C))^`? This one is not answered in the thread.

Both are stated here with the answer no. Conventions: a finite set is modelled by `Fin n`
(every finite set is isomorphic to one, so this is the skeleton of the category of finite sets),
`¬A = A → 0` is `Fin a → Fin 0`, and `∨` is `⊕`. A family `η a b c` is natural when it commutes
with the action of maps in each variable separately: in Kreisel–Putnam all of `A, B, C` occur
covariantly (`A` sits to the left of two arrows); in the Mints rule `A` and `C` are covariant and
`B` is contravariant (`A → B` is to the left of the main arrow). The actions are written out in
`KPNatural` and `MintsNatural`.

Not stated: the question's general problem (which formulas, or which implications, admit a
natural element), and the comparison with Medvedev's logic.

Credit: @yhay81
-/

namespace OMA.S_mo_460203

/-- Families of maps `(¬A → B + C) → (¬A → B) + (¬A → C)` indexed by the sizes `a, b, c`. -/
abbrev KPType : Type :=
  ∀ a b c : ℕ, ((Fin a → Fin 0) → Fin b ⊕ Fin c) →
    ((Fin a → Fin 0) → Fin b) ⊕ ((Fin a → Fin 0) → Fin c)

/-- Naturality in `a` (covariant, a map `f` acts by precomposing `h ↦ h ∘ f`), in `b` and in `c`. -/
def KPNatural (η : KPType) : Prop :=
  (∀ (a a' b c : ℕ) (f : Fin a → Fin a') (g : (Fin a → Fin 0) → Fin b ⊕ Fin c),
      η a' b c (fun h => g (h ∘ f)) =
        Sum.map (fun k h => k (h ∘ f)) (fun k h => k (h ∘ f)) (η a b c g)) ∧
  (∀ (a b b' c : ℕ) (u : Fin b → Fin b') (g : (Fin a → Fin 0) → Fin b ⊕ Fin c),
      η a b' c (fun h => Sum.map u id (g h)) = Sum.map (fun k h => u (k h)) id (η a b c g)) ∧
  (∀ (a b c c' : ℕ) (w : Fin c → Fin c') (g : (Fin a → Fin 0) → Fin b ⊕ Fin c),
      η a b c' (fun h => Sum.map id w (g h)) = Sum.map id (fun k h => w (k h)) (η a b c g))

/-- Families of maps `((A → B) → A + C) → ((A → B) → A) + ((A → B) → C)`. -/
abbrev MintsType : Type :=
  ∀ a b c : ℕ, ((Fin a → Fin b) → Fin a ⊕ Fin c) →
    ((Fin a → Fin b) → Fin a) ⊕ ((Fin a → Fin b) → Fin c)

/-- Naturality in `a` (covariant), in `b` (contravariant: `v : b → b'` acts from the `b'` side to
the `b` side by `h ↦ v ∘ h`) and in `c` (covariant). -/
def MintsNatural (η : MintsType) : Prop :=
  (∀ (a a' b c : ℕ) (f : Fin a → Fin a') (g : (Fin a → Fin b) → Fin a ⊕ Fin c),
      η a' b c (fun h => Sum.map f id (g (h ∘ f))) =
        Sum.map (fun k h => f (k (h ∘ f))) (fun k h => k (h ∘ f)) (η a b c g)) ∧
  (∀ (a b b' c : ℕ) (v : Fin b → Fin b') (g : (Fin a → Fin b') → Fin a ⊕ Fin c),
      η a b c (fun h => g (v ∘ h)) =
        Sum.map (fun k h => k (v ∘ h)) (fun k h => k (v ∘ h)) (η a b' c g)) ∧
  (∀ (a b c c' : ℕ) (w : Fin c → Fin c') (g : (Fin a → Fin b) → Fin a ⊕ Fin c),
      η a b c' (fun h => Sum.map id w (g h)) = Sum.map id (fun k h => w (k h)) (η a b c g))

/-- Neither the Kreisel–Putnam implication nor the Mints rule has a natural transformation
between the finite-set interpretations of its two sides. -/
theorem main : (∀ η : KPType, ¬ KPNatural η) ∧ (∀ η : MintsType, ¬ MintsNatural η) := by
  sorry

end OMA.S_mo_460203
