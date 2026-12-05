import Mathlib

/-!
# Failure of Łoś-Tarski preservation in an equality-free prefix fragment
Source: https://mathoverflow.net/questions/419105
Use the relational signature with just one unary predicate and the prenex prefix
fragment whose prefixes are subsequences of ∀∃. Its existential sentences have
at most one bound variable. Structures are nonempty, with induced embeddings.
-/
namespace OMA.S_mo_419105

inductive Matrix (V : Type) where
  | atom : V → Matrix V
  | top : Matrix V
  | neg : Matrix V → Matrix V
  | conj : Matrix V → Matrix V → Matrix V

def Matrix.holds {V A : Type} (P : A → Prop) (s : V → A) : Matrix V → Prop
  | .atom v => P (s v)
  | .top => True
  | .neg f => ¬ f.holds P s
  | .conj f g => f.holds P s ∧ g.holds P s

inductive Sentence where
  | closed : Matrix Empty → Sentence
  | all : Matrix Unit → Sentence
  | ex : Matrix Unit → Sentence
  | allEx : Matrix Bool → Sentence

def Sentence.holds {A : Type} (P : A → Prop) : Sentence → Prop
  | .closed f => f.holds P Empty.elim
  | .all f => ∀ x, f.holds P (fun _ => x)
  | .ex f => ∃ x, f.holds P (fun _ => x)
  | .allEx f => ∀ x, ∃ y, f.holds P (fun b => if b then y else x)

def Sentence.existential : Sentence → Prop
  | .closed _ | .ex _ => True
  | _ => False

theorem main : ∃ φ : Sentence,
    (∀ (A B : Type) [Nonempty A] [Nonempty B] (P : A → Prop) (Q : B → Prop)
      (i : A ↪ B), (∀ a, P a ↔ Q (i a)) → φ.holds P → φ.holds Q) ∧
    ¬ ∃ ψ : Sentence, ψ.existential ∧
      ∀ (A : Type) [Nonempty A] (P : A → Prop), φ.holds P ↔ ψ.holds P := by
  sorry

end OMA.S_mo_419105
