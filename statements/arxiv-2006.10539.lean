import Mathlib

/-!
# Restricted realizations and the logic of an image-finite frame

Thomas F. Icard and Joost J. Joosten, *Provability and Interpretability Logics with
Restricted Realizations*, Theorem 2.1.
https://arxiv.org/abs/2006.10539

The fragment is the modal language on a fixed family of named constants. If
provability of its sentences agrees with validity in a fixed model, every point
is definable in that model, and the frame is image-finite, the logic under all
realizations from the fragment equals the logic of the underlying frame.
-/

namespace OMA.S_arxiv_2006_10539

inductive Formula (α : Type*) where
  | atom : α → Formula α
  | bot : Formula α
  | imp : Formula α → Formula α → Formula α
  | box : Formula α → Formula α

def Formula.subst (σ : α → Formula κ) : Formula α → Formula κ
  | .atom p => σ p
  | .bot => .bot
  | .imp A B => .imp (A.subst σ) (B.subst σ)
  | .box A => .box (A.subst σ)

def Formula.truth (R : W → W → Prop) (V : α → W → Prop) : Formula α → W → Prop
  | .atom p, w => V p w
  | .bot, _ => False
  | .imp A B, w => A.truth R V w → B.truth R V w
  | .box A, w => ∀ v, R w v → A.truth R V v

def restrictedLogic (T : Formula κ → Prop) : Set (Formula α) :=
  {A | ∀ σ : α → Formula κ, T (A.subst σ)}

def frameLogic (R : W → W → Prop) : Set (Formula α) :=
  {A | ∀ V : α → W → Prop, ∀ w, A.truth R V w}

theorem main : ∀ {W α κ : Type*} (R : W → W → Prop)
    (trans : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (M : κ → W → Prop) (T : Formula κ → Prop)
    (agree : ∀ B, T B ↔ ∀ w, B.truth R M w)
    (finiteSuccessors : ∀ w, {v | R w v}.Finite)
    (definable : ∀ x, ∃ D : Formula κ, ∀ w, D.truth R M w ↔ w = x),
    (restrictedLogic T : Set (Formula α)) = frameLogic R := by
  sorry

end OMA.S_arxiv_2006_10539
