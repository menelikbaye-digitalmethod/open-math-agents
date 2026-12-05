import Mathlib

/-!
# Truth in a quantified reflection model depends on free variables

Ana de Almeida Borges and Joost J. Joosten, *Quantified Reflection Calculus
with one modality*, Remark 4.5.
https://arxiv.org/abs/2003.13651

In an adequate relational model of the quantified reflection calculus,
assignments that agree outside a set Γ give the same truth value to any
strictly positive formula whose free variables avoid Γ.
-/

namespace OMA.S_arxiv_2003_13651

inductive Formula (C : Type*) (S : ℕ → Type*) where
  | truth
  | atom {n : ℕ} : S n → (Fin n → ℕ ⊕ C) → Formula C S
  | conj : Formula C S → Formula C S → Formula C S
  | diamond : Formula C S → Formula C S
  | all : ℕ → Formula C S → Formula C S

structure Model (W D C : Type*) (S : ℕ → Type*) where
  access : W → W → Prop
  dom : W → Set D
  finite : ∀ w, (dom w).Finite
  included : ∀ {w v}, access w v → dom w ⊆ dom v
  transitive : ∀ {w v u}, access w v → access v u → access w u
  const : ∀ w, C → dom w
  concordant : ∀ {w v}, access w v → ∀ c, (const w c : D) = (const v c : D)
  rel : ∀ w {n}, S n → (Fin n → dom w) → Prop

def Formula.free {C : Type*} {S : ℕ → Type*} : Formula C S → Set ℕ
  | .truth => ∅
  | .atom _ ts => {x | ∃ i, ts i = .inl x}
  | .conj p q => p.free ∪ q.free
  | .diamond p => p.free
  | .all x p => p.free \ {x}

def Model.holds {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S) :
    Formula C S → (w : W) → (ℕ → M.dom w) → Prop
  | .truth, _, _ => True
  | .atom r ts, w, g => M.rel w r (fun i => (ts i).elim g (M.const w))
  | .conj p q, w, g => M.holds p w g ∧ M.holds q w g
  | .diamond p, w, g =>
      ∃ v, ∃ h : M.access w v, M.holds p v (fun x => ⟨g x, M.included h (g x).2⟩)
  | .all x p, w, g => ∀ d, M.holds p w (Function.update g x d)

theorem main : ∀ {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S)
    (w : W) (g h : ℕ → M.dom w) (Γ : Set ℕ) (p : Formula C S),
    (∀ x ∉ Γ, g x = h x) → Disjoint p.free Γ → (M.holds p w g ↔ M.holds p w h) := by
  sorry

end OMA.S_arxiv_2003_13651
