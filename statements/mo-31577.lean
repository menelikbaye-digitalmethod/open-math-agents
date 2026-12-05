import Mathlib

namespace OMA.S_mo_31577

abbrev Input := (n : ℕ) ×' SimpleGraph (Fin n)

def threeColorable : Set Input := {G | ∃ c : Fin G.1 → Fin 3,
  ∀ x y, G.2.Adj x y → c x ≠ c y}

/-- First-order formulas on ordered graphs expanded by finitely many relation symbols. -/
inductive FO {k : ℕ} (arity : Fin k → ℕ) : ℕ → Type where
  | eqv {v} (x y : Fin v) : FO arity v
  | lt {v} (x y : Fin v) : FO arity v
  | edge {v} (x y : Fin v) : FO arity v
  | rel {v} (i : Fin k) (args : Fin (arity i) → Fin v) : FO arity v
  | neg {v} : FO arity v → FO arity v
  | conj {v} : FO arity v → FO arity v → FO arity v
  | disj {v} : FO arity v → FO arity v → FO arity v
  | all {v} : FO arity (v+1) → FO arity v

def eval {k : ℕ} {arity : Fin k → ℕ} (G : Input)
    (R : (i : Fin k) → (Fin (arity i) → Fin G.1) → Prop) :
    {v : ℕ} → FO arity v → (Fin v → Fin G.1) → Prop
  | _, .eqv x y, σ => σ x = σ y
  | _, .lt x y, σ => σ x < σ y
  | _, .edge x y, σ => G.2.Adj (σ x) (σ y)
  | _, .rel i t, σ => R i (σ ∘ t)
  | _, .neg φ, σ => ¬ eval G R φ σ
  | _, .conj φ ψ, σ => eval G R φ σ ∧ eval G R ψ σ
  | _, .disj φ ψ, σ => eval G R φ σ ∨ eval G R ψ σ
  | _, .all φ, σ => ∀ a, eval G R φ (Fin.cases a σ)

/-- Existential second-order definability on finite ordered inputs (Fagin's theorem). -/
def InNP (L : Set Input) : Prop :=
  ∃ (k : ℕ) (arity : Fin k → ℕ) (φ : FO arity 0), ∀ G : Input,
    G ∈ L ↔ ∃ R : (i : Fin k) → (Fin (arity i) → Fin G.1) → Prop,
      eval G R φ Fin.elim0

def PromiseNP (yes no : Set Input) : Prop :=
  ∃ L, InNP L ∧ yes ⊆ L ∧ Disjoint L no

theorem main : ∀ NC : Set Input, threeColorable ⊂ NC →
    NC ∩ threeColorable = threeColorable ∧ InNP (NC ∩ threeColorable) ∧
    PromiseNP (NC ∩ threeColorable) (NC \ threeColorable) ∧
    ((∃ L, InNP L ∧ NC ∩ threeColorable = L ∧ NC \ threeColorable = Lᶜ) ↔
      NC = Set.univ) := by
  sorry

end OMA.S_mo_31577
