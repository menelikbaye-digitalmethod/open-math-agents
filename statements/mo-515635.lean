import Mathlib
/-! # Is there a general framework/definition for extended FO by recursively defined predicates?
https://mathoverflow.net/questions/515635 -/
namespace OMA.S_mo_515635
open FirstOrder

def Ext (L : FirstOrder.Language) (P : ℕ → Type*) : FirstOrder.Language :=
  ⟨L.Functions, fun n => Sum (L.Relations n) (P n)⟩
abbrev State (P : ℕ → Type*) (M : Type*) := (n : ℕ) → P n → (Fin n → M) → Prop
def expand {L : FirstOrder.Language} {P : ℕ → Type*} {M : Type*} [L.Structure M] (s : State P M) : (Ext L P).Structure M where
  funMap := FirstOrder.Language.Structure.funMap (L := L)
  RelMap := fun {n} r => Sum.elim (FirstOrder.Language.Structure.RelMap (L := L)) (s n) r
abbrev Rules (L : FirstOrder.Language) (P : ℕ → Type*) := (n : ℕ) → P n → (Ext L P).Formula (Fin n)
def update {L : FirstOrder.Language} {P : ℕ → Type*} {M : Type*} [L.Structure M] (φ : Rules L P) (s : State P M) : State P M :=
  letI := expand (L := L) s
  fun n r v => (φ n r).Realize v
noncomputable def partialFP {A : Type*} [LE A] [OrderBot A] (F : A → A) : A := by
  classical
  exact if h : ∃ n : ℕ, F (F^[n] ⊥) = F^[n] ⊥ then F^[h.choose] ⊥ else ⊥
def edgeStep {M : Type*} (E : M → M → Prop) (s : M → M → Prop) (x z : M) := E x z ∨ ∃ y, s x y ∧ E y z

theorem main :
  (∀ (L : FirstOrder.Language) (P : ℕ → Type*) (M : Type*) [L.Structure M] (φ : Rules L P),
    let F := update (M := M) φ
    (Monotone F → ∃ s, F s = s ∧ ∀ t, F t ≤ t → s ≤ t) ∧
    (∀ n : ℕ, F (F^[n] ⊥) = F^[n] ⊥ → partialFP F = F^[n] ⊥) ∧
    ((¬ ∃ n : ℕ, F (F^[n] ⊥) = F^[n] ⊥) → partialFP F = ⊥)) ∧
  (∀ (M : Type*) (E : M → M → Prop), edgeStep E (Relation.TransGen E) = Relation.TransGen E ∧
    ∀ s, edgeStep E s ≤ s → Relation.TransGen E ≤ s) ∧
  (∀ (A : Type*) (step : (n : ℕ) → ((i : Fin n) → A) → A), ∃! s : ℕ → A, ∀ n, s n = step n (fun i => s i)) := by sorry
end OMA.S_mo_515635
