import Mathlib

namespace OMA.S_mo_464037

inductive Kind where
  | obj
  | fn (arity : ℕ)
  | rel (arity : ℕ)

inductive Var : List Kind → Kind → Type where
  | here {Γ k} : Var (k :: Γ) k
  | there {Γ k j} : Var Γ k → Var (j :: Γ) k

structure Vocab where
  Func : ℕ → Type
  Rel : ℕ → Type

inductive Term (L : Vocab) (Γ : List Kind) : Type where
  | var : Var Γ .obj → Term L Γ
  | sym {n : ℕ} : L.Func n → (Fin n → Term L Γ) → Term L Γ
  | app {n : ℕ} : Var Γ (.fn n) → (Fin n → Term L Γ) → Term L Γ

inductive Formula (L : Vocab) : List Kind → Type where
  | eqv {Γ} : Term L Γ → Term L Γ → Formula L Γ
  | pred {Γ n} : L.Rel n → (Fin n → Term L Γ) → Formula L Γ
  | predVar {Γ n} : Var Γ (.rel n) → (Fin n → Term L Γ) → Formula L Γ
  | conj {Γ} : Formula L Γ → Formula L Γ → Formula L Γ
  | disj {Γ} : Formula L Γ → Formula L Γ → Formula L Γ
  | all {Γ} (k : Kind) : Formula L (k :: Γ) → Formula L Γ
  | ex {Γ} (k : Kind) : Formula L (k :: Γ) → Formula L Γ

structure Interp (L : Vocab) (D : Type u) where
  func : ∀ {n}, L.Func n → (Fin n → D) → D
  rel : ∀ {n}, L.Rel n → (Fin n → D) → Prop

def Val (D : Type u) : Kind → Type u
  | .obj => D
  | .fn n => (Fin n → D) → D
  | .rel n => (Fin n → D) → Prop

abbrev Env (D : Type u) (Γ : List Kind) := ∀ {k}, Var Γ k → Val D k

def extend {D : Type u} {Γ k} (v : Val D k) (e : Env D Γ) : Env D (k :: Γ)
  | _, .here => v
  | _, .there i => e i

def Term.eval {L Γ D} (M : Interp L D) (e : Env D Γ) : Term L Γ → D
  | .var i => e i
  | .sym s ts => M.func s (fun i => (ts i).eval M e)
  | .app f ts => e f (fun i => (ts i).eval M e)

def Formula.holds {L D} (M : Interp L D) : {Γ : List Kind} → Formula L Γ → Env D Γ → Prop
  | _, .eqv s t, e => s.eval M e = t.eval M e
  | _, .pred r ts, e => M.rel r (fun i => (ts i).eval M e)
  | _, .predVar r ts, e => e r (fun i => (ts i).eval M e)
  | _, .conj p q, e => p.holds M e ∧ q.holds M e
  | _, .disj p q, e => p.holds M e ∨ q.holds M e
  | _, .all k p, e => ∀ v : Val D k, p.holds M (extend v e)
  | _, .ex k p, e => ∃ v : Val D k, p.holds M (extend v e)

def emptyEnv (D : Type u) : Env D [] := fun {_} i => nomatch i

def TrueIn {L D} (M : Interp L D) (p : Formula L []) : Prop :=
  p.holds M (emptyEnv D)

def Entails.{u} {L : Vocab} (T : Set (Formula L [])) (p : Formula L []) : Prop :=
  ∀ (D : Type u), Nonempty D → ∀ M : Interp L D, (∀ q ∈ T, TrueIn M q) → TrueIn M p

theorem main : ∀ (L : Vocab) (T : Set (Formula L [])) (p : Formula L []),
    Entails.{u} T p → ∃ S : Finset (Formula L []), ↑S ⊆ T ∧ Entails.{u} (↑S) p := by
  sorry

end OMA.S_mo_464037
