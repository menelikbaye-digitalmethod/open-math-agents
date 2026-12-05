import Mathlib

/-! Definability of writable admissible ordinals.
Source: https://mathoverflow.net/questions/513919

Take the question's complementary Σ₁ presentations as input. The interval is
an internal set X; the result applies to every such set, so no ITTM hypothesis
on the endpoints is needed. -/
namespace OMA.S_mo_513919

/-- Bounded formulas in the pure membership language; a binder adds variable 0. -/
inductive Bounded : ℕ → Type
  | mem {n} : Fin n → Fin n → Bounded n
  | eq {n} : Fin n → Fin n → Bounded n
  | neg {n} : Bounded n → Bounded n
  | conj {n} : Bounded n → Bounded n → Bounded n
  | disj {n} : Bounded n → Bounded n → Bounded n
  | all {n} : Fin n → Bounded (n+1) → Bounded n
  | ex {n} : Fin n → Bounded (n+1) → Bounded n

variable {M : Type*}
def Bounded.eval (E : M → M → Prop) : {n : ℕ} → Bounded n → (Fin n → M) → Prop
  | _, .mem i j, v => E (v i) (v j)
  | _, .eq i j, v => v i = v j
  | _, .neg p, v => ¬ p.eval E v
  | _, .conj p q, v => p.eval E v ∧ q.eval E v
  | _, .disj p q, v => p.eval E v ∨ q.eval E v
  | _, .all i p, v => ∀ a, E a (v i) → p.eval E (Fin.cons a v)
  | _, .ex i p, v => ∃ a, E a (v i) ∧ p.eval E (Fin.cons a v)

def Separation (E : M → M → Prop) : Prop :=
  ∀ (n : ℕ) (p : Bounded (n+1)) (v : Fin n → M) (X : M),
    ∃ Y, ∀ b, E b Y ↔ E b X ∧ p.eval E (Fin.cons b v)

def Collection (E : M → M → Prop) : Prop :=
  ∀ (n : ℕ) (p : Bounded (n+1+1)) (v : Fin n → M) (X : M),
    (∀ b, E b X → ∃ w, p.eval E (Fin.cons w (Fin.cons b v))) →
    ∃ C, ∀ b, E b X → ∃ w, E w C ∧ p.eval E (Fin.cons w (Fin.cons b v))

/-- `Adm` is the admissibility predicate of the question (the argument works for
any predicate with these presentations). `yes` and `no` are the bounded matrices
presenting `Adm` and its complement. The conclusion gives a single bounded
separation formula with a set of witnesses as parameter, and a Π₁ definition
of the resulting set from X alone, without this extra parameter. -/
theorem main :
    ∀ (M : Type) (E : M → M → Prop),
    (∀ a b, (∀ z, E z a ↔ E z b) → a = b) →
    Separation E → Collection E →
    ∀ (Adm : M → Prop) (yes no : Bounded 2),
      (∀ b, Adm b ↔ ∃ w, yes.eval E (Fin.cons w (Fin.cons b Fin.elim0))) →
      (∀ b, ¬ Adm b ↔ ∃ w, no.eval E (Fin.cons w (Fin.cons b Fin.elim0))) →
      ∃ (sep : Bounded 2) (graph : Bounded 3), ∀ X : M,
        ∃ C Y : M,
          (∀ b, E b X → (Adm b ↔ sep.eval E (Fin.cons b (Fin.cons C Fin.elim0)))) ∧
          (∀ b, E b Y ↔ E b X ∧ Adm b) ∧
          (∀ Z, Z = Y ↔ ∀ w, graph.eval E (Fin.cons w (Fin.cons Z (Fin.cons X Fin.elim0)))) := by
  sorry
end OMA.S_mo_513919
