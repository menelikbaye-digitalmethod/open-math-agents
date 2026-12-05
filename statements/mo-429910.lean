import Mathlib

namespace OMA.S_mo_429910

universe u

/-- First-order syntax for a finite list of binary relation symbols, with
    de Bruijn variables. Unique existence is an ordinary definable quantifier. -/
inductive Form (r : ℕ) : ℕ → Type where
  | bot {n} : Form r n
  | eqv {n} (i j : Fin n) : Form r n
  | rel {n} (s : Fin r) (i j : Fin n) : Form r n
  | imp {n} (p q : Form r n) : Form r n
  | conj {n} (p q : Form r n) : Form r n
  | all {n} (p : Form r (n+1)) : Form r n
  | unique {n} (p : Form r (n+1)) : Form r n

/-- Interpreting each symbol by a setoid is the same as conjoining the
    equivalence-relation axioms for that symbol to the sentence. -/
def holds {X : Type u} {r : ℕ} (R : Fin r → Setoid X) :
    {n : ℕ} → Form r n → (Fin n → X) → Prop
  | _, .bot, _ => False
  | _, .eqv i j, v => v i = v j
  | _, .rel s i j, v => (R s).r (v i) (v j)
  | _, .imp p q, v => holds R p v → holds R q v
  | _, .conj p q, v => holds R p v ∧ holds R q v
  | _, .all p, v => ∀ x, holds R p (Fin.cases x v)
  | _, .unique p, v => ∃! x, holds R p (Fin.cases x v)

abbrev Models (X : Type u) {r : ℕ} (p : Form r 0) :=
  {R : Fin r → Setoid X // holds R p Fin.elim0}

def isomorphism (X : Type u) {r : ℕ} (p : Form r 0) : Setoid (Models X p) where
  r A B := ∃ e : X ≃ X, ∀ s i j, (A.val s).r i j ↔ (B.val s).r (e i) (e j)
  iseqv := {
    refl := fun _ => ⟨Equiv.refl _, fun _ _ _ => Iff.rfl⟩
    symm := by
      rintro A B ⟨e,h⟩
      exact ⟨e.symm, fun s i j => by simpa using (h s (e.symm i) (e.symm j)).symm⟩
    trans := by
      rintro A B C ⟨e,h⟩ ⟨f,g⟩
      exact ⟨e.trans f, fun s i j => (h s i j).trans (g s (e i) (e j))⟩ }

abbrev Species (X : Type u) {r : ℕ} (p : Form r 0) := Quotient (isomorphism X p)

def leTypes (A B : Type u) : Prop := Nonempty (A ↪ B)

def reflects (X : Type u) (F : Filter ℕ) : Prop :=
  ∀ {r s : ℕ} (p : Form r 0) (q : Form s 0),
    leTypes (Species X p) (Species X q) ↔
      {n | leTypes (Species (Fin n) p) (Species (Fin n) q)} ∈ F

/-- The reflection principle whose consistency with ZF and with ZF+BPI is
    asked about. Its negation follows by a contradiction valid already in ZF. -/
theorem main : ∀ (F : Filter ℕ), F.NeBot → F ≤ Filter.cofinite →
    ∃ X : Type u, Infinite X ∧ reflects X F := by sorry

end OMA.S_mo_429910
