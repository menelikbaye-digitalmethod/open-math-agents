import Mathlib

namespace OMA.S_mo_346466

variable {n m : ℕ}

def Side (s : Finset (Fin n)) : Prop := s.Nonempty ∧ ∃ x, x ∉ s

def Endpoint (a b : Fin m → Fin n) (e : Fin m) (v : Fin n) : Prop :=
  v = a e ∨ v = b e

def Strong (a b h : Fin m → Fin n) (F : Finset (Fin m)) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun u v =>
    ∃ e ∈ F, Endpoint a b e u ∧ u ≠ h e ∧ h e = v) x y

def internalCount (a b : Fin m → Fin n) (F : Finset (Fin m)) (s : Finset (Fin n)) : ℕ :=
  (F.filter fun e => a e ∈ s ∧ b e ∈ s).card

abbrev Slot (d : Fin n → ℕ) := (v : Fin n) × Fin (d v)

def capacity (d : Fin n → ℕ) (s : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun z : Slot d => z.1 ∈ s).card

def Allowed (a b : Fin m → Fin n) (d : Fin n → ℕ) (e : Fin m) (v : Fin n) : Prop :=
  Endpoint a b e v ∧ ∃ s, Side s ∧
    capacity d s - (if v ∈ s then 1 else 0) ≤ internalCount a b (Finset.univ.erase e) s

noncomputable def availableSlots (a b : Fin m → Fin n) (d : Fin n → ℕ)
    (I : Finset (Fin m)) : Finset (Slot d) := by
  classical
  exact Finset.univ.filter fun z => ∃ e ∈ I, Allowed a b d e z.1

theorem main : ∀ (n m : ℕ) (a b : Fin m → Fin n),
    (∀ e, a e < b e) → Function.Injective (fun e => (a e, b e)) →
    ((∃ h : Fin m → Fin n, (∀ e, Endpoint a b e (h e)) ∧ Strong a b h Finset.univ ∧
        ∀ e, ¬ Strong a b h (Finset.univ.erase e)) ↔
      ∃ d : Fin n → ℕ, Fintype.card (Slot d) = m ∧
        (∀ s, Side s → internalCount a b Finset.univ s < capacity d s) ∧
        ∀ I, I.card ≤ (availableSlots a b d I).card) := by
  sorry

end OMA.S_mo_346466
