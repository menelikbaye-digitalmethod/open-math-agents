import Mathlib

/-! # NP-hardness of school scheduling with a fixed week
Source: https://mathoverflow.net/questions/326951

A conditional reduction hint (the school's actual constraints are not specified):
allow pairs of required subjects with overlapping student groups to conflict, and
teacher availability restrictions. Reduce graph 3-colourability. There is one
subject, dedicated teacher and dedicated room per vertex; each subject needs one
period. The conflict list is copied unchanged and the availability lists have
constant size, so the construction has linear size and takes linear copying time.
-/
namespace OMA.S_mo_326951

structure Instance (n : ℕ) where
  conflicts : List (Fin n × Fin n)
  available : Fin n → Fin 40 → Prop

/-- A true entry assigns a teacher, subject, period and room respectively. -/
def Feasible {n : ℕ} (I : Instance n) : Prop :=
  ∃ x : Fin n → Fin n → Fin 40 → Fin n → Bool,
    (∀ s, ∃! t, x s s t s = true) ∧
    (∀ a s t r, x a s t r = true → a = s ∧ r = s ∧ I.available a t) ∧
    (∀ e ∈ I.conflicts, ∀ t, ¬(x e.1 e.1 t e.1 = true ∧ x e.2 e.2 t e.2 = true))

def reduce {n : ℕ} (edges : List (Fin n × Fin n)) : Instance n :=
  ⟨edges, fun _ t => t.val < 3⟩

theorem main : ∀ (n : ℕ) (edges : List (Fin n × Fin n)),
    (∃ c : Fin n → Fin 3, ∀ e ∈ edges, c e.1 ≠ c e.2) ↔ Feasible (reduce edges) := by sorry
end OMA.S_mo_326951
