import Mathlib

/-!
# Solitaire versus competitive hypergraph chip firing

Source: Noah Schweber, MathOverflow 459435, 29 November 2023,
https://mathoverflow.net/questions/459435 . On a finite labelled vertex set,
store each two-element edge `(i,j)` with `i < j` once in `O`, and all larger
edges in `L`. A firing selects one recipient other than the firing vertex in
each incident edge. Firing is legal regardless of the chip counts.
`Solo` means a finite successful play; `Force` is reachability by a strategy
for the player choosing vertices. Its `step` constructor requires success
against every legal recipient choice. These are least inductive predicates
(no infinite losing branch qualifies).
-/
namespace OMA.S_mo_459435

abbrev V (n : ℕ) := Fin n
abbrev C (n : ℕ) := V n → ℤ

def unitChip {n : ℕ} (v : V n) : C n := fun z => if z = v then 1 else 0

def flow {n : ℕ} (O : Finset (V n × V n)) (a : C n) : C n :=
  ∑ e ∈ O, (a e.1 - a e.2) • (unitChip e.2 - unitChip e.1)

def Valid {n : ℕ} (L : Finset (Finset (V n))) (v : V n) (r : Finset (V n) → V n) :=
  ∀ e ∈ L, v ∈ e → r e ∈ e ∧ r e ≠ v

def move {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n)))
    (v : V n) (r : Finset (V n) → V n) : C n :=
  flow O (unitChip v) + ∑ e ∈ L, if v ∈ e then unitChip (r e) - unitChip v else 0

inductive Solo {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n))) : C n → Prop
  | stop (c) (h : ∀ z, 0 ≤ c z) : Solo O L c
  | step (c v r) (hr : Valid L v r) (h : Solo O L (c + move O L v r)) : Solo O L c

inductive Force {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n))) : C n → Prop
  | stop (c) (h : ∀ z, 0 ≤ c z) : Force O L c
  | step (c v) (h : ∀ r, Valid L v r → Force O L (c + move O L v r)) : Force O L c

theorem main : ∀ (n : ℕ) (O : Finset (V n × V n)) (L : Finset (Finset (V n))),
    (∀ e ∈ O, e.1 < e.2) → (∀ e ∈ L, 3 ≤ e.card) →
    ((∃ c, Solo O L c ∧ ¬ Force O L c) ↔ L.Nonempty) := by
  sorry

end OMA.S_mo_459435
