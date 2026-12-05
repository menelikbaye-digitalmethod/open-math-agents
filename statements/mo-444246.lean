import Mathlib

/-! # Cataland: Facets and partition polynomials of cluster complexes
Source: https://mathoverflow.net/questions/444246

Two polygon-model drawing atlases. Vertex numbers are in cyclic order on a
regular polygon; a label is drawn as the straight chord with the listed
endpoints. A panel draws the chords of one facet. Its subpanels give all the
lower faces, with the same chord labels identifying faces across panels.
-/
namespace OMA.S_mo_444246

def admissible (m p : ℕ) (d : Fin p × Fin p) : Prop :=
  d.1.val + 1 < d.2.val ∧ d.2.val + 1 < d.1.val + p ∧
  (d.2.val - d.1.val) % m = 1 % m

def crosses {p : ℕ} (d e : Fin p × Fin p) : Prop :=
  (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2) ∨
  (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2)

instance (m p) (d : Fin p × Fin p) : Decidable (admissible m p d) := by
  unfold admissible; infer_instance

instance {p} (d e : Fin p × Fin p) : Decidable (crosses d e) := by
  unfold crosses; infer_instance

def face {k p : ℕ} (drawing : Fin k → Fin p × Fin p) (s : Finset (Fin k)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ¬ crosses (drawing i) (drawing j)

instance {k p} (drawing : Fin k → Fin p × Fin p) (s : Finset (Fin k)) :
    Decidable (face drawing s) := by unfold face; infer_instance

def touches {p : ℕ} (d : Fin p × Fin p) (v : Fin p) : Prop := d.1 = v ∨ d.2 = v

instance {p} (d : Fin p × Fin p) (v : Fin p) : Decidable (touches d v) := by
  unfold touches; infer_instance

def hex : Fin 9 → Fin 6 × Fin 6 :=
  ![(0,2), (1,3), (2,4), (3,5), (0,4), (1,5), (0,3), (1,4), (2,5)]

def oct : Fin 8 → Fin 8 × Fin 8 :=
  ![(0,3), (1,4), (2,5), (3,6), (4,7), (0,5), (1,6), (2,7)]

def central : Finset (Finset (Fin 9)) := {{0,2,4}, {1,3,5}}
def fans : Finset (Finset (Fin 9)) := {{0,4,6}, {1,3,6}, {1,5,7}, {2,4,7}, {0,2,8}, {3,5,8}}
def zigzags : Finset (Finset (Fin 9)) := {{0,3,6}, {1,4,6}, {1,4,7}, {2,5,7}, {2,5,8}, {0,3,8}}

def joined : Finset (Finset (Fin 8)) := {{0,3}, {1,4}, {2,5}, {3,6}, {4,7}, {0,5}, {1,6}, {2,7}}
def separated : Finset (Finset (Fin 8)) := {{0,4}, {1,5}, {2,6}, {3,7}}

/-- The full face incidence of the type A₃ ordinary cluster complex and of
 the type A₂ two-generalized cluster complex, in their polygon models. The
 maximal panels are grouped by geometric features of their chord drawings. -/
theorem main :
    Function.Injective hex ∧ Function.Injective oct ∧
    (∀ d, admissible 1 6 d ↔ ∃ i, hex i = d) ∧
    (∀ d, admissible 2 8 d ↔ ∃ i, oct i = d) ∧
    (∀ s, face hex s ↔ ∃ t ∈ central ∪ fans ∪ zigzags, s ⊆ t) ∧
    (∀ s, face oct s ↔ ∃ t ∈ joined ∪ separated, s ⊆ t) ∧
    (∀ s, s ∈ central ↔ face hex s ∧ s.card = 3 ∧ (∀ i ∈ s, i.val < 6)) ∧
    (∀ s, s ∈ fans ↔ face hex s ∧ s.card = 3 ∧ (∃ v, ∀ i ∈ s, touches (hex i) v)) ∧
    (∀ s, s ∈ zigzags ↔ face hex s ∧ s.card = 3 ∧ (∃ i ∈ s, 6 ≤ i.val) ∧
      ¬ (∃ v, ∀ i ∈ s, touches (hex i) v)) ∧
    (∀ s, s ∈ joined ↔ face oct s ∧ s.card = 2 ∧ (∃ v, ∀ i ∈ s, touches (oct i) v)) ∧
    (∀ s, s ∈ separated ↔ face oct s ∧ s.card = 2 ∧ ¬ (∃ v, ∀ i ∈ s, touches (oct i) v)) := by sorry
end OMA.S_mo_444246
