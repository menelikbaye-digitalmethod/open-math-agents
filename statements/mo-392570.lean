import Mathlib

namespace OMA.S_mo_392570

def upTopology {A : Type*} (r : A → A → Prop) : TopologicalSpace A where
  IsOpen U := ∀ x ∈ U, ∀ y, r x y → y ∈ U
  isOpen_univ := by simp
  isOpen_inter := by rintro s t hs ht x ⟨hx, hy⟩ y h; exact ⟨hs x hx y h, ht x hy y h⟩
  isOpen_sUnion := by rintro S h x ⟨s, hs, hx⟩ y hxy; exact ⟨s, hs, h s hs x hx y hxy⟩

def leftRel (i j : Fin 5) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 4 ∧ j = 3)

def rightRel (i j : Fin 3) : Prop := (i = 0 ∨ i = 2) ∧ j = 1

def collapse (i : Fin 5) : Fin 3 := if i = 0 then 0 else if i = 4 then 2 else 1

def lifts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  letI : TopologicalSpace (Fin 5) := upTopology leftRel
  letI : TopologicalSpace (Fin 3) := upTopology rightRel
  ∀ (u : X → Fin 5) (v : Y → Fin 3), Continuous u → Continuous v →
    collapse ∘ u = v ∘ f →
    ∃ l : Y → Fin 5, Continuous l ∧ l ∘ f = u ∧ collapse ∘ l = v

theorem main :
    ∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → (Topology.IsClosedEmbedding f ∧ NormalSpace Y ∧ T2Space Y ↔ lifts f) := by
  sorry

end OMA.S_mo_392570
