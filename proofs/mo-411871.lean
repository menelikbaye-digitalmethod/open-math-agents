import OMAStatements.S_mo_411871
import Mathlib
open OMA.S_mo_411871

theorem OMA.solution : type_of% @OMA.S_mo_411871.main := by
 classical
 intro n hn f hf
 constructor
 · intro h L c a b hab
   let A : Set (E n) := {x | L x < c}
   let B : Set (E n) := {x | c ≤ L x}
   let P : Finset (Set (E n)) := {A,B}
   have hp : Partition P := by
     constructor
     · intro S hS
       simp only [P, Finset.mem_insert, Finset.mem_singleton] at hS
       rcases hS with rfl | rfl
       · exact Cell.lt L c
       · exact Cell.ge L c
     · intro x
       by_cases hx : L x < c
       · refine ⟨A, ⟨by simp [P], hx⟩, ?_⟩
         rintro S ⟨hs, hm⟩
         simp only [P, Finset.mem_insert, Finset.mem_singleton] at hs
         rcases hs with rfl | rfl
         · rfl
         · exact False.elim ((not_le_of_gt hx) hm)
       · refine ⟨B, ⟨by simp [P], le_of_not_gt hx⟩, ?_⟩
         rintro S ⟨hs, hm⟩
         simp only [P, Finset.mem_insert, Finset.mem_singleton] at hs
         rcases hs with rfl | rfl
         · exact False.elim (hx hm)
         · rfl
   exact h P hp a b hab A (by simp [P])
 · intro h P hp a b hab A hA
   have hc := hp.1 A hA
   clear hA
   induction hc with
   | whole => exact ⟨∅, by simp⟩
   | lt L c => exact h L c a b hab
   | ge L c =>
     obtain ⟨D, hd⟩ := h L c a b hab
     refine ⟨D, fun s t hs hst ht hu => ?_⟩
     simpa only [Set.mem_setOf_eq, not_lt] using (hd s t hs hst ht hu).not
   | meet hA hB ihA ihB =>
     obtain ⟨D, hd⟩ := ihA
     obtain ⟨F, he⟩ := ihB
     refine ⟨D ∪ F, fun s t hs hst ht hu => ?_⟩
     exact and_congr (hd s t hs hst ht (fun u huD => hu u (Finset.mem_union_left _ huD))) (he s t hs hst ht (fun u huF => hu u (Finset.mem_union_right _ huF)))
