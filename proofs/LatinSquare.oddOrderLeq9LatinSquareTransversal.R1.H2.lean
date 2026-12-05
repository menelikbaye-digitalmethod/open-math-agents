import OMAReductions.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1
import Mathlib

/-! Reduced Latin squares of orders 1, 3, 5 have a transversal: a kernel-checked search over
the cells in row-major order with Latin pruning, then a transversal search. -/
namespace F2Latin
open LatinSquare

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem key3 : ∀ x00 : Fin 3, x00 = 0 → 
    ∀ x01 : Fin 3, x01 = 1 → 
    ∀ x02 : Fin 3, x02 = 2 → 
    ∀ x10 : Fin 3, x10 = 1 → 
    ∀ x11 : Fin 3, x11 ≠ x10 → x11 ≠ x01 → 
    ∀ x12 : Fin 3, x12 ≠ x10 → x12 ≠ x11 → x12 ≠ x02 → 
    ∀ x20 : Fin 3, x20 = 2 → 
    ∀ x21 : Fin 3, x21 ≠ x20 → x21 ≠ x01 → x21 ≠ x11 → 
    ∀ x22 : Fin 3, x22 ≠ x20 → x22 ≠ x21 → x22 ≠ x02 → x22 ≠ x12 → 
    ∃ p q r : Fin 3, [p,q,r].Nodup ∧ [![x00,x01,x02] p, ![x10,x11,x12] q, ![x20,x21,x22] r].Nodup := by
  decide +kernel

theorem case3 (L : LatinSquare 3) (hr : ∀ i, L.mat 0 i = i) (hc : ∀ i, L.mat i 0 = i) :
    ∃ σ, IsTransversal L σ := by
  have hr' : ∀ i j j', j ≠ j' → L.mat i j ≠ L.mat i j' := fun i _ _ h e => h (L.row_injective i e)
  have hc' : ∀ i i' j, i ≠ i' → L.mat i j ≠ L.mat i' j := fun i i' j h e => h (L.col_injective j (a₁ := i) (a₂ := i') e)
  have e : ∀ i b : Fin 3, (![L.mat i 0, L.mat i 1, L.mat i 2] : Fin 3 → Fin 3) b = L.mat i b := by
    intro i b; fin_cases b <;> rfl
  have K := key3 (L.mat 0 0) ?_ (L.mat 0 1) ?_ (L.mat 0 2) ?_ (L.mat 1 0) ?_ (L.mat 1 1) ?_ ?_ (L.mat 1 2) ?_ ?_ ?_ (L.mat 2 0) ?_ (L.mat 2 1) ?_ ?_ ?_ (L.mat 2 2) ?_ ?_ ?_ ?_
  any_goals first | exact hr _ | exact hc _ | exact hr' _ _ _ (by decide) | exact hc' _ _ _ (by decide)
  obtain ⟨p, q, r, h1, h2⟩ := K
  simp only [e] at h2
  exact ⟨![p, q, r], List.nodup_ofFn.mp (by first | exact h1 | simpa [List.ofFn_succ] using h1),
    List.nodup_ofFn.mp (by first | exact h2 | simpa [List.ofFn_succ] using h2)⟩

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem key5 : ∀ x00 : Fin 5, x00 = 0 → 
    ∀ x01 : Fin 5, x01 = 1 → 
    ∀ x02 : Fin 5, x02 = 2 → 
    ∀ x03 : Fin 5, x03 = 3 → 
    ∀ x04 : Fin 5, x04 = 4 → 
    ∀ x10 : Fin 5, x10 = 1 → 
    ∀ x11 : Fin 5, x11 ≠ x10 → x11 ≠ x01 → 
    ∀ x12 : Fin 5, x12 ≠ x10 → x12 ≠ x11 → x12 ≠ x02 → 
    ∀ x13 : Fin 5, x13 ≠ x10 → x13 ≠ x11 → x13 ≠ x12 → x13 ≠ x03 → 
    ∀ x14 : Fin 5, x14 ≠ x10 → x14 ≠ x11 → x14 ≠ x12 → x14 ≠ x13 → x14 ≠ x04 → 
    ∀ x20 : Fin 5, x20 = 2 → 
    ∀ x21 : Fin 5, x21 ≠ x20 → x21 ≠ x01 → x21 ≠ x11 → 
    ∀ x22 : Fin 5, x22 ≠ x20 → x22 ≠ x21 → x22 ≠ x02 → x22 ≠ x12 → 
    ∀ x23 : Fin 5, x23 ≠ x20 → x23 ≠ x21 → x23 ≠ x22 → x23 ≠ x03 → x23 ≠ x13 → 
    ∀ x24 : Fin 5, x24 ≠ x20 → x24 ≠ x21 → x24 ≠ x22 → x24 ≠ x23 → x24 ≠ x04 → x24 ≠ x14 → 
    ∀ x30 : Fin 5, x30 = 3 → 
    ∀ x31 : Fin 5, x31 ≠ x30 → x31 ≠ x01 → x31 ≠ x11 → x31 ≠ x21 → 
    ∀ x32 : Fin 5, x32 ≠ x30 → x32 ≠ x31 → x32 ≠ x02 → x32 ≠ x12 → x32 ≠ x22 → 
    ∀ x33 : Fin 5, x33 ≠ x30 → x33 ≠ x31 → x33 ≠ x32 → x33 ≠ x03 → x33 ≠ x13 → x33 ≠ x23 → 
    ∀ x34 : Fin 5, x34 ≠ x30 → x34 ≠ x31 → x34 ≠ x32 → x34 ≠ x33 → x34 ≠ x04 → x34 ≠ x14 → x34 ≠ x24 → 
    ∀ x40 : Fin 5, x40 = 4 → 
    ∀ x41 : Fin 5, x41 ≠ x40 → x41 ≠ x01 → x41 ≠ x11 → x41 ≠ x21 → x41 ≠ x31 → 
    ∀ x42 : Fin 5, x42 ≠ x40 → x42 ≠ x41 → x42 ≠ x02 → x42 ≠ x12 → x42 ≠ x22 → x42 ≠ x32 → 
    ∀ x43 : Fin 5, x43 ≠ x40 → x43 ≠ x41 → x43 ≠ x42 → x43 ≠ x03 → x43 ≠ x13 → x43 ≠ x23 → x43 ≠ x33 → 
    ∀ x44 : Fin 5, x44 ≠ x40 → x44 ≠ x41 → x44 ≠ x42 → x44 ≠ x43 → x44 ≠ x04 → x44 ≠ x14 → x44 ≠ x24 → x44 ≠ x34 → 
    ∃ p q r s t : Fin 5, [p,q,r,s,t].Nodup ∧ [![x00,x01,x02,x03,x04] p, ![x10,x11,x12,x13,x14] q, ![x20,x21,x22,x23,x24] r, ![x30,x31,x32,x33,x34] s, ![x40,x41,x42,x43,x44] t].Nodup := by
  decide +kernel

theorem case5 (L : LatinSquare 5) (hr : ∀ i, L.mat 0 i = i) (hc : ∀ i, L.mat i 0 = i) :
    ∃ σ, IsTransversal L σ := by
  have hr' : ∀ i j j', j ≠ j' → L.mat i j ≠ L.mat i j' := fun i _ _ h e => h (L.row_injective i e)
  have hc' : ∀ i i' j, i ≠ i' → L.mat i j ≠ L.mat i' j := fun i i' j h e => h (L.col_injective j (a₁ := i) (a₂ := i') e)
  have e : ∀ i b : Fin 5, (![L.mat i 0, L.mat i 1, L.mat i 2, L.mat i 3, L.mat i 4] : Fin 5 → Fin 5) b = L.mat i b := by
    intro i b; fin_cases b <;> rfl
  have K := key5 (L.mat 0 0) ?_ (L.mat 0 1) ?_ (L.mat 0 2) ?_ (L.mat 0 3) ?_ (L.mat 0 4) ?_ (L.mat 1 0) ?_ (L.mat 1 1) ?_ ?_ (L.mat 1 2) ?_ ?_ ?_ (L.mat 1 3) ?_ ?_ ?_ ?_ (L.mat 1 4) ?_ ?_ ?_ ?_ ?_ (L.mat 2 0) ?_ (L.mat 2 1) ?_ ?_ ?_ (L.mat 2 2) ?_ ?_ ?_ ?_ (L.mat 2 3) ?_ ?_ ?_ ?_ ?_ (L.mat 2 4) ?_ ?_ ?_ ?_ ?_ ?_ (L.mat 3 0) ?_ (L.mat 3 1) ?_ ?_ ?_ ?_ (L.mat 3 2) ?_ ?_ ?_ ?_ ?_ (L.mat 3 3) ?_ ?_ ?_ ?_ ?_ ?_ (L.mat 3 4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (L.mat 4 0) ?_ (L.mat 4 1) ?_ ?_ ?_ ?_ ?_ (L.mat 4 2) ?_ ?_ ?_ ?_ ?_ ?_ (L.mat 4 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (L.mat 4 4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  any_goals first | exact hr _ | exact hc _ | exact hr' _ _ _ (by decide) | exact hc' _ _ _ (by decide)
  obtain ⟨p, q, r, s, t, h1, h2⟩ := K
  simp only [e] at h2
  exact ⟨![p, q, r, s, t], List.nodup_ofFn.mp (by first | exact h1 | simpa [List.ofFn_succ] using h1),
    List.nodup_ofFn.mp (by first | exact h2 | simpa [List.ofFn_succ] using h2)⟩

theorem small : ∀ (n : ℕ) [NeZero n], n ∈ ({1,3,5} : Finset ℕ) → ∀ L : LatinSquare n,
    (∀ i, L.mat 0 i = i) → (∀ i, L.mat i 0 = i) → ∃ σ, IsTransversal L σ := by
  intro n _ hn L hr hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨id, Function.injective_id, fun a b _ => Subsingleton.elim a b⟩
  · exact case3 L hr hc
  · exact case5 L hr hc

end F2Latin

theorem OMA.solution : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1.H2 :=
  F2Latin.small
