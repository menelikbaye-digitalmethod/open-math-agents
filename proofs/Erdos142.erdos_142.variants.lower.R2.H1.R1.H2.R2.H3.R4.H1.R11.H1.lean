import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4_H1_R11
import Mathlib
namespace OMA.S17c
open Finset
theorem splitS {α M : Type*} [Fintype α] [AddCommMonoid M] (n : ℕ) (F : (Fin (n + 1) → α) → M) :
    ∑ h, F h = ∑ a, ∑ h', F (Fin.cons a h') := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => α)) F, Fintype.sum_prod_type]
  rfl
theorem splitP {α M : Type*} [Fintype α] [CommMonoid M] (n : ℕ) (F : (Fin (n + 1) → α) → M) :
    ∏ h, F h = ∏ a, ∏ h', F (Fin.cons a h') := by
  rw [← Equiv.prod_comp (Fin.consEquiv (fun _ : Fin (n + 1) => α)) F, Fintype.prod_prod_type]
  rfl
end OMA.S17c
open Finset OMA.S17c in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4_H1_R11.H1 := by
  intro s p _ f
  rw [Finset.sum_comm (s := (univ : Finset (Fin s → ZMod p)))]
  refine sum_congr rfl fun x _ => ?_
  rw [splitS (s + 1)]
  simp only [splitS s]
  symm
  rw [Finset.sum_comm]
  refine sum_congr rfl fun h1 _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun h2 _ => sum_congr rfl fun t _ => ?_
  rw [splitP (s + 1)]
  simp only [splitP s, Fintype.prod_bool, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp [add_assoc, add_left_comm]
  ring
