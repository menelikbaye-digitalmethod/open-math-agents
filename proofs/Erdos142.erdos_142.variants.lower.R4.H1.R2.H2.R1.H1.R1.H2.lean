import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1_H1_R1.H2
  intro q M f
  haveI : Nonempty (Fin q) := ⟨f 0⟩
  have h1 := Finset.card_eq_sum_card_fiberwise (s := Icc 1 M)
    (t := (univ : Finset (Fin q))) (f := f)
    (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ (f x)))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  have hsum : ∑ c : Fin q, ((Icc 1 M).filter fun n => f n = c).card = M := h1.symm
  have key : ∑ _c : Fin q, M = ∑ c : Fin q, q * ((Icc 1 M).filter fun n => f n = c).card := by
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty key.le
  exact ⟨c, hc⟩
