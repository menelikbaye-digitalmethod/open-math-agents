import OMAStatements.S_mo_266731

open OMA.S_mo_266731
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_266731.main := by
  classical
  intro n m
  refine ⟨fun h => ?_, ?_⟩
  · rcases h with ⟨hm, ε, hε, hε1, Φ, Ψ, hσ⟩
    rcases n with _ | _ | k
    · simpa [score, defect] using (hσ (Equiv.refl (Fin 0))).2
    · exact ⟨rfl, hm⟩
    · let N := k + 2
      change N < m at hm
      let c (j : Fin N) : Fin N → Fin N := fun _ => j
      have hF : Finset.univ.image c ⊆ nonPermutations N := Finset.image_subset_iff.mpr fun j _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hb => by
          have := congrArg Fin.val (@hb.1 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl); simp at this⟩
      have habs : ‖∑ j, score Φ Ψ (c j)‖ ≤ defect Φ Ψ := by
        rw [← Finset.sum_image (f := score Φ Ψ) (fun _ _ _ _ he => congrFun he 0)]
        exact Finset.single_le_sum (fun G _ => norm_nonneg (∑ f ∈ G, score Φ Ψ f)) (Finset.mem_powerset.mpr hF)
      have hB : 0 ≤ defect Φ Ψ := (norm_nonneg _).trans habs
      have hgt (a : Fin N) : defect Φ Ψ < (score Φ Ψ (Equiv.addRight a)).re := by
        have ha := (hσ (Equiv.addRight a)).2
        have hp : 0 < (score Φ Ψ (Equiv.addRight a)).re := by
          by_contra! hn; exact (hB.trans_lt ha).not_ge (mul_nonpos_of_nonneg_of_nonpos hε hn)
        exact ha.trans_le (mul_le_of_le_one_left hp.le hε1.le)
      have hsum : (∑ a : Fin N, score Φ Ψ (Equiv.addRight a)) = ∑ j, score Φ Ψ (c j) := by
        unfold score
        exact Finset.sum_comm.trans ((Finset.sum_congr rfl fun i _ =>
          Equiv.sum_comp (Equiv.addLeft i) fun j => (Φ i * Ψ j).trace).trans Finset.sum_comm)
      have htot : defect Φ Ψ < ∑ a : Fin N, (score Φ Ψ (Equiv.addRight a)).re :=
        (hgt 0).trans_le (Finset.single_le_sum (fun a _ => hB.trans (hgt a).le) (Finset.mem_univ 0))
      rw [← Complex.re_sum, hsum] at htot
      exact (htot.not_ge ((Complex.re_le_norm _).trans habs)).elim
  · rintro ⟨rfl, hm⟩
    have he : nonPermutations 1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf =>
      (Finset.mem_filter.mp hf).2 ⟨fun a b _ => Subsingleton.elim a b, fun x => ⟨0, Subsingleton.elim (f 0) x⟩⟩
    refine ⟨hm, 1 / 2, by norm_num, by norm_num, fun _ => 1, fun _ => 1, fun σ => ?_⟩
    have ht : score (m := m) (fun _ => 1) (fun _ => 1) σ = (m : ℂ) := by simp [score, Matrix.trace_one]
    simp [ht, defect, he]
    exact Nat.cast_pos.mpr (by omega)
