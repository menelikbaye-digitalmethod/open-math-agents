import OMAReductions.R_Erdos889_erdos_889_variants_general_R1

/-!
Credit: @JamesSlash. Both counts are thresholds on the same set of prime
factors. The factors lost when the threshold rises by l lie in an interval of size l.
-/

open Finset

private theorem v_eq_card (n k : ℕ) :
    Erdos889.v n k = ((n + k).primeFactors.filter (fun p => k < p)).card := by
  unfold Erdos889.v
  congr 1
  apply filter_congr
  intro p hp
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  constructor
  · intro h
    by_contra! hle
    exact h (k - p) (mem_range.mpr (by omega))
      ((show n + k - p = n + (k - p) by omega) ▸ Nat.dvd_sub hdvd (dvd_refl p))
  · intro hlt i hi hdiv
    have hi' := mem_range.mp hi
    have hle := Nat.le_of_dvd (by omega : 0 < n + k - (n + i)) (Nat.dvd_sub hdvd hdiv)
    omega

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R1.H2 := by
  intro l n k
  rw [v_eq_card, v_eq_card, ← Nat.add_assoc]
  let S := (n + l + k).primeFactors
  have hsub : S.filter (k < ·) ⊆ S.filter (l + k < ·) ∪ Ioc k (l + k) := by
    intro p hp
    simp only [mem_filter] at hp
    simp only [mem_union, mem_filter, mem_Ioc]
    exact (lt_or_ge (l + k) p).imp (fun h => ⟨hp.1, h⟩) (fun h => ⟨hp.2, h⟩)
  simpa [Nat.card_Ioc] using (card_le_card hsub).trans (card_union_le _ _)
