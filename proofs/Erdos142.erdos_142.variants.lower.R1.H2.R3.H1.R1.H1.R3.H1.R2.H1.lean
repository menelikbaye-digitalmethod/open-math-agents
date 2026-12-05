import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2
open Finset

namespace W

open Erdos142

lemma cl {k M : ℕ} (hk : 1 < k) {S : Finset ℕ}
    (hS : S ⊆ Icc 1 M)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    S.card ≤ r k M := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  have hf : (S : Set ℕ).IsAPOfLengthFree k := by
    intro T hsub ⟨a, d, hcard, hterms⟩
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · exact Set.singleton_subset_iff.2 (by simpa using hmem 0 (by omega))
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using card_le_card hU

end W

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2.H1 := by
  classical
  intro k p M hk hp hM1 hMp E hno
  have _hp0 : NeZero p := ⟨hp.ne_zero⟩
  let B : ZMod p → Finset ℕ := fun t => (Icc 1 M).filter (fun j : ℕ => t + (j : ZMod p) ∈ E)
  have hB_le : ∀ t : ZMod p, (B t).card ≤ Erdos142.r k M := by
    intro t
    refine W.cl (by omega) (filter_subset _ _) ?_
    rintro ⟨a, d, hd, hmem⟩
    have ha0 := (mem_Icc.1 (mem_filter.1 (hmem 0 (by omega))).1).1
    have ha1 := (mem_Icc.1 (mem_filter.1 (hmem 1 (by omega))).1).2
    have hdp : d < p := by omega
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hdp, ZMod.val_zero] at hv
      omega
    refine hno ⟨t + (a : ZMod p), (d : ZMod p), hd_ne, fun i hi => ?_⟩
    have him := (mem_filter.1 (hmem i hi)).2
    have heq : t + ((a + i * d : ℕ) : ZMod p) = t + (a : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
      push_cast
      ring
    rwa [← heq]
  have hsum : ∑ t : ZMod p, (B t).card = M * E.card := by
    simp only [B, card_filter]
    rw [sum_comm]
    have hinner : ∀ j ∈ Icc 1 M,
        (∑ t : ZMod p, if t + (j : ZMod p) ∈ E then 1 else 0) = E.card := by
      intro j _
      exact (Equiv.sum_comp (Equiv.addRight (j : ZMod p))
        (fun x : ZMod p => if x ∈ E then (1 : ℕ) else 0)).trans (by simp)
    rw [sum_congr rfl hinner, sum_const, Nat.card_Icc]
    simp [smul_eq_mul]
  calc
    M * E.card = ∑ t : ZMod p, (B t).card := hsum.symm
    _ ≤ ∑ _t : ZMod p, Erdos142.r k M := sum_le_sum fun t _ => hB_le t
    _ = p * Erdos142.r k M := by simp [ZMod.card]
