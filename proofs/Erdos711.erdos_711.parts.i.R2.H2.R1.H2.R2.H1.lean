import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R2

namespace A7E711

theorem mult_count (r n b d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    2 * b ≤ ((Finset.Icc (r+1) (r+2*(n*b))).filter (fun y => d ∣ y)).card := by
  have hd : 0 < d := hd1
  have key : (Finset.range (2*b)).card ≤
      ((Finset.Icc (r+1) (r+2*(n*b))).filter (fun y => d ∣ y)).card := by
    apply Finset.card_le_card_of_injOn (fun j => d * (r / d) + d * (j + 1))
    · intro j hj
      show d * (r / d) + d * (j + 1) ∈ _
      have hj' : j < 2 * b := Finset.mem_range.1 hj
      have h1 := Nat.div_add_mod r d
      have h2 := Nat.mod_lt r hd
      have h3 : d ≤ d * (j + 1) := Nat.le_mul_of_pos_right d (by omega)
      have h4 : d * (j + 1) ≤ 2 * (n * b) := by
        have := Nat.mul_le_mul hdn (show j + 1 ≤ 2 * b by omega)
        calc d * (j + 1) ≤ n * (2 * b) := this
          _ = 2 * (n * b) := by ring
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · exact (dvd_mul_right d _).add (dvd_mul_right d _)
    · intro i _ j _ hij
      simp only at hij
      have h5 : d * (i + 1) = d * (j + 1) := by omega
      have := Nat.eq_of_mul_eq_mul_left hd h5
      omega
  simpa using key

end A7E711

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R2.H1 := by
  intro r n b a T W U hb ha hU hT hdist hdiv
  have hdc : ∑ d ∈ U, ((Finset.Icc (r+1) (r+2*(n*b))).filter (fun y => d ∣ y)).card =
      ∑ y ∈ Finset.Icc (r+1) (r+2*(n*b)), (U.filter (fun d => d ∣ y)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun d y => d ∣ y)
  have hlow : U.card • (2 * b) ≤ ∑ d ∈ U, ((Finset.Icc (r+1) (r+2*(n*b))).filter (fun y => d ∣ y)).card :=
    Finset.card_nsmul_le_sum U _ (2*b) (fun d hd => A7E711.mult_count r n b d (hU d hd).1 (hU d hd).2)
  rw [smul_eq_mul] at hlow
  have hpt : ∀ y ∈ Finset.Icc (r+1) (r+2*(n*b)), (U.filter (fun d => d ∣ y)).card ≤
      (if (∃ d ∈ U, d ∣ y) then b else 0) + (if a * y = T then U.card else 0) := by
    intro y hy
    by_cases hex : ∃ d ∈ U, d ∣ y
    · by_cases hay : a * y = T
      · rw [if_pos hay]
        exact le_add_left (Finset.card_filter_le _ _)
      · rw [if_pos hex, if_neg hay, add_zero]
        have hz : 0 < Nat.dist (a*y) T := Nat.dist_pos_of_ne hay
        refine le_trans ?_ (hdiv _ hz (hdist y hy))
        apply Finset.card_le_card
        intro d hd
        rw [Finset.mem_filter] at hd
        rw [Nat.mem_divisors]
        refine ⟨?_, hz.ne'⟩
        have h1 : d ∣ a * y := Dvd.dvd.mul_left hd.2 a
        have h2 : d ∣ T := hT d hd.1
        rcases le_total (a*y) T with hle | hle
        · rw [Nat.dist_eq_sub_of_le hle]; exact Nat.dvd_sub h2 h1
        · rw [Nat.dist_eq_sub_of_le_right hle]; exact Nat.dvd_sub h1 h2
    · have he : U.filter (fun d => d ∣ y) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro d hd hdy
        exact hex ⟨d, hd, hdy⟩
      rw [he]
      simp
  have hupper : ∑ y ∈ Finset.Icc (r+1) (r+2*(n*b)), (U.filter (fun d => d ∣ y)).card ≤
      b * ((Finset.Icc (r+1) (r+2*(n*b))).filter (fun y => ∃ d ∈ U, d ∣ y)).card +
        U.card * ((Finset.Icc (r+1) (r+2*(n*b))).filter (fun y => a * y = T)).card := by
    calc _ ≤ ∑ y ∈ Finset.Icc (r+1) (r+2*(n*b)),
          ((if (∃ d ∈ U, d ∣ y) then b else 0) + (if a * y = T then U.card else 0)) :=
          Finset.sum_le_sum hpt
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
          Finset.sum_const, smul_eq_mul, smul_eq_mul]
        ring
  have hone : ((Finset.Icc (r+1) (r+2*(n*b))).filter (fun y => a * y = T)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro y1 h1 y2 h2
    rw [Finset.mem_filter] at h1 h2
    exact Nat.eq_of_mul_eq_mul_left ha (h1.2.trans h2.2.symm)
  have h5 : U.card * ((Finset.Icc (r+1) (r+2*(n*b))).filter (fun y => a * y = T)).card ≤ U.card := by
    simpa using Nat.mul_le_mul_left U.card hone
  by_contra hcon
  push Not at hcon
  have h6 := Nat.mul_le_mul_left b hcon
  have h7 : U.card ≤ b * U.card := Nat.le_mul_of_pos_left _ hb
  nlinarith
