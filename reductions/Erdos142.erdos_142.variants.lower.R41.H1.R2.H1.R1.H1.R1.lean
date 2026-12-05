import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1_H1_R1

open Real

/-- A quasipolynomial interval suffices for every subset of density at least
the reciprocal of the positive integer q to contain a ten-term progression. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ q : ℕ, 0 < q → ∃ N : ℕ,
    log (N : ℝ) ≤ C * (2 + log (q : ℝ)) ^ k ∧
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → N ≤ q * A.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < 10, a + i * d ∈ A

/-- One fiber of a finite coloring occupies at least a reciprocal share
of the interval. -/
def H2 : Prop :=
  ∀ N q : ℕ, 0 < q → ∀ c : ℕ → Fin q, ∃ t : Fin q,
    N ≤ q * ((Finset.Icc 1 N).filter (fun n => c n = t)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1.H1 := by
  rintro ⟨C, hC, k, hden⟩ hfiber
  refine ⟨C, hC, k, ?_⟩
  intro q c
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (c 0).isLt
  obtain ⟨N, hlog, hN⟩ := hden q hq
  obtain ⟨t, ht⟩ := hfiber N q hq c
  obtain ⟨a, d, hd, hterms⟩ := hN _ (Finset.filter_subset ..) ht
  have hfirst := Finset.mem_filter.mp (hterms 0 (by decide))
  simp only [Nat.zero_mul, Nat.add_zero, Finset.mem_Icc] at hfirst
  have hlast := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hterms 9 (by decide))).1).2
  have hpos : 0 < a + 9 * d := by omega
  refine ⟨a, d, hfirst.1.1, hd, (Real.log_le_log (Nat.cast_pos.mpr hpos)
    (Nat.cast_le.mpr hlast)).trans hlog, ?_⟩
  intro i hi
  exact (Finset.mem_filter.mp (hterms i hi)).2.trans hfirst.2.symm

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1_H1_R1
