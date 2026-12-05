import OMAReductions.R_oeis_a338472_R1

theorem OMA.solution : OMA.R_oeis_a338472_R1.H1 := by
  intro p hp2 hev hdvd
  exfalso
  have h2 : 2 ∣ 1 + ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), 2 * (2 * j) ^ (p - 1) :=
    (even_iff_two_dvd.1 hev).trans hdvd
  rw [← Finset.mul_sum] at h2
  omega
