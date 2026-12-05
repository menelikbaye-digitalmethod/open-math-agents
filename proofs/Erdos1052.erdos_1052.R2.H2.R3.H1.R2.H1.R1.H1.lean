import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1

/-!
# Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H1

A prime `p ∈ S` divides the right side, hence the left side, so it divides `2 ^ a + 1`, `σ` or some
`1 + t` with `t ∈ S`. In the last case `1 + t = p k`: `k = 0` is impossible, `k = 1` would make the odd
prime `p` equal to the even number `1 + t`, so `k ≥ 2` and `t = p k - 1 ≥ 2 p - 1 > p`.
-/

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1
-- Credit: @SulkBash

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1.H1 := by
  intro a c σ S hS heq p hp
  have hpp := (hS p hp).1
  have hpo := (hS p hp).2
  have hdvd : p ∣ ((2 ^ a + 1) * σ) * ∏ t ∈ S, (1 + t) := by
    rw [heq]
    exact Dvd.dvd.mul_left (dvd_prod_of_mem _ hp) _
  rcases hpp.dvd_mul.mp hdvd with h1 | h2
  · rcases hpp.dvd_mul.mp h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨t, ht, hpt⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h2
    refine Or.inr (Or.inr ⟨t, ht, ?_, hpt⟩)
    obtain ⟨k, hk⟩ := hpt
    have hp2 := hpp.two_le
    rcases k with _ | _ | k
    · rw [mul_zero] at hk
      omega
    · norm_num at hk
      obtain ⟨u, hu⟩ := (hS t ht).2
      obtain ⟨v, hv⟩ := hpo
      omega
    · have h3 : p * 2 ≤ p * (k + 1 + 1) := Nat.mul_le_mul_left p (by omega)
      generalize p * (k + 1 + 1) = M at hk h3
      omega
