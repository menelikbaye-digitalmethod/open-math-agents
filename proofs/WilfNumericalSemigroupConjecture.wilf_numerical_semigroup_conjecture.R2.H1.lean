import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2

/-!
The multiple-counting argument is due to @dogaozden (PR #75273).
-/

open AddSubmonoid WilfNumericalSemigroupConjecture in
theorem OMA.solution : OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.H1 := by
  intro S hS hme
  classical
  set m := sInf {x : ℕ | 0 < x ∧ x ∈ S} with hm
  -- a positive element exists since the complement is finite
  have hne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty := by
    obtain ⟨B, hB⟩ := hS.bddAbove
    refine ⟨B + 1, by omega, ?_⟩
    by_contra hc
    have := hB (show B + 1 ∈ (S : Set ℕ)ᶜ from hc)
    omega
  have hmS : 0 < m ∧ m ∈ S := Nat.sInf_mem hne
  set c := S.conductor
  set q := (c + m - 1) / m
  -- the multiples k*m for k < q lie in S below c
  have hsub : (Finset.range q).image (fun k => k * m) ⊆
      (Finset.range c).filter (fun x => x ∈ S) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have : k * m + m ≤ c + m - 1 := by
        have h1 : (k + 1) * m ≤ q * m := Nat.mul_le_mul_right m hk
        have h2 : q * m ≤ c + m - 1 := Nat.div_mul_le_self _ _
        nlinarith
      omega
    · simpa using S.nsmul_mem hmS.2 k
  have hcard : q ≤ sporadicCount S := by
    have bound := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun a _ b _ eq => Nat.eq_of_mul_eq_mul_right hmS.1 eq),
      Finset.card_range] at bound
    exact bound
  have hcq : c ≤ m*q := by
    have h : c+m-1 < q*m+m := Nat.lt_div_mul_add hmS.1
    rw [Nat.mul_comm]
    omega
  calc c ≤ m * q := hcq
    _ ≤ S.embeddingDim * sporadicCount S := Nat.mul_le_mul hme hcard
