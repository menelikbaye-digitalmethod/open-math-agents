import OMAStatements.S_mo_458150
import Mathlib

theorem OMA.aux_pow_le {R : Type*} [CommRing R] (I J : Ideal R)
    (h : I.adicTopology = J.adicTopology) (n : ℕ) : ∃ m : ℕ, J ^ m ≤ I ^ n := by
  have h1 : ((I ^ n : Ideal R) : Set R) ∈ @nhds R I.adicTopology 0 :=
    (Ideal.hasBasis_nhds_zero_adic I).mem_of_mem (i := n) trivial
  rw [h] at h1
  obtain ⟨m, -, hm⟩ := (Ideal.hasBasis_nhds_zero_adic J).mem_iff.mp h1
  exact ⟨m, hm⟩

theorem OMA.aux_p_notin (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ((p : ℕ) : PowerSeries ℤ_[p]) ^ m ∉ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])} := by
  intro h
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have h2 := congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) hc
  simp at h2
  exact (Fact.out : p.Prime).ne_zero h2.1

theorem OMA.aux_X_notin (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (PowerSeries.X : PowerSeries ℤ_[p]) ^ m ∉ Ideal.span {((p : ℕ) : PowerSeries ℤ_[p])} := by
  intro h
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have h2 := congrArg (PowerSeries.coeff (R := ℤ_[p]) m) hc
  have h3 : ((p : ℕ) : PowerSeries ℤ_[p]) = PowerSeries.C ((p : ℕ) : ℤ_[p]) := by simp
  rw [h3, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at h2
  simp only [if_true] at h2
  have h4 : IsUnit ((p : ℕ) : ℤ_[p]) := IsUnit.of_mul_eq_one _ h2.symm
  exact PadicInt.p_nonunit h4

theorem OMA.solution : type_of% @OMA.S_mo_458150.main := by
  intro p _
  have hp : ∀ m : ℕ, ((p : ℕ) : PowerSeries ℤ_[p]) ^ m ∈
      (Ideal.span {((p : ℕ) : PowerSeries ℤ_[p]), PowerSeries.X}) ^ m := fun m =>
    Ideal.pow_mem_pow (Ideal.subset_span (by simp)) m
  have hX : ∀ m : ℕ, (PowerSeries.X : PowerSeries ℤ_[p]) ^ m ∈
      (Ideal.span {((p : ℕ) : PowerSeries ℤ_[p]), PowerSeries.X}) ^ m := fun m =>
    Ideal.pow_mem_pow (Ideal.subset_span (by simp)) m
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨m, hm⟩ := OMA.aux_pow_le _ _ h.symm 1
    rw [pow_one] at hm
    exact OMA.aux_p_notin p m (hm (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) m))
  · intro h
    obtain ⟨m, hm⟩ := OMA.aux_pow_le _ _ h 1
    rw [pow_one] at hm
    exact OMA.aux_X_notin p m (hm (hX m))
  · intro h
    obtain ⟨m, hm⟩ := OMA.aux_pow_le _ _ h 1
    rw [pow_one] at hm
    exact OMA.aux_p_notin p m (hm (hp m))
