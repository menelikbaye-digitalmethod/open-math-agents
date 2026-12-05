import OMAReductions.R_Erdos357_erdos_357_variants_infinite_set_density_R1
import Mathlib

-- Step Erdos357.erdos_357.variants.infinite_set_density.R1.H1: hypothesis H1 of reduction Erdos357.erdos_357.variants.infinite_set_density.R1
-- Credit: @ehsanmok

open Filter

open scoped Classical in
theorem OMA.pd (B : Set ℕ) (N : ℕ) :
    B.partialDensity Set.univ N = (((Finset.range N).filter (fun n => n ∈ B)).card : ℝ) / N := by
  have h1 : (B ∩ Set.univ) ∩ Set.Iio N = (((Finset.range N).filter (fun n => n ∈ B) : Finset ℕ) : Set ℕ) := by
    ext x; simp [and_comm]
  have h2 : ((Set.univ : Set ℕ) ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  show (((B ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) / (((Set.univ : Set ℕ) ∩ Set.Iio N).ncard : ℝ) = _
  rw [h2, h1, Set.ncard_coe_finset]

open scoped Classical in
theorem OMA.key (B : Set ℕ) :
    B.HasDensity 0 ↔ ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        m * ((Finset.range N).filter (fun n => n ∈ B)).card ≤ N := by
  constructor
  · intro h m hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have h' : Tendsto (fun b : ℕ => B.partialDensity Set.univ b) atTop (nhds 0) := h
    have hev := h'.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / m by positivity))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    refine ⟨N₀ + 1, fun N hN => ?_⟩
    have hle := hN₀ N (by omega)
    rw [OMA.pd] at hle
    have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_div_iff₀ hNR hmR] at hle
    have : ((m * ((Finset.range N).filter (fun n => n ∈ B)).card : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · intro h
    show Tendsto (fun b : ℕ => B.partialDensity Set.univ b) atTop (nhds 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hmR : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by exact_mod_cast hmR
    obtain ⟨N₀, hN₀⟩ := h m hm1
    refine ⟨N₀ + 1, fun N hN => ?_⟩
    have hle := hN₀ N (by omega)
    have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [OMA.pd, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hle' : (m : ℝ) * ((Finset.range N).filter (fun n => n ∈ B)).card ≤ N := by exact_mod_cast hle
    have h1m : 1 / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hmR]
      rw [div_lt_iff₀ hε] at hm
      linarith
    calc (((Finset.range N).filter (fun n => n ∈ B)).card : ℝ) / N ≤ 1 / m := by
          rw [div_le_div_iff₀ hNR hmR]; linarith
      _ < ε := h1m

theorem OMA.pos (A : ℕ → ℕ) (hD : Erdos357.HasDistinctSums A) (i : ℕ) : 0 < A i := by
  rcases Nat.eq_zero_or_pos (A i) with h | h
  · exfalso
    have hE : (∅ : Finset ℕ) ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
      simp only [Set.mem_setOf_eq, Finset.coe_empty]; exact Set.ordConnected_empty
    have hS : ({i} : Finset ℕ) ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
      simp only [Set.mem_setOf_eq, Finset.coe_singleton]; exact Set.ordConnected_singleton
    have := hD hE hS (by simp [h])
    exact absurd this.symm (Finset.singleton_ne_empty i)
  · exact h

theorem OMA.blocks (A : ℕ → ℕ) (hD : Erdos357.HasDistinctSums A) :
    ∀ u₁ v₁ u₂ v₂ : ℕ, u₁ < v₁ → u₂ < v₂ →
      (∑ i ∈ Finset.Ico u₁ v₁, A i) = (∑ i ∈ Finset.Ico u₂ v₂, A i) →
      u₁ = u₂ ∧ v₁ = v₂ := by
  intro u₁ v₁ u₂ v₂ h1 _ hs
  have m1 : Finset.Ico u₁ v₁ ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
    simp only [Set.mem_setOf_eq, Finset.coe_Ico]; exact Set.ordConnected_Ico
  have m2 : Finset.Ico u₂ v₂ ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
    simp only [Set.mem_setOf_eq, Finset.coe_Ico]; exact Set.ordConnected_Ico
  have he : Finset.Ico u₁ v₁ = Finset.Ico u₂ v₂ := hD m1 m2 hs
  have he' : Set.Ico u₁ v₁ = Set.Ico u₂ v₂ := by
    rw [← Finset.coe_Ico, ← Finset.coe_Ico, he]
  exact (Set.Ico_eq_Ico_iff (Or.inl h1)).mp he'

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R1.H1 := by
  intro h A hA hD
  have hg := h A hA (OMA.pos A hD) (OMA.blocks A hD)
  rw [OMA.key]
  intro m hm
  obtain ⟨K, hK⟩ := hg (2 * m)
  refine ⟨2 * m * (K + 1), fun N hN => ?_⟩
  have hsub : (Finset.range N).filter (fun n => n ∈ Set.range A) ⊆
      (Finset.range (K + N / (2 * m) + 1)).image A := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hxN, k, rfl⟩ := hx
    rw [Finset.mem_image]
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_range]
    by_cases hk : K ≤ k
    · have h1 := hK k hk
      have h2 : k ≤ N / (2 * m) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        rw [mul_comm]; omega
      omega
    · exact lt_of_lt_of_le (Nat.lt_of_not_le hk) (by rw [add_assoc]; exact Nat.le_add_right _ _)
  have hc : ((Finset.range N).filter (fun n => n ∈ Set.range A)).card ≤ K + N / (2 * m) + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hq : 2 * m * (N / (2 * m)) ≤ N := Nat.mul_div_le N (2 * m)
  calc m * ((Finset.range N).filter (fun n => n ∈ Set.range A)).card
      ≤ m * (K + N / (2 * m) + 1) := Nat.mul_le_mul_left m hc
    _ ≤ N := by nlinarith
