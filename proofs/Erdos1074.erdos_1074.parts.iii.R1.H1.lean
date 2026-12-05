import OMAReductions.R_Erdos1074_erdos_1074_parts_iii_R1

-- Credit: @Oceanswave
/-! Cauchy-completeness and `Finset`-ratio bridge (`Erdos1074.erdos_1074.parts.iii.R1.H1`). -/

open Filter
open scoped Topology Classical

private lemma partialDensity_pillai_eq (N : ℕ) :
    Erdos1074.PillaiPrimes.partialDensity {p | p.Prime} N =
      (((Finset.range N).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range N).filter Nat.Prime).card : ℝ) := by
  unfold Set.partialDensity
  have h1 : ((Erdos1074.PillaiPrimes ∩ {p | p.Prime}) ∩ Set.Iio N).ncard =
      ((Finset.range N).filter (· ∈ Erdos1074.PillaiPrimes)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hp, _⟩, hlt⟩; exact ⟨hlt, hp⟩
    · rintro ⟨hlt, hp⟩; exact ⟨⟨hp, hp.1⟩, hlt⟩
  have h2 : ({p | p.Prime} ∩ Set.Iio N).ncard = ((Finset.range N).filter Nat.Prime).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_range]
    tauto
  rw [h1, h2]

theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_parts_iii_R1.H1 := by
  intro h2
  let a : ℕ → ℝ := fun N => Erdos1074.PillaiPrimes.partialDensity {p | p.Prime} N
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set K : ℕ := max 1 ⌈2 / ε⌉₊
    have hK1 : 1 ≤ K := le_max_left _ _
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hK_lt : 1 / (K : ℝ) < ε := by
      have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈2 / ε⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 _
      have h3 : 2 / ε ≤ (K : ℝ) := h1.trans h2'
      rw [div_le_iff₀ hε] at h3
      rw [div_lt_iff₀ hK_pos]
      linarith
    obtain ⟨N, hN⟩ := h2 K hK1
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hle : |a m - a n| ≤ 1 / (K : ℝ) := by
      dsimp only [a]
      rw [partialDensity_pillai_eq m, partialDensity_pillai_eq n]
      exact hN m n hm hn
    exact lt_of_le_of_lt hle hK_lt
  exact cauchySeq_tendsto_of_complete hcauchy
