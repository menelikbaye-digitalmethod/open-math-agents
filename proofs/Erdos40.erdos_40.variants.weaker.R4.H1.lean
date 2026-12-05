import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R4
import Mathlib

-- Shortened from the existing proof of this reduction.
open Filter Asymptotics AdditiveCombinatorics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R4.H1 := by
  rintro ⟨g, hg1, hgM, hA⟩
  refine ⟨fun n => (g n : ℝ), ?_, ?_⟩
  · rw [tendsto_natCast_atTop_iff, tendsto_atTop_atTop]
    exact hgM
  · intro A hbig
    obtain ⟨c, hc⟩ := isBigO_iff.mp hbig
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hc
    have hcount : ∀ N : ℕ, ((A ∩ Set.Icc 1 N).ncard : ℝ) =
        (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) := by
      intro N
      congr 1
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
      tauto
    have hcond : ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N ≥ N₀,
        N ≤ (C * g N * ((Finset.Icc 1 N).filter (· ∈ A)).card) ^ 2 := by
      refine ⟨⌈c⌉₊ + 1, N₀, by omega, fun N hN => ?_⟩
      have h := hN₀ N hN
      rw [hcount] at h
      have hg0 : (0:ℝ) < g N := by exact_mod_cast hg1 N
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _),
        div_le_iff₀ hg0] at h
      generalize ((Finset.Icc 1 N).filter (· ∈ A)).card = k at h ⊢
      have hbound : Real.sqrt N ≤ ((⌈c⌉₊ + 1 : ℕ) : ℝ) * g N * k := by
        push_cast
        calc Real.sqrt N ≤ c * k * g N := h
          _ ≤ (↑⌈c⌉₊ + 1) * k * g N := by
            gcongr
            linarith [Nat.le_ceil c]
          _ = _ := by ring
      have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2
      rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hs
      exact_mod_cast hs
    have hunb := hA A hcond
    have hrep : ∀ n, sumRep A n =
        ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card := by
      intro n
      rw [sumRep_def, Finset.Nat.antidiagonal_eq_map, Finset.filter_map, Finset.card_map]
      rfl
    have hfreq : ∀ K : ℕ, ∃ᶠ n in atTop, (K : ℕ∞) ≤ (sumRep A n : ℕ∞) := by
      intro K
      rw [frequently_atTop]
      intro N₁
      let B := (Finset.range N₁).sup fun n => sumRep A n
      obtain ⟨n, hn⟩ := hunb (max K (B + 1))
      rw [← hrep] at hn
      refine ⟨n, ?_, ?_⟩
      · by_contra hlt
        push_neg at hlt
        have : sumRep A n ≤ B := Finset.le_sup (f := fun n => sumRep A n) (Finset.mem_range.2 hlt)
        omega
      · exact_mod_cast le_trans (le_max_left _ _) hn
    apply eq_top_iff.2
    refine ENat.forall_natCast_le_iff_le.1 fun K _ => ?_
    exact Filter.le_limsup_of_frequently_le (hfreq K) (by isBoundedDefault)
