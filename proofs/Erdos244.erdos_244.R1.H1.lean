import OMAReductions.R_Erdos244_erdos_244_R1
import Mathlib

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos244_erdos_244_R1.H1 := by
  intro H C hC
  obtain ⟨K, N0, hK, hN⟩ := H C hC
  generalize hS : { p + ⌊C ^ k⌋₊ | (p) (k) (_ : p.Prime) } = S
  have hmemS : ∀ m : ℕ, m ∈ S ↔ ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m := by
    intro m
    rw [← hS]
    simp
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hset : ∀ b : ℕ, (S ∩ Set.univ) ∩ Set.Iio b =
      ↑((Finset.range b).filter (fun m : ℕ => ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)) := by
    intro b
    ext m
    simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_Iio, Finset.coe_filter,
      Finset.mem_range, Set.mem_setOf_eq, hmemS]
    exact and_comm
  have hIio : ∀ b : ℕ, (Set.univ ∩ Set.Iio b).ncard = b := by
    intro b
    rw [Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have hpd : ∀ b : ℕ, max N0 1 ≤ b → (1 : ℝ) / K ≤ S.partialDensity Set.univ b := by
    intro b hb
    have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
    have hbN : N0 ≤ b := le_trans (le_max_left _ _) hb
    have h1 := hN b hbN
    rw [Set.partialDensity, hset b, Set.ncard_coe_finset, hIio b]
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
    rw [div_le_div_iff₀ hKpos hbpos]
    have h2 : (b : ℝ) ≤ K * (((Finset.range b).filter
        (fun m : ℕ => ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)).card : ℝ) := by exact_mod_cast h1
    linarith
  unfold Set.lowerDensity
  have hcob : IsCoboundedUnder (· ≥ ·) atTop (fun b : ℕ => S.partialDensity Set.univ b) :=
    (isBoundedUnder_of ⟨1, fun b => Set.partialDensity_le_one S Set.univ b⟩).isCoboundedUnder_ge
  have hev : ∀ᶠ b in atTop, (1 : ℝ) / K ≤ S.partialDensity Set.univ b :=
    (eventually_ge_atTop (max N0 1)).mono hpd
  exact lt_of_lt_of_le (by positivity) (le_liminf_of_le hcob hev)

