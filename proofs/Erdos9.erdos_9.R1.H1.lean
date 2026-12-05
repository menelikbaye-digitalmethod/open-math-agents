import OMAReductions.R_Erdos9_erdos_9_R1
import Mathlib

-- Step Erdos9.erdos_9.R1.H1: hypothesis H1 of reduction Erdos9.erdos_9.R1
-- Credit: @ehsanmok

open Filter

theorem OMA.key (c M : ℕ) (S : Finset ℕ) (hc : 1 ≤ c) (hM : 1 ≤ M)
    (hS : ∀ m ∈ S, m < M ∧ ∀ k l : ℕ, k ≤ l → 2 ^ k + 2 ^ l < 2 * m + 1 →
        ¬ (2 * m + 1 - 2 ^ k - 2 ^ l).Prime)
    (hle : M ≤ c * S.card) :
    (1 : ℝ) / (2 * c) ≤ Erdos9.Erdos9A.partialDensity Set.univ (2 * M) := by
  have hsub : ((S.image (fun m => 2 * m + 1) : Finset ℕ) : Set ℕ) ⊆
      (Erdos9.Erdos9A ∩ Set.univ) ∩ Set.Iio (2 * M) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_image] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    obtain ⟨hmM, hm2⟩ := hS m hm
    refine ⟨⟨⟨⟨m, rfl⟩, ?_⟩, Set.mem_univ _⟩, ?_⟩
    · rintro ⟨p, k, l, hp, he⟩
      have hp0 := hp.pos
      rcases le_total k l with hkl | hkl
      · apply hm2 k l hkl (by omega)
        have : 2 * m + 1 - 2 ^ k - 2 ^ l = p := by omega
        rw [this]; exact hp
      · apply hm2 l k hkl (by omega)
        have : 2 * m + 1 - 2 ^ l - 2 ^ k = p := by omega
        rw [this]; exact hp
    · show 2 * m + 1 < 2 * M
      omega
  have hfin : ((Erdos9.Erdos9A ∩ Set.univ) ∩ Set.Iio (2 * M)).Finite :=
    (Set.finite_Iio (2 * M)).subset Set.inter_subset_right
  have hcard : S.card ≤ ((Erdos9.Erdos9A ∩ Set.univ) ∩ Set.Iio (2 * M)).ncard := by
    have h1 : (S.image (fun m => 2 * m + 1)).card = S.card :=
      Finset.card_image_of_injective _ (fun a b hab => by
        have hab' : 2 * a + 1 = 2 * b + 1 := hab
        omega)
    have h2 := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, h1] at h2
    exact h2
  have hden : ((Set.univ : Set ℕ) ∩ Set.Iio (2 * M)).ncard = 2 * M := by
    rw [Set.univ_inter, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have h3 : (M : ℝ) ≤ c * ((Erdos9.Erdos9A ∩ Set.univ) ∩ Set.Iio (2 * M)).ncard := by
    have : M ≤ c * ((Erdos9.Erdos9A ∩ Set.univ) ∩ Set.Iio (2 * M)).ncard :=
      hle.trans (Nat.mul_le_mul_left c hcard)
    exact_mod_cast this
  show (1 : ℝ) / (2 * c) ≤
    (((Erdos9.Erdos9A ∩ Set.univ) ∩ Set.Iio (2 * M)).ncard : ℝ) /
      (((Set.univ : Set ℕ) ∩ Set.Iio (2 * M)).ncard : ℝ)
  rw [hden, div_le_div_iff₀ (by positivity) (by push_cast; positivity)]
  push_cast
  nlinarith

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos9_erdos_9_R1.H1 := by
  rintro ⟨c, hc, h⟩
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hfreq : ∃ᶠ b in atTop, (1 : ℝ) / (2 * c) ≤ Erdos9.Erdos9A.partialDensity Set.univ b := by
    rw [frequently_atTop]
    intro a
    obtain ⟨M, hNM, hM, hle⟩ := h a
    refine ⟨2 * M, by show a ≤ 2 * M; omega, ?_⟩
    refine OMA.key c M _ hc hM ?_ hle
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    exact ⟨Finset.mem_range.mp hm'.1, hm'.2⟩
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun b : ℕ => Erdos9.Erdos9A.partialDensity Set.univ b) :=
    isBoundedUnder_of ⟨1, fun b => Set.partialDensity_le_one _ _ b⟩
  have hlim := le_limsup_of_frequently_le hfreq hbdd
  have hpos : (0 : ℝ) < 1 / (2 * c) := by positivity
  exact lt_of_lt_of_le hpos hlim
