import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2

namespace OMA.S142ls

open Erdos142

/-- The supremum defining `r k N` is attained. -/
lemma exists_maximizer (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT hAP
    have he : T = ∅ := Set.eq_empty_of_subset_empty (by simpa using hT)
    rw [← hAP.card, he]
    simp
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he⟩

/-- Translating a progression-free set keeps it progression-free. -/
lemma translate_free {k t : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ((S.image (· + t) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro u hu hAP
  obtain ⟨a, d, hc, he⟩ := hAP
  have hk0 : (0 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  have hmem : ∀ n : ℕ, (n : ℕ∞) < (k : ℕ∞) → ∃ y ∈ S, y + t = a + n • d := by
    intro n hn
    have h1 : a + n • d ∈ u := by
      rw [he]
      exact ⟨n, hn, rfl⟩
    have h2 := hu h1
    rw [Finset.coe_image] at h2
    obtain ⟨y, hy, hya⟩ := h2
    exact ⟨y, hy, hya⟩
  have hat : t ≤ a := by
    obtain ⟨y, -, hya⟩ := hmem 0 hk0
    simp only [zero_smul, add_zero] at hya
    omega
  have himg : (· + t) '' {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a - t + n • d = x} = u := by
    rw [he]
    ext x
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      refine ⟨n, hn, ?_⟩
      simp only
      omega
    · rintro ⟨n, hn, rfl⟩
      refine ⟨a - t + n • d, ⟨n, hn, rfl⟩, ?_⟩
      simp only
      omega
  have hsub : {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a - t + n • d = x} ⊆ (S : Set ℕ) := by
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨y, hy, hya⟩ := hmem n hn
    have hy' : y = a - t + n • d := by omega
    rw [← hy']
    exact hy
  have hcard' : ENat.card {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a - t + n • d = x} = k := by
    have h := ENat.card_image_of_injective (· + t)
      {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a - t + n • d = x} (add_left_injective t)
    rw [himg] at h
    exact h.symm.trans hc
  exact hf _ hsub ⟨a - t, d, hcard', rfl⟩

/-- Each point of the translate of a subset of `[1, 2^t]` by `2^t` has a large summand. -/
lemma term_bound {t m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 2 ^ t) :
    (t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t) ≤
      ((Nat.log 2 (m + 2 ^ t) : ℕ) : ℝ) ^ 3 / ((m + 2 ^ t : ℕ) : ℝ) := by
  have hlog : t ≤ Nat.log 2 (m + 2 ^ t) :=
    Nat.le_log_of_pow_le (by norm_num) (Nat.le_add_left _ _)
  have hpos : (0 : ℝ) < ((m + 2 ^ t : ℕ) : ℝ) := by
    have h0 : 0 < m + 2 ^ t := by omega
    exact_mod_cast h0
  have hle : ((m + 2 ^ t : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ t := by
    have h0 : m + 2 ^ t ≤ 2 * 2 ^ t := by omega
    exact_mod_cast h0
  have hcast : (t : ℝ) ≤ ((Nat.log 2 (m + 2 ^ t) : ℕ) : ℝ) := by exact_mod_cast hlog
  have hnum : (t : ℝ) ^ 3 ≤ ((Nat.log 2 (m + 2 ^ t) : ℕ) : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg t) hcast 3
  exact div_le_div₀ (by positivity) hnum hpos hle

end OMA.S142ls

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2.H2 := by
  intro k t hk
  obtain ⟨S, hS, hf, hcard⟩ := OMA.S142ls.exists_maximizer k (2 ^ t)
  refine ⟨S.image (· + 2 ^ t), OMA.S142ls.translate_free (by omega) hf, ?_⟩
  have hc : (S.image (· + 2 ^ t)).card = Erdos142.r k (2 ^ t) := by
    rw [Finset.card_image_of_injective _ (add_left_injective (2 ^ t)), hcard]
  have hterm : ∀ n ∈ S.image (· + 2 ^ t),
      (t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t) ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hb := Finset.mem_Icc.mp (hS hm)
    exact OMA.S142ls.term_bound hb.1 hb.2
  have hsum := Finset.card_nsmul_le_sum (S.image (· + 2 ^ t)) _ _ hterm
  rw [hc, nsmul_eq_mul] at hsum
  have h2 : (0 : ℝ) < 2 * (2 : ℝ) ^ t := by positivity
  calc (t : ℝ) ^ 3 * (Erdos142.r k (2 ^ t) : ℝ)
      = (2 * (2 : ℝ) ^ t) *
          ((Erdos142.r k (2 ^ t) : ℝ) * ((t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t))) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum h2.le
