import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R3

namespace OMA.S142tr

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

end OMA.S142tr

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3.H2 := by
  intro k N t hk
  obtain ⟨S, hS, hf, hcard⟩ := OMA.S142tr.exists_maximizer k N
  refine ⟨S.image (· + t), ?_, OMA.S142tr.translate_free (by omega) hf, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hb := Finset.mem_Icc.mp (hS hy)
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective t), hcard]
