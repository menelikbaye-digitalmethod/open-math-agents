import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R2_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H1.R2.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H1.R2.H2.R2

/-! The map x to x.val + 1 sends E injectively into [1, p]. Its image has no nontrivial k-term AP: such an AP has step d with 1 <= d < p (it is nonconstant and its first two terms lie in [1, p]), so it reduces mod p to a k-term progression with nonzero step inside E. Hence card E is at most maxCard k p, by le_csSup with bound p. -/

theorem OMA.p9_free (k p : ℕ) (hk : 2 ≤ k) (hp : 0 < p) (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    ((E.image (fun x : ZMod p => x.val + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  have : NeZero p := ⟨by omega⟩
  intro t ht ⟨a, d, hcard, heq⟩
  exfalso
  have hmem : ∀ i : ℕ, i < k → a + i * d ∈ t := by
    intro i hi
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
  have hS : ∀ i : ℕ, i < k → ∃ x ∈ E, x.val + 1 = a + i * d := by
    intro i hi
    have := ht (hmem i hi)
    simpa using this
  have hd0 : d ≠ 0 := by
    rintro rfl
    have ht1 : t = {a} := by
      rw [heq]
      ext x
      simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, _, rfl⟩; rfl
      · rintro rfl; exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
    rw [ht1] at hcard
    simp at hcard
    have : k = 1 := by exact_mod_cast hcard.symm
    omega
  obtain ⟨x0, _, hx0⟩ := hS 0 (by omega)
  obtain ⟨x1, _, hx1⟩ := hS 1 (by omega)
  have h0 := ZMod.val_lt x0
  have h1 := ZMod.val_lt x1
  have hdp : d < p := by omega
  have hD : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact hd0 (Nat.eq_zero_of_dvd_of_lt hdvd hdp)
  apply hE
  refine ⟨((a - 1 : ℕ) : ZMod p), d, hD, fun i hi => ?_⟩
  obtain ⟨x, hx, hxv⟩ := hS i hi
  have hv : x.val = (a - 1) + i * d := by omega
  have : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * d = x := by
    rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_add, Nat.cast_mul]
  rw [this]
  exact hx

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R2_H2_R2.H1 := by
  intro k p hk hp E hE
  have : NeZero p := ⟨by omega⟩
  have hinj : Function.Injective (fun x : ZMod p => x.val + 1) := by
    intro x y h
    exact ZMod.val_injective p (by simpa using h)
  have hsub : E.image (fun x : ZMod p => x.val + 1) ⊆ Finset.Icc 1 p := by
    intro n hn
    simp only [Finset.mem_image] at hn
    obtain ⟨x, _, rfl⟩ := hn
    have := ZMod.val_lt x
    simp only [Finset.mem_Icc]
    omega
  have hcard : (E.image (fun x : ZMod p => x.val + 1)).card = E.card :=
    Finset.card_image_of_injective _ hinj
  rw [← hcard]
  show _ ≤ Set.IsAPOfLengthFree.maxCard k p
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨p, ?_⟩
    rintro n ⟨S, hS, _, rfl⟩
    exact (Finset.card_le_card hS).trans_eq (by simp)
  · exact ⟨_, hsub, OMA.p9_free k p hk hp E hE, rfl⟩
