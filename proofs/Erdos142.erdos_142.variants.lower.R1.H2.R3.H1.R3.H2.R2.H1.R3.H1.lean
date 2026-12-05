import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R3

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R2.H1.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R2.H1.R3
-- Credit: ＠zanperko (Žan Perko)
-- Lift a subset of ZMod p with no nontrivial k-term progression to a k-AP-free subset of {1, ..., p}.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R3.H1 := by
  intro k p hk hp E hE
  haveI : NeZero p := ⟨hp.ne'⟩
  have hinj : Function.Injective (fun x : ZMod p => x.val + 1) :=
    fun x y h => ZMod.val_injective p (Nat.add_right_cancel h)
  have hcardS : (E.image (fun x : ZMod p => x.val + 1)).card = E.card :=
    Finset.card_image_of_injective E hinj
  have hsub : E.image (fun x : ZMod p => x.val + 1) ⊆ Finset.Icc 1 p := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    have := ZMod.val_lt x
    rw [Finset.mem_Icc]
    omega
  have hfree : (↑(E.image (fun x : ZMod p => x.val + 1)) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
    intro t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have hmem : ∀ i : ℕ, i < k → ∃ x ∈ E, x.val + 1 = a + i * d := by
      intro i hi
      have h1 : a + i • d ∈ t := by
        rw [heq]
        exact ⟨i, by exact_mod_cast hi, rfl⟩
      have h2 := ht h1
      rw [Finset.mem_coe, Finset.mem_image] at h2
      simpa [smul_eq_mul] using h2
    have hd0 : d ≠ 0 := by
      intro hd
      subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        simp only [smul_zero, add_zero, Set.mem_setOf_eq, exists_prop, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, _, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      have hc : t.encard = (k : ℕ∞) := hcard
      rw [ht1, Set.encard_singleton] at hc
      have hc' : (1 : ℕ) = k := by exact_mod_cast hc
      omega
    obtain ⟨x0, _, hx0⟩ := hmem 0 (by omega)
    obtain ⟨x1, _, hx1⟩ := hmem 1 (by omega)
    have hlt1 := ZMod.val_lt x1
    have hdp : d < p := by omega
    have hdz : (d : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd
      omega
    refine hE ⟨(a : ZMod p) - 1, (d : ZMod p), hdz, fun i hi => ?_⟩
    obtain ⟨x, hxE, hx⟩ := hmem i hi
    have hv : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
    have h : ((x.val + 1 : ℕ) : ZMod p) = ((a + i * d : ℕ) : ZMod p) := congrArg _ hx
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h
    rw [hv] at h
    have hxx : x = (a : ZMod p) - 1 + (i : ZMod p) * (d : ZMod p) := by
      linear_combination h
    rw [← hxx]
    exact hxE
  rw [← hcardS]
  refine le_csSup ⟨p, ?_⟩ ⟨_, hsub, hfree, rfl⟩
  rintro n ⟨T, hT, _, rfl⟩
  simpa using Finset.card_le_card hT
