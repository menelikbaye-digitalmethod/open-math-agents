import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R60.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H1.R2.H1.R1
-- Credit: @lnv-louis

lemma OMA.int_eq_of_zmod_eq {M : ℕ} {u v : ℤ} (h : (u : ZMod M) = (v : ZMod M))
    (hlt : |u - v| < M) : u = v := by
  have hd : (M : ℤ) ∣ u - v := (ZMod.intCast_eq_intCast_iff_dvd_sub v u M).1 h.symm
  have := Int.eq_zero_of_abs_lt_dvd hd hlt
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1.H2 := by
  intro N k hk B hB x d hd hall
  classical
  have hex : ∀ i : ℕ, ∃ n : ℕ, i < k → n ∈ B ∧
      (n : ZMod (4 * N + 1)) = x + (i : ZMod (4 * N + 1)) * d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨n, hn, he⟩ := Finset.mem_image.1 (hall i hi)
      exact ⟨n, fun _ => ⟨hn, by simpa [nsmul_eq_mul] using he⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose b hb using hex
  have hbd : ∀ i, i < k → 1 ≤ b i ∧ b i ≤ N := fun i hi =>
    Finset.mem_Icc.1 (hB (hb i hi).1)
  set δ : ℤ := (b 1 : ℤ) - b 0 with hδ
  have hstep : ∀ i, i + 1 < k → (b (i + 1) : ℤ) - b i = δ := by
    intro i hi
    have h1 := hbd (i + 1) hi
    have h2 := hbd i (by omega)
    have h3 := hbd 1 (by omega)
    have h4 := hbd 0 (by omega)
    apply OMA.int_eq_of_zmod_eq (M := 4 * N + 1)
    · rw [hδ]
      push_cast
      rw [(hb (i + 1) hi).2, (hb i (by omega)).2, (hb 1 (by omega)).2, (hb 0 (by omega)).2]
      push_cast
      ring
    · rw [abs_lt]
      constructor <;> push_cast <;> omega
  have hlin : ∀ i, i < k → (b i : ℤ) = b 0 + i * δ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have := hstep j hj
      rw [ih (by omega)] at this
      push_cast
      linarith
  have hδ0 : δ ≠ 0 := by
    intro h0
    apply hd
    have e : b 1 = b 0 := by omega
    have e1 := (hb 1 (by omega)).2
    have e0 := (hb 0 (by omega)).2
    rw [e, e0] at e1
    simpa using e1
  rcases lt_or_gt_of_ne hδ0 with hneg | hpos
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = -δ := ⟨(-δ).toNat, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨b (k - 1), t, by omega, fun i hi => ?_⟩
    have hj : ((k - 1 - i : ℕ) : ℤ) = (k : ℤ) - 1 - i := by omega
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have e : ((b (k - 1) + i * t : ℕ) : ℤ) = b (k - 1 - i) := by
      push_cast
      rw [ht, hlin (k - 1) (by omega), hlin (k - 1 - i) (by omega), hj, hk1]
      ring
    have e' : b (k - 1) + i * t = b (k - 1 - i) := by exact_mod_cast e
    rw [e']
    exact (hb _ (by omega)).1
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = δ := ⟨δ.toNat, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨b 0, t, by omega, fun i hi => ?_⟩
    have e : ((b 0 + i * t : ℕ) : ℤ) = b i := by
      push_cast
      rw [ht, hlin i hi]
    have e' : b 0 + i * t = b i := by exact_mod_cast e
    rw [e']
    exact (hb i hi).1
