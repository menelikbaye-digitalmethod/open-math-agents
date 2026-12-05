import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2_H1_R1

/-! Progressions in the embedded interval lift because their second differences cannot wrap. -/

private theorem containsProgression (A : Finset ℕ) {k : ℕ} (hk : 3 ≤ k)
    (b e : ℕ) (he : e ≠ 0) (h : ∀ i < k, b + i * e ∈ A) :
    ¬ (A : Set ℕ).IsAPOfLengthFree k := by
  let S := (Finset.range k).image (fun i => b + i * e)
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i _ j _ hij
    exact mul_right_cancel₀ he (Nat.add_left_cancel hij)
  intro hfree
  have hsubset : (S : Set ℕ) ⊆ (A : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact h i (Finset.mem_range.mp hi)
  have hAP : (S : Set ℕ).IsAPOfLength k := by
    refine ⟨b, e, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hcard]
    · ext x
      simp [S]
  have hk' : k ≤ 1 := ENat.natCast_le_natCast.mp (hfree _ hsubset hAP)
  omega

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2_H1_R1.H2 := by
  intro N k hN hk A hA
  let : NeZero (3 * N) := ⟨by omega⟩
  let c : ℕ → ZMod (3 * N) := fun n => n
  have hcast (m : ℕ) (hm : m ∈ A) : (c m).val = m :=
    ZMod.val_natCast_of_lt (by
      have hmN := (Finset.mem_Icc.mp (hA hm)).2
      omega)
  have hci : Set.InjOn c (A : Set ℕ) := by
    intro m hm n hn h
    simpa only [hcast m hm, hcast n hn] using congrArg ZMod.val h
  refine ⟨A.image c, Finset.card_image_of_injOn hci, ?_⟩
  intro a d hinj hmem
  let x (i : ℕ) := (a + (i : ZMod (3 * N)) * d).val
  have hx (i : ℕ) (hi : i < k) : x i ∈ A := by
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (hmem ⟨i, hi⟩)
    have hxy : y = x i := (hcast y hy).symm.trans (congrArg ZMod.val heq)
    exact hxy ▸ hy
  have hxN (i : ℕ) (hi : i < k) : x i ≤ N :=
    (Finset.mem_Icc.mp (hA (hx i hi))).2
  have hdiff : x 0 ≠ x 1 := by
    intro h01
    have heq : (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ :=
      hinj (by simpa only [x, ZMod.natCast_zmod_val] using
        congrArg (fun t : ℕ => (t : ZMod (3 * N))) h01)
    have := congrArg Fin.val heq
    contradiction
  have hrec (i : ℕ) (hi : i + 2 < k) : x (i + 2) + x i = 2 * x (i + 1) := by
    have hc : ((x (i + 2) + x i : ℕ) : ZMod (3 * N)) =
        ((2 * x (i + 1) : ℕ) : ZMod (3 * N)) := by
      push_cast
      simp only [x, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_ofNat]
      ring
    have hl : x (i + 2) + x i < 3 * N := by
      have := hxN (i + 2) hi
      have := hxN i (by omega)
      omega
    have hr : 2 * x (i + 1) < 3 * N := by
      have := hxN (i + 1) (by omega)
      omega
    simpa only [ZMod.val_natCast_of_lt hl, ZMod.val_natCast_of_lt hr] using
      congrArg ZMod.val hc
  let s : ℤ := (x 1 : ℤ) - x 0
  have hs : s ≠ 0 := by
    intro heq
    exact hdiff (by dsimp [s] at heq; omega)
  have hlinear (i : ℕ) (hi : i < k) : (x i : ℤ) = x 0 + (i : ℤ) * s := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hz : i = 0
      · subst i
        simp
      by_cases ho : i = 1
      · subst i
        simp [s]
      let j := i - 2
      have hj : j + 2 = i := by dsimp [j]; omega
      have hstep : (x i : ℤ) + x j = 2 * (x (j + 1) : ℤ) := by
        exact_mod_cast (hj ▸ hrec j (by omega))
      have ha := ih j (by omega) (by omega)
      have hb := ih (j + 1) (by omega) (by omega)
      have hji : (i : ℤ) = j + 2 := by exact_mod_cast hj.symm
      rw [hji]
      push_cast at hb
      nlinarith only [hstep, ha, hb]
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · let e := (-s).toNat
    have heq : (e : ℤ) = -s := Int.toNat_of_nonneg (by omega)
    refine containsProgression A hk (x (k - 1)) e (by omega) ?_
    intro i hi
    have hadd : (k - 1 - i : ℕ) + i = k - 1 := Nat.sub_add_cancel (by omega)
    have hadd' : ((k - 1 - i : ℕ) : ℤ) + i = ((k - 1 : ℕ) : ℤ) := by
      exact_mod_cast hadd
    have hsame : (x (k - 1) : ℤ) + (i : ℤ) * (e : ℤ) = x (k - 1 - i) := by
      rw [heq, hlinear (k - 1) (by omega), hlinear (k - 1 - i) (by omega)]
      nlinarith only [congrArg (fun t : ℤ => t * s) hadd']
    have hnat : x (k - 1) + i * e = x (k - 1 - i) := by exact_mod_cast hsame
    rw [hnat]
    exact hx _ (by omega)
  · let e := s.toNat
    have heq : (e : ℤ) = s := Int.toNat_of_nonneg hpos.le
    refine containsProgression A hk (x 0) e (by omega) ?_
    intro i hi
    have hsame : (x 0 : ℤ) + (i : ℤ) * (e : ℤ) = x i := by
      rw [heq, ← hlinear i hi]
    have hnat : x 0 + i * e = x i := by exact_mod_cast hsame
    rw [hnat]
    exact hx i hi
