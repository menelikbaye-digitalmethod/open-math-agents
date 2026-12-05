import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R2_H2_R1
import Mathlib

theorem e142H1 : ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  intro k N p hk hNp S hS hfree
  have hp0 : 0 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have hlt : ∀ x ∈ S, x < p := fun x hx => by
    have := (Finset.mem_Icc.mp (hS hx)).2; omega
  have hval : ∀ x ∈ S, ((x : ZMod p)).val = x := fun x hx => ZMod.val_cast_of_lt (hlt x hx)
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have := congrArg ZMod.val hxy
    simpa [hval x hx, hval y hy] using this
  · rintro ⟨a, d, hd, hmem⟩
    set g : ℕ → ℕ := fun i => (a + (i : ZMod p) * d).val with hg
    have hgS : ∀ i < k, g i ∈ S := by
      intro i hi
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hmem i hi)
      simp only [hg, ← hxe, hval x hx]; exact hx
    have hgcast : ∀ i, ((g i : ℕ) : ZMod p) = a + (i : ZMod p) * d := fun i => ZMod.natCast_zmod_val _
    have hbound : ∀ i < k, 1 ≤ g i ∧ g i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hgS i hi))
    set D : ℤ := (g 1 : ℤ) - g 0 with hD
    have hstep : ∀ i, i + 1 < k → (g (i + 1) : ℤ) - g i = D := by
      intro i hi
      have h1 := hbound (i + 1) hi
      have h2 := hbound i (by omega)
      have h3 := hbound 1 (by omega)
      have h4 := hbound 0 (by omega)
      have hdiv : (p : ℤ) ∣ ((g (i + 1) : ℤ) - g i) - D := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast [hD, hgcast]
        ring
      have habs : |((g (i + 1) : ℤ) - g i) - D| < p := by
        rw [abs_lt]; constructor <;> push_cast [hD] <;> omega
      have := Int.eq_zero_of_abs_lt_dvd hdiv habs
      linarith
    have hlin : ∀ i, i < k → (g i : ℤ) = g 0 + i * D := by
      intro i
      induction i with
      | zero => intro; simp
      | succ i ih =>
        intro hi
        have := hstep i hi
        have := ih (by omega)
        push_cast; linarith
    have hD0 : D ≠ 0 := by
      intro h0
      apply hd
      have : ((g 1 : ℤ) : ZMod p) = ((g 0 : ℤ) : ZMod p) := by
        congr 1; linarith
      push_cast [hgcast] at this
      simpa using this
    rcases lt_or_gt_of_ne hD0 with hneg | hpos
    · apply hfree
      refine ⟨g (k - 1), (-D).toNat, by omega, ?_⟩
      intro i hi
      have hidx : k - 1 - i < k := by omega
      have e1 := hlin (k - 1 - i) hidx
      have e2 := hlin (k - 1) (by omega)
      have : (g (k - 1) + i * (-D).toNat : ℕ) = g (k - 1 - i) := by
        have hto : ((-D).toNat : ℤ) = -D := Int.toNat_of_nonneg (by omega)
        zify
        rw [hto, e1, e2]
        push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show i ≤ k - 1 by omega)]
        ring
      rw [this]; exact hgS _ hidx
    · apply hfree
      refine ⟨g 0, D.toNat, by omega, ?_⟩
      intro i hi
      have e1 := hlin i hi
      have : (g 0 + i * D.toNat : ℕ) = g i := by
        have hto : (D.toNat : ℤ) = D := Int.toNat_of_nonneg (by omega)
        zify; rw [hto, e1]
      rw [this]; exact hgS i hi

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R2_H2_R1.H1 := e142H1
