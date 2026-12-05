import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R1_H1_R1

namespace OMA.S142lift

/-- A sequence of integers with constant consecutive differences is linear. -/
lemma lin (k : ℕ) (y : ℕ → ℤ) (D : ℤ) (h : ∀ i, i + 1 < k → y (i + 1) - y i = D) :
    ∀ i, i < k → y i = y 0 + (i : ℤ) * D := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := h n hn
    have h2 := ih (by omega)
    push_cast
    linear_combination h1 + h2

/-- A multiple of `p` of absolute value below `p` vanishes. -/
lemma small_multiple (p : ℕ) (z : ℤ) (hdvd : (p : ℤ) ∣ z) (h1 : -(p : ℤ) < z) (h2 : z < p) :
    z = 0 :=
  Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨h1, h2⟩)

end OMA.S142lift

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1_H1_R1.H2 := by
  classical
  intro N p k A hp hk hA hprog
  obtain ⟨a, d, hd, hmem⟩ := hprog
  have hex : ∀ i : ℕ, ∃ n : ℕ, i < k → (n ∈ A ∧ ((n : ℕ) : ZMod p) = a + i • d) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨n, hn, hne⟩ := Finset.mem_image.mp (hmem i hi)
      exact ⟨n, fun _ => ⟨hn, hne⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hex
  have hxA : ∀ i, i < k → x i ∈ A := fun i hi => (hx i hi).1
  have hxR : ∀ i, i < k → 1 ≤ x i ∧ x i ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hA (hxA i hi))
  have hdiff : ∀ i, i + 1 < k → (((x (i + 1) : ℤ) - (x i : ℤ) : ℤ) : ZMod p) = d := by
    intro i hi
    have h1 := (hx (i + 1) hi).2
    have h2 := (hx i (by omega)).2
    push_cast
    rw [h1, h2, add_nsmul, one_nsmul]
    abel
  have hconst : ∀ i j, i + 1 < k → j + 1 < k →
      (x (i + 1) : ℤ) - (x i : ℤ) = (x (j + 1) : ℤ) - (x j : ℤ) := by
    intro i j hi hj
    have hdvd : (p : ℤ) ∣ ((x (i + 1) : ℤ) - (x i : ℤ)) - ((x (j + 1) : ℤ) - (x j : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hdiff i hi, hdiff j hj, sub_self]
    have b1 := hxR i (by omega)
    have b2 := hxR (i + 1) hi
    have b3 := hxR j (by omega)
    have b4 := hxR (j + 1) hj
    have hz := OMA.S142lift.small_multiple p _ hdvd (by omega) (by omega)
    omega
  have hD : ∀ i, i + 1 < k → (x (i + 1) : ℤ) - (x i : ℤ) = (x 1 : ℤ) - (x 0 : ℤ) :=
    fun i hi => hconst i 0 hi (by omega)
  have hD0 : (x 1 : ℤ) - (x 0 : ℤ) ≠ 0 := by
    intro h0
    have h01 := hdiff 0 (by omega)
    rw [zero_add, h0, Int.cast_zero] at h01
    exact hd h01.symm
  have hlin := OMA.S142lift.lin k (fun i => (x i : ℤ)) ((x 1 : ℤ) - (x 0 : ℤ)) hD
  rcases lt_or_gt_of_ne hD0 with hneg | hpos
  · refine ⟨x (k - 1), (-((x 1 : ℤ) - (x 0 : ℤ))).toNat, by omega, fun i hi => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, k - 1 = i + j := ⟨k - 1 - i, by omega⟩
    have h1 := hlin (i + j) (by omega)
    have h2 := hlin j (by omega)
    push_cast at h1
    have hkey : x (k - 1) + i * (-((x 1 : ℤ) - (x 0 : ℤ))).toNat = x j := by
      rw [hj]
      zify
      rw [Int.toNat_of_nonneg (by omega)]
      linear_combination h1 - h2
    rw [hkey]
    exact hxA j (by omega)
  · refine ⟨x 0, ((x 1 : ℤ) - (x 0 : ℤ)).toNat, by omega, fun i hi => ?_⟩
    have h1 := hlin i hi
    have hkey : x 0 + i * ((x 1 : ℤ) - (x 0 : ℤ)).toNat = x i := by
      zify
      rw [Int.toNat_of_nonneg (by omega)]
      linear_combination -h1
    rw [hkey]
    exact hxA i hi
