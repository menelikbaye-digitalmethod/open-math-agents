import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1.H2 := by
  classical
  intro k N p hk hp A hA hfree T zs ⟨a, d, zc, tt⟩
  exfalso
  have _hp : NeZero p := ⟨by omega⟩
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (by omega : 1 < k)
  have zm (i : ℕ) (hi : i < k) : a + i • d ∈ T := tt ▸ ⟨i, by exact_mod_cast hi, rfl⟩
  have hd : d ≠ 0 := fun he => hk'.ne <| by
    have hs : T = {a} := Set.Subset.antisymm (by rw [tt, he]; rintro _ ⟨_, -, rfl⟩; simp)
      (Set.singleton_subset_iff.2 (by simpa using zm 0 (by omega)))
    simpa [hs] using zc
  have hex : ∀ i < k, ∃ x ∈ A, (x : ZMod p) = a + i • d := fun i hi => zs (zm i hi)
  choose! x hxA hxp using hex
  have hx_le (i : ℕ) (hi : i < k) : x i ≤ N := (mem_Icc.1 (hA (hxA i hi))).2
  have hmid (i : ℕ) (hi2 : i + 2 < k) : x (i + 2) + x i = 2 * x (i + 1) := by
    have hmod : ((x (i + 2) + x i : ℕ) : ZMod p) = ((2 * x (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [hxp (i + 2) hi2, hxp i (by omega), hxp (i + 1) (by omega)]
      simp only [nsmul_eq_mul]; push_cast; ring
    have hv := congrArg ZMod.val hmod
    have := hx_le (i + 2) hi2; have := hx_le i (by omega); have := hx_le (i + 1) (by omega)
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have hz : ∀ i, (i < k → (x i : ℤ) = x 0 + i * ((x 1 : ℤ) - x 0)) ∧
      (i + 1 < k → (x (i + 1) : ℤ) = x 0 + (i + 1 : ℕ) * ((x 1 : ℤ) - x 0)) := by
    intro i
    induction i with
    | zero => exact ⟨fun _ => by simp, fun _ => by push_cast; ring⟩
    | succ i ih =>
      refine ⟨ih.2, fun hi2 => ?_⟩
      have e0 := ih.1 (by omega)
      have e1 := ih.2 (by omega)
      have em : (x (i + 2) : ℤ) + x i = 2 * x (i + 1) := by exact_mod_cast hmid i hi2
      push_cast at e1 ⊢
      linarith
  have hx01 : x 0 ≠ x 1 := fun heq => hd <| by
    have h0 := hxp 0 (by omega); have h1 := hxp 1 (by omega)
    rw [heq] at h0
    simpa using (add_left_cancel (h0.symm.trans h1)).symm
  obtain ⟨a₀, δ, hδ, hmem⟩ : ∃ a₀ δ : ℕ, 0 < δ ∧ ∀ j < k, a₀ + j * δ ∈ A := by
    rcases lt_or_gt_of_ne hx01 with hlt | hgt
    · refine ⟨x 0, x 1 - x 0, by omega, fun j hj => ?_⟩
      have heq : x 0 + j * (x 1 - x 0) = x j := by
        exact_mod_cast (by push_cast [Nat.cast_sub hlt.le]; linarith [(hz j).1 hj] :
          ((x 0 + j * (x 1 - x 0) : ℕ) : ℤ) = x j)
      exact heq ▸ hxA j hj
    · refine ⟨x (k - 1), x 0 - x 1, by omega, fun j hj => ?_⟩
      have heq : x (k - 1) + j * (x 0 - x 1) = x (k - 1 - j) := by
        exact_mod_cast (by
          push_cast [Nat.cast_sub hgt.le]
          rw [(hz (k - 1)).1 (by omega), (hz (k - 1 - j)).1 (by omega), Nat.cast_sub (by omega : j ≤ k - 1)]
          ring : ((x (k - 1) + j * (x 0 - x 1) : ℕ) : ℤ) = x (k - 1 - j))
      exact heq ▸ hxA (k - 1 - j) (by omega)
  let P := (range k).image fun j => a₀ + j * δ
  have hf : Function.Injective (fun j => a₀ + j * δ) :=
    fun i j hij => Nat.eq_of_mul_eq_mul_right hδ (Nat.add_left_cancel hij)
  have hPc : P.card = k := by simp [P, card_image_of_injective _ hf]
  have hPs : (P : Set ℕ) ⊆ A := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    exact hmem j (mem_range.1 hj)
  exact hk'.not_ge (hfree P hPs ⟨a₀, δ, by simp [hPc], by ext; simp [P]⟩)
