import OMAReductions.R_mse_3099983_R1

open Finset OMA.S_mse_3099983

/-- A common square multiplier clears every denominator in a finite set of
nonnegative rationals. The product with one factor erased avoids division. -/
private theorem clear_grid_entries (S : Finset ℚ) (hs : ∀ x ∈ S, 0 ≤ x) :
    ∃ D : ℕ, 0 < D ∧ ∃ f : ℚ → ℕ, ∀ x ∈ S, (f x : ℚ) = (D : ℚ)^2 * x := by
  let D := ∏ x ∈ S, x.den
  let cofactor (x : ℚ) := ∏ y ∈ S.erase x, y.den
  refine ⟨D, Finset.prod_pos (fun x _ => x.den_pos), fun x => D * cofactor x * x.num.toNat, ?_⟩
  intro x hx
  have hd : (x.den : ℚ) * cofactor x = D := by
    exact_mod_cast Finset.mul_prod_erase S Rat.den hx
  have hn : (x.num.toNat : ℚ) = x.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hs x hx))
  have he : (x.num : ℚ) = x * x.den :=
    (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
  push_cast
  rw [hn, he]
  calc
    _ = (D : ℚ) * ((x.den : ℚ) * cofactor x) * x := by ring
    _ = _ := by rw [hd]; ring

theorem OMA.solution : OMA.R_mse_3099983_R1.H2 := by
  intro A B ha _ grid
  let m := A.min' ha
  let U := A.image (fun a => a - m)
  let V := B.image (fun b => b + m)
  have translated : ∀ u ∈ U, ∀ v ∈ V, IsSquare (u + v) := by
    intro u hu v hv
    obtain ⟨a, ha', rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hv
    simpa only [sub_add_add_cancel] using grid a ha' b hb'
  have nonneg : ∀ x ∈ U ∪ V, 0 ≤ x := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨a, h, rfl⟩ := mem_image.mp hx
      exact sub_nonneg.mpr (A.min'_le a h)
    · obtain ⟨b, h, rfl⟩ := mem_image.mp hx
      simpa only [add_comm b] using (grid m (A.min'_mem ha) b h).nonneg
  obtain ⟨D, hD, f, hf⟩ := clear_grid_entries (U ∪ V) nonneg
  have inj : Set.InjOn f (↑(U ∪ V) : Set ℚ) := by
    intro x hx y hy h
    have e := congrArg (fun n : ℕ => (n : ℚ)) h
    rw [hf x hx, hf y hy] at e
    exact mul_left_cancel₀ (by positivity : (D : ℚ)^2 ≠ 0) e
  refine ⟨U.image f, V.image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn (inj.mono (by simp))]
    exact card_image_of_injective _ sub_left_injective
  · rw [card_image_of_injOn (inj.mono (by simp))]
    exact card_image_of_injective _ (fun x y h => add_right_cancel h)
  · intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    apply Rat.isSquare_natCast_iff.mp
    rw [Nat.cast_add, hf x (mem_union_left _ hx), hf y (mem_union_right _ hy), ← mul_add]
    exact (IsSquare.sq (D : ℚ)).mul (translated x hx y hy)
