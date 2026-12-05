import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1

/-! Averaging the weighted coordinate sum over integer translates. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1.H2 := by
  classical
  intro k
  let c := k * k + 1
  refine ⟨Real.log (c : ℝ), ?_⟩
  intro N S hN hS hm
  let B := Fintype.piFinset (fun _ : Fin k => Finset.range N)
  let P := B ×ˢ S
  let w (x : Fin k → ℕ) := ∑ j : Fin k, j.val * x j
  let b := k * k * N
  have box {x} (hx : x ∈ B) (j : Fin k) : x j < N :=
    Finset.mem_range.mp (Fintype.mem_piFinset.mp hx j)
  have bound {x} (hx : x ∈ B) : w x ≤ b := by
    calc
      w x ≤ ∑ _j : Fin k, k * N := Finset.sum_le_sum fun j _ =>
        Nat.mul_le_mul j.isLt.le (box hx j).le
      _ = b := by simp [b, Nat.mul_assoc]
  let f (p : (Fin k → ℕ) × ℕ) := b + p.2 - w p.1 - 1
  let T := Finset.range (c * N)
  have maps : ∀ p ∈ P, f p ∈ T := by
    intro p hp
    obtain ⟨hx, hs⟩ := Finset.mem_product.mp hp
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hS hs)
    apply Finset.mem_range.mpr
    change b + p.2 - w p.1 - 1 < c * N
    dsimp [c, b]
    rw [Nat.add_mul, one_mul]
    omega
  have hc : 0 < c := Nat.succ_pos _
  have hn : 0 < N := by omega
  have hT : 0 < T.card := by simpa [T] using Nat.mul_pos hc hn
  have hP : P.card = N ^ k * S.card := by simp [P, B, Fintype.card_piFinset]
  let avg := (P.card : ℝ) / T.card
  have hTr : (0 : ℝ) < T.card := by exact_mod_cast hT
  have hav : T.card • avg ≤ (P.card : ℝ) := by
    rw [nsmul_eq_mul]
    dsimp [avg]
    field_simp <;> rfl
  obtain ⟨y, _, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    maps (Finset.card_pos.mp hT) hav
  let F := P.filter (fun p => f p = y)
  let A := F.image Prod.fst
  have shift {p} (hp : p ∈ F) : (p.2 : ℤ) = (y : ℤ) + 1 - b + w p.1 := by
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hs⟩ := Finset.mem_product.mp hp
    have hw := bound hx
    have hl := (Finset.mem_Icc.mp (hS hs)).1
    change b + p.2 - w p.1 - 1 = y at he
    omega
  have hcard : A.card = F.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    apply Prod.ext he
    have h₁ := shift hp
    have h₂ := shift hq
    change p.1 = q.1 at he
    rw [he] at h₁
    omega
  change avg ≤ (F.card : ℝ) at hy
  rw [← hcard] at hy
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hm
  have hNr : (0 : ℝ) < N := by exact_mod_cast hn
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  dsimp [avg] at hy
  rw [hP] at hy
  simp only [T, Finset.card_range, Nat.cast_mul, Nat.cast_pow] at hy
  have hAr : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hy
  refine ⟨(y : ℤ) + 1 - b, A, by exact_mod_cast hAr, ?_, ?_, ?_⟩
  · intro x hx j
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact box (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1 j
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2, shift hp⟩
  · rw [← Real.log_mul (by positivity) hcr.ne']
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ hAr).2
    have havg := (div_le_iff₀ (mul_pos hcr hNr)).1 hy
    field_simp
    nlinarith [mul_nonneg (le_of_lt hAr) (le_of_lt (mul_pos hcr hNr))]
