import OMAStatements.S_mo_136247

/-!
Proof for mo-136247. Put `η = ζ + ζ⁻¹` and `R = ℤ[η]`. Since `|ζ| = 1`, `ζ⁻¹ = ζ̄`, so `η` is real
and so is every element of `R`; also `η = ζ + ζ^(n-1) ∈ ℤ[ζ]`. Conversely `ζ² = ηζ - 1`, so the
set `{a + bζ : a, b ∈ R}` is a subring containing `ζ`, hence contains `ℤ[ζ]`. If `x = a + bζ` is
real then `b · Im ζ = 0`; either `b = 0` and `x = a ∈ R`, or `ζ` is real, so `ζ = ±1 ∈ R`.
-/

open OMA.S_mo_136247

theorem OMA.solution : type_of% @OMA.S_mo_136247.main := by
  intro n hn ζ hζ x
  have hnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one hn.ne'
  have hζ0 : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hinv : ζ⁻¹ = (starRingEnd ℂ) ζ := Complex.inv_eq_conj hnorm
  have hpowinv : ζ⁻¹ = ζ ^ (n - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : ζ ^ k * ζ = 1 := by rw [← pow_succ]; exact hζ.pow_eq_one
    simp only [Nat.add_sub_cancel]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  set η := ζ + ζ⁻¹ with hη
  have hηim : η.im = 0 := by rw [hη, hinv, Complex.add_im, Complex.conj_im]; ring
  set R := Algebra.adjoin ℤ ({η} : Set ℂ) with hR
  -- elements of R are real
  have hreal : ∀ y ∈ R, y.im = 0 := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz => rw [Set.mem_singleton_iff] at hz; rw [hz]; exact hηim
    | algebraMap r => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | mul a b _ _ ha hb => simp [Complex.mul_im, ha, hb]
  -- η ∈ ℤ[ζ]
  have hηmem : η ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
    rw [hη, hpowinv]
    exact add_mem (Algebra.subset_adjoin (Set.mem_singleton ζ))
      (pow_mem (Algebra.subset_adjoin (Set.mem_singleton ζ)) _)
  have hsq : ζ * ζ = η * ζ - 1 := by
    rw [hη, add_mul, inv_mul_cancel₀ hζ0]; ring
  constructor
  · rintro ⟨hx, hxim⟩
    -- every element of ℤ[ζ] is a + bζ with a, b ∈ R
    have hdecomp : ∀ y ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ), ∃ a ∈ R, ∃ b ∈ R, y = a + b * ζ := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem z hz =>
        rw [Set.mem_singleton_iff] at hz
        exact ⟨0, zero_mem _, 1, one_mem _, by rw [hz]; ring⟩
      | algebraMap r => exact ⟨algebraMap ℤ ℂ r, Subalgebra.algebraMap_mem _ r, 0, zero_mem _, by ring⟩
      | add a b _ _ ha hb =>
        obtain ⟨a1, ha1, b1, hb1, rfl⟩ := ha
        obtain ⟨a2, ha2, b2, hb2, rfl⟩ := hb
        exact ⟨a1 + a2, add_mem ha1 ha2, b1 + b2, add_mem hb1 hb2, by ring⟩
      | mul a b _ _ ha hb =>
        obtain ⟨a1, ha1, b1, hb1, rfl⟩ := ha
        obtain ⟨a2, ha2, b2, hb2, rfl⟩ := hb
        have hηR : η ∈ R := Algebra.subset_adjoin (Set.mem_singleton η)
        refine ⟨a1 * a2 - b1 * b2, sub_mem (mul_mem ha1 ha2) (mul_mem hb1 hb2),
          a1 * b2 + b1 * a2 + b1 * b2 * η,
          add_mem (add_mem (mul_mem ha1 hb2) (mul_mem hb1 ha2)) (mul_mem (mul_mem hb1 hb2) hηR), ?_⟩
        linear_combination (b1 * b2) * hsq
    obtain ⟨a, ha, b, hb, rfl⟩ := hdecomp x hx
    have haim := hreal a ha
    have hbim := hreal b hb
    have : b.re * ζ.im = 0 := by
      have := hxim
      simp [Complex.add_im, Complex.mul_im, haim, hbim] at this
      rcases this with h | h <;> simp [h]
    rcases mul_eq_zero.1 this with h | h
    · have hb0 : b = 0 := Complex.ext h hbim
      rw [hb0, zero_mul, add_zero]; exact ha
    · -- ζ is real, hence ±1
      have hζr : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [h])
      have hsq1 : ζ.re * ζ.re = 1 := by
        have h1 : ‖ζ‖ = |ζ.re| := by rw [hζr, Complex.norm_real, Real.norm_eq_abs]; simp
        rw [hnorm] at h1
        have := abs_mul_abs_self ζ.re
        rw [← h1] at this; linarith
      have hpm : ζ.re = 1 ∨ ζ.re = -1 := by
        have : (ζ.re - 1) * (ζ.re + 1) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.1 this with h | h
        · left; linarith
        · right; linarith
      have hζR : ζ ∈ R := by
        rcases hpm with h1 | h1
        · rw [hζr, h1]; simpa using one_mem R
        · rw [hζr, h1]
          have := Subalgebra.algebraMap_mem R (-1 : ℤ)
          simpa using this
      exact add_mem ha (mul_mem hb hζR)
  · intro hx
    refine ⟨?_, hreal x hx⟩
    have hle : R ≤ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
      rw [hR, Algebra.adjoin_le_iff, Set.singleton_subset_iff]; exact hηmem
    exact hle hx
