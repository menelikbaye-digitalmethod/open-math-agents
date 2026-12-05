import FormalConjectures.Other.VCDimConvex

open VCDimConvex Cardinal Set
open scoped EuclideanGeometry Pointwise

theorem OMA.solution : type_of% @VCDimConvex.exists_infinite_convex_r3_shatters := by
  obtain ⟨e⟩ : Nonempty (Set ℕ ≃ ℝ) :=
    Cardinal.eq.mp (by rw [mk_set, mk_nat, two_power_aleph0, mk_real])
  let a (k : ℕ) : ℝ³ := !₂[0, (k : ℝ), (k : ℝ) ^ 2]
  let E : Set ℝ³ := {p | ∃ (S : Set ℕ) (k : ℕ), k ∈ S ∧ p = !₂[e S, (k : ℝ), e S ^ 2 + (k : ℝ) ^ 2]}
  let C : Set ℝ³ := {p | p 0 ^ 2 + p 1 ^ 2 < p 2} ∪ E
  refine ⟨range a, C, infinite_range_of_injective fun k l h => by simpa [a] using congr_arg (· 1) h, ?_, ?_⟩
  · have hf : ∀ p ∈ C, p 0 ^ 2 + p 1 ^ 2 ≤ p 2 := by
      rintro p (h | ⟨_, _, _, rfl⟩)
      exacts [h.le, by simp]
    intro p hp q hq s t hs ht hst
    obtain rfl : t = 1 - s := by linarith
    rcases hs.eq_or_lt with rfl | hs'
    · simpa using hq
    rcases ht.eq_or_lt with ht0 | ht'
    · obtain rfl : s = 1 := by linarith
      simpa using hp
    by_cases hpq : p = q
    · subst hpq; simpa [← add_smul] using hp
    left
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_contra! h
    have h1 := hf p hp
    have h2 := hf q hq
    have hst' := mul_pos hs' ht'
    have h0 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ 0 := by
      nlinarith only [h, hst', mul_nonneg hs (sub_nonneg.2 h1), mul_nonneg ht (sub_nonneg.2 h2)]
    have hx : p 0 = q 0 := by nlinarith only [h0, sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
    have hy : p 1 = q 1 := by nlinarith only [h0, sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
    have hz : p 2 = q 2 := by
      rw [hx, hy] at h h1
      ring_nf at h
      nlinarith only [h, h1, h2, hs', ht']
    exact hpq (by ext i; fin_cases i; exacts [hx, hy, hz])
  · intro B hBA
    let S : Set ℕ := {k | a k ∈ B}
    let t : ℝ³ := !₂[-e S, 0, -e S ^ 2]
    have key (k : ℕ) : a k ∈ t +ᵥ C ↔ k ∈ S := by
      rw [mem_vadd_set_iff_neg_vadd_mem]
      have : -t +ᵥ a k = !₂[e S, (k : ℝ), e S ^ 2 + (k : ℝ) ^ 2] := by
        ext i; fin_cases i <;> simp [a, t]
      rw [this]
      simp [C, E, e.injective.eq_iff]
    refine ⟨t +ᵥ C, ⟨_, rfl⟩, Set.ext fun x => ⟨by rintro ⟨⟨k, rfl⟩, h⟩; exact (key k).1 h, fun h => by
      obtain ⟨k, rfl⟩ := hBA h; exact ⟨⟨k, rfl⟩, (key k).2 h⟩⟩⟩
