import OMAReductions.R_Erdos1221_erdos_1221_parts_i_R1

-- Credit: @Oceanswave
/-! Fractional-part `[0, 1)` normalization of `rSpan`, finite `ciSup` witness extraction,
and `ENNReal` `limsup`/`iInf` lower bound for `Erdos1221.erdos_1221.parts.i.R1.H1`. -/

open Filter
open scoped ENNReal

private lemma rSpan_fract_eq (a : ℕ → ℝ) (n r i : ℕ) :
    Erdos1221.rSpan (fun k => Int.fract (a k)) n r i = Erdos1221.rSpan a n r i := by
  have hpts : Erdos1221.pts (fun k => Int.fract (a k)) n = Erdos1221.pts a n := by
    funext j
    simp [Erdos1221.pts, Int.fract_fract]
  unfold Erdos1221.rSpan Erdos1221.unrolled Erdos1221.sortedPoint
  rw [hpts]

theorem OMA.solution : OMA.R_Erdos1221_erdos_1221_parts_i_R1.H1 := by
  intro h2 K
  let M : ℕ := ⌈max K 0⌉₊
  have hKM : K ≤ (M : ℝ) := (le_max_left K 0).trans (Nat.le_ceil _)
  obtain ⟨R, hR⟩ := h2 M
  rw [eventually_atTop]
  refine ⟨R, fun r hr => ?_⟩
  have hlt : ENNReal.ofReal ((r : ℝ) + K) < ENNReal.ofReal ((r + M + 1 : ℕ) : ℝ) := by
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    push_cast
    linarith
  refine lt_of_lt_of_le hlt ?_
  unfold Erdos1221.bigLambda
  refine le_iInf fun a => le_iInf fun hainj => ?_
  let b : ℕ → ℝ := fun k => Int.fract (a k)
  have hb_range : ∀ k, 0 ≤ b k ∧ b k < 1 := fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  refine Filter.le_limsup_of_frequently_le ?_
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hnN, i, hi⟩ := hR r hr b hb_range hainj N
  refine ⟨n, hnN, ?_⟩
  have hle_max : Erdos1221.rSpan a n r i ≤ Erdos1221.maxSpan a n r := by
    unfold Erdos1221.maxSpan
    exact le_ciSup (f := fun j : Fin n => Erdos1221.rSpan a n r j)
      (Set.Finite.bddAbove (Set.finite_range _)) i
  have hspan_eq : Erdos1221.rSpan b n r i = Erdos1221.rSpan a n r i := rSpan_fract_eq a n r i
  rw [hspan_eq] at hi
  have hmul : ((r + M + 1 : ℕ) : ℝ) ≤ (n : ℝ) * Erdos1221.maxSpan a n r :=
    hi.trans (mul_le_mul_of_nonneg_left hle_max (Nat.cast_nonneg n))
  exact ENNReal.ofReal_le_ofReal hmul
