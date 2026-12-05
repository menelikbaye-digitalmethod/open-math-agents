import OMAStatements.S_oeis_a001668

/-! The mean number of vacant neighbours of the last vertex is the mean
positive atmosphere of a uniform walk. Absolute summability of its relative
error against the predicted first-order growth law suffices for the
Nienhuis amplitude. The bipartite parity correction need not vanish termwise. -/

namespace OMA.R_oeis_a001668_R1

open OMA.S_oeis_a001668 Filter

private theorem ratio_limit (f : ℕ → ℝ) (hp : ∀ i, 0 < f i)
    (hs : Summable (fun i => f (i+1) / f i - 1)) :
    ∃ A : ℝ, 0 < A ∧ Tendsto f atTop (nhds A) := by
  have hl := Real.summable_log_one_add_of_summable hs
  have hdiff : Summable (fun i => Real.log (f (i+1)) - Real.log (f i)) := by
    refine hl.congr fun i => ?_
    rw [show 1 + (f (i+1) / f i - 1) = f (i+1) / f i by ring,
      Real.log_div (hp _).ne' (hp _).ne']
  have ht := hdiff.hasSum.tendsto_sum_nat
  simp only [Finset.sum_range_sub (fun i => Real.log (f i))] at ht
  have hu := ht.add (tendsto_const_nhds (x := Real.log (f 0)))
  refine ⟨Real.exp ((∑' i, (Real.log (f (i+1)) - Real.log (f i))) + Real.log (f 0)), Real.exp_pos _, ?_⟩
  simpa only [Function.comp_def, sub_add_cancel, Real.exp_log (hp _)] using (Real.continuous_exp.tendsto _).comp hu

/-- Count a walk with a distinguished vacant adjacent endpoint. -/
def H1 : Prop := ∀ n : ℕ, 0 < a n ∧ a (n+1) = Nat.card
  {t : SAW n × (ℤ × ℤ) // HexAdj (t.1.val (Fin.last n)) t.2 ∧ t.2 ∉ Set.range t.1.val}

/-- Summability of the relative errors of the mean positive atmospheres.
Lengths start at one to avoid the zero-length power-law normalization. -/
def H2 : Prop :=
  let μ := Real.sqrt (2 + Real.sqrt 2)
  let p := (11 : ℝ) / 32
  Summable (fun k : ℕ =>
    let n := k+1
    let extensions := Nat.card
      {t : SAW n × (ℤ × ℤ) // HexAdj (t.1.val (Fin.last n)) t.2 ∧ t.2 ∉ Set.range t.1.val}
    (extensions : ℝ) / a n / (μ * (((n:ℝ)+1) / n) ^ p) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001668.main := by
  intro hi hs
  let μ := Real.sqrt (2 + Real.sqrt 2)
  let p := (11 : ℝ) / 32
  let f (k : ℕ) := (a (k+1) : ℝ) / (μ^(k+1) * ((k:ℝ)+1)^p)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hc (k : ℕ) : 0 < (a k : ℝ) := by exact_mod_cast (hi k).1
  have hf (k : ℕ) : 0 < f k := by
    exact div_pos (hc _) (mul_pos (pow_pos hμ _) (Real.rpow_pos_of_pos (by positivity) _))
  have hsum : Summable (fun k => f (k+1) / f k - 1) := by
    refine hs.congr fun k => ?_
    simp only [← (hi _).2]
    dsimp [f, μ, p]
    push_cast
    rw [Real.div_rpow (by positivity) (by positivity)]
    rw [pow_succ _ (k+1)]
    field_simp
  obtain ⟨A,hA,hfA⟩ := ratio_limit f hf hsum
  refine ⟨A,hA,(tendsto_add_atTop_iff_nat 1).1 ?_⟩
  simpa [f, μ, p, Nat.cast_add] using hfA

end OMA.R_oeis_a001668_R1
