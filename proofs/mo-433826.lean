import OMAStatements.S_mo_433826

open Set Filter MeasureTheory OMA.S_mo_433826
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433826.main) := by
  rintro ⟨D, _, μ, extend, nulls⟩
  let L : Set ℝ := {x | Liouville x}
  have hL : volume L = 0 := volume_setOfPred_liouville
  obtain ⟨hD, hμ⟩ := extend L (NullMeasurableSet.of_null hL)
  obtain ⟨a, b, t, cover, disj, packed, into⟩ :=
    (nulls L).mpr ⟨hD, hμ.trans hL⟩ 1 zero_lt_one
  let J (i : ℕ) := Ico (a i - t i) (b i - t i)
  have pick (i j : ℕ) {u v : ℝ} (huv : u < v) :
      ∃ x ∈ Ioo u v, x + t i ∈ L ∧ x + t j ∈ L := by
    have res (k : ℕ) : ∀ᶠ x in residual ℝ, x + t k ∈ L :=
      (tendsto_residual_of_isOpenMap (Homeomorph.addRight (t k)).continuous
        (Homeomorph.addRight (t k)).isOpenMap).eventually eventually_residual_liouville
    have dense := dense_of_mem_residual ((res i).and (res j))
    obtain ⟨x, h₁, h₂⟩ := dense.inter_open_nonempty (Ioo u v) isOpen_Ioo (nonempty_Ioo.mpr huv)
    exact ⟨x, h₁, h₂⟩
  have pair : Pairwise (fun i j => Disjoint (J i) (J j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hi hj
    obtain ⟨hil, hiu⟩ := hi
    obtain ⟨hjl, hju⟩ := hj
    obtain ⟨z, ⟨hl, hu⟩, hzi, hzj⟩ := pick i j (lt_min hiu hju)
    exact (Set.disjoint_left.mp (packed hij))
      ⟨⟨hil.trans hl.le, (lt_min_iff.mp hu).1⟩, hzi⟩
      ⟨⟨hjl.trans hl.le, (lt_min_iff.mp hu).2⟩, hzj⟩
  have bounded : (⋃ i, J i) ⊆ Icc (-1 : ℝ) 1 := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨hl, hu⟩ := hxi
    obtain ⟨z, ⟨hz, hzu⟩, hzL, _⟩ := pick i i (lt_min hu (show x < x+1 by linarith))
    have hz' := lt_min_iff.mp hzu
    have mem : z ∈ piece L (a i) (b i) (t i) := ⟨⟨hl.trans hz.le, hz'.1⟩, hzL⟩
    obtain ⟨h0, h1⟩ := into (mem_iUnion.mpr ⟨i, mem⟩)
    constructor <;> linarith [hz'.2]
  have eqv (i : ℕ) : volume (Ico (a i) (b i)) = volume (J i) := by
    simp only [J, Real.volume_Ico]
    congr 1
    ring
  have hbound : volume (univ : Set ℝ) ≤ volume (Icc (-1 : ℝ) 1) := calc
    _ = volume (⋃ i, Ico (a i) (b i)) := congrArg volume cover.symm
    _ = ∑' i, volume (Ico (a i) (b i)) := measure_iUnion disj (fun _ => measurableSet_Ico)
    _ = ∑' i, volume (J i) := tsum_congr eqv
    _ = volume (⋃ i, J i) := (measure_iUnion pair (fun _ => measurableSet_Ico)).symm
    _ ≤ _ := measure_mono bounded
  simpa [Real.volume_Icc] using hbound
