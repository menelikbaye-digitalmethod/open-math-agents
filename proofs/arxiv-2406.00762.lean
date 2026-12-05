import OMAStatements.S_arxiv_2406_00762

/-!
Jaquette's Conjecture 1.4 as printed includes zero initial data.
The constant zero solution is global and also belongs to the heat
flow's strong stable manifold of zero. The nonzero-data question
remains open.
-/

open OMA.S_arxiv_2406_00762
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2406_00762.main) := by
  intro conjecture
  let datum : Data := fun _ => 0
  let trajectory : ℝ → Data := fun _ => datum
  have realDatum : RealData datum := by intro k; simp [datum]
  have finiteDatum : AbsolutelySummable datum := by simp [AbsolutelySummable, datum]
  have mild (multiplier : ℂ) : MildTrajectory multiplier datum trajectory := by
    constructor
    · exact fun _ _ => finiteDatum
    constructor
    · intro t ht
      simpa [trajectory, datum] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
          (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 0))
    · intro t ht k
      simp [trajectory, datum, quadratic]
  have heat : HeatStrongStable datum := by
    refine ⟨trajectory, mild 1, fun _ _ => realDatum, 1, 1, by norm_num, by norm_num, ?_⟩
    intro t ht x
    simpa [trajectory, datum, reconstruct] using (Real.exp_pos (-t)).le
  exact (conjecture datum realDatum finiteDatum).mp ⟨trajectory, mild (-Complex.I)⟩ heat
