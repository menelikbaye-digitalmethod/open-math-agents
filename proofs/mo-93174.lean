import OMAStatements.S_mo_93174
import Mathlib

open Filter Topology OMA.S_mo_93174

theorem OMA.solution : type_of% @OMA.S_mo_93174.main := by
  intro k d hk _ q hq K _ hK F hF hc
  let j : Fin k := ⟨0, hk⟩
  let U : ℝ → Set K := fun x => {t | q j < F t x}
  have hopen : ∀ x, IsOpen (U x) := fun x => isOpen_lt continuous_const (hc x)
  have hcover : Set.univ ⊆ ⋃ x, U x := by
    intro t _
    exact Set.mem_iUnion.mpr (((hF t).2.2.2.eventually_const_lt (hq j).2).exists)
  have hdir : Directed (fun a b : Set K => a ⊆ b) U := by
    intro a b
    refine ⟨max a b, ?_, ?_⟩
    · intro t ht
      exact lt_of_lt_of_le ht ((hF t).2.1 (le_max_left a b))
    · intro t ht
      exact lt_of_lt_of_le ht ((hF t).2.1 (le_max_right a b))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨b, hb⟩ := isCompact_univ.elim_directed_cover U hopen hcover hdir
  have hr : ∀ i, ∃ a, Real.sigmoid a = q i := by
    intro i
    apply Set.mem_range.mp
    rw [Real.range_sigmoid]
    exact hq i
  choose a ha using hr
  let c := b - a j
  let T := fun x : ℝ => Real.sigmoid (x - c)
  have htop : Tendsto (fun x : ℝ => x - c) atTop atTop := by simpa only [id_eq, sub_eq_add_neg] using (tendsto_id.atTop_add (tendsto_const_nhds (x := -c)) : Tendsto _ (atTop : Filter ℝ) atTop)
  have hbot : Tendsto (fun x : ℝ => x - c) atBot atBot := by simpa only [id_eq, sub_eq_add_neg] using (tendsto_id.atBot_add (tendsto_const_nhds (x := -c)) : Tendsto _ (atBot : Filter ℝ) atBot)
  have hm : StrictMono T := fun _ _ h => Real.sigmoid_strictMono (sub_lt_sub_right h c)
  refine ⟨T, ⟨?_, hm.monotone, Real.tendsto_sigmoid_atBot.comp hbot, Real.tendsto_sigmoid_atTop.comp htop⟩, hm, fun i => a i + c, ?_, ?_⟩
  · dsimp [T, Real.sigmoid]
    apply ContDiff.inv
    · fun_prop
    · intro x
      positivity
  · intro i
    simpa [T] using ha i
  · rintro ⟨t, ht⟩
    have hlt : q j < F t b := hb (Set.mem_univ t)
    have heq := ht j
    dsimp [c] at heq
    rw [show a j + (b - a j) = b by ring] at heq
    exact hlt.ne' heq
