import OMAStatements.S_arxiv_2606_23089

open OMA.S_arxiv_2606_23089

private lemma right_limit_le {g : ℝ → ℝ} (hg : Continuous g) {r b : ℝ}
    (hb : ∀ t, r < t → b ≤ g t) : b ≤ g r := by
  have hclosed : IsClosed {t : ℝ | b ≤ g t} := isClosed_le continuous_const hg
  have hclosure : closure (Set.Ioi r) ⊆ {t | b ≤ g t} :=
    closure_minimal (fun t ht => hb t ht) hclosed
  have hr : r ∈ closure (Set.Ioi r) := by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl
  exact hclosure hr

private lemma reflection_eq {g : ℝ → ℝ} (hg : Continuous g)
    (hmono : ∀ x y, |x| < |y| → g x < g y) {r : ℝ} (hr : 0 ≤ r) :
    g r = g (-r) := by
  refine le_antisymm ?_ ?_
  · apply right_limit_le (g := fun t => g (-t)) (hg.comp continuous_neg)
    intro t ht
    apply (hmono r (-t) ?_).le
    rwa [abs_neg, abs_of_nonneg hr, abs_of_pos (hr.trans_lt ht)]
  · apply right_limit_le hg
    intro t ht
    apply (hmono (-r) t ?_).le
    rwa [abs_neg, abs_of_nonneg hr, abs_of_pos (hr.trans_lt ht)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_23089.main := by
  intro f hf hs L a hL ha _
  let r := a / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hx (y : ℝ) : f (r, y) = f (-r, y) := by
    have hc : Continuous (fun x : ℝ => f (x, y)) := hf.comp (continuous_id.prodMk continuous_const)
    exact reflection_eq hc (fun x x' h => hs.1 x' x y h) hr
  have hy (x : ℝ) : f (x, r) = f (x, -r) := by
    have hc : Continuous (fun y : ℝ => -f (x, y)) :=
      (hf.comp (continuous_const.prodMk continuous_id)).neg
    have he := reflection_eq hc (fun y y' h => neg_lt_neg (hs.2 x y' y h)) hr
    exact neg_injective he
  refine ⟨(0, 0), by simpa using (show (0 : ℝ) ≤ L / 2 by linarith),
    by simpa using (show (0 : ℝ) ≤ L / 2 by linarith), (r, 0), (0, r), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dot, r, pow_two]
  · simp [dot, r, pow_two]
  · simp [dot]
  · simpa using hy r
  · simpa using hx r
  · simpa using (hx r).trans (hy (-r))
