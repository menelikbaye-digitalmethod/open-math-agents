import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R2

/-! The author of PR #170013 gave the first proof and its reduction.
ANaka's shortening uses agreement on arbitrary finite sets along an ultrafilter. -/

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R2.H2 := by
  intro K N₀ _ g S hS
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let A : Set ℕ := {a | ∀ᶠ n in U, a ∈ S n}
  have realize (T : Finset ℕ) (N : ℕ) :
      ∃ n ≥ N, ∀ a ∈ T, a ∈ S n ↔ a ∈ A := by
    apply Filter.Eventually.exists (f := ↑U)
    apply ((eventually_ge_atTop N).filter_mono hU).and
    apply (eventually_all_finset T).2
    intro a _
    by_cases ha : a ∈ A
    · simpa only [ha, iff_true] using (show ∀ᶠ n in U, a ∈ S n from ha)
    · simpa only [ha, iff_false] using (Ultrafilter.eventually_not.mpr ha : ∀ᶠ n in U, a ∉ S n)
  refine ⟨A, ?_, ?_⟩
  · intro a ha b hb c hc d hd
    obtain ⟨n, _, h⟩ := realize {a, b, c, d} 0
    exact (hS n).2.1 a ((h a (by simp)).2 ha) b ((h b (by simp)).2 hb)
      c ((h c (by simp)).2 hc) d ((h d (by simp)).2 hd)
  · intro N hN
    obtain ⟨n, hn, h⟩ := realize (Finset.range N) N
    simpa only [Finset.filter_congr h] using (hS n).2.2 N hN (hn.trans (hS n).1)
