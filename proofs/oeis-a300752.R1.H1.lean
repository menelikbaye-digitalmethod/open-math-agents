import OMAReductions.R_oeis_a300752_R1
-- Step oeis-a300752.R1.H1: hypothesis H1 of reduction oeis-a300752.R1
-- Credit: @muhuuh

/-!
A finite check: explicit `x, y, z, w` for each `1 ≤ n ≤ 300` (by `norm_num`).
-/

theorem OMA.solution : OMA.R_oeis_a300752_R1.H1 := by
  intro n hn h0
  interval_cases n
  · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, ⟨1, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 0, 0, 1, by norm_num, by norm_num, ⟨1, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 1, 0, 1, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 1, 1, 1, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 0, 0, 2, by norm_num, by norm_num, ⟨1, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 1, 0, 2, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 1, 1, 2, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 2, 2, 0, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 2, 1, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 1, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 1, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 2, 2, 2, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 2, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 2, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨2, 3, 1, 1, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨4, 0, 0, 0, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 2, 2, 3, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 3, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 3, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨4, 0, 0, 2, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨2, 1, 4, 0, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨2, 1, 4, 1, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨2, 3, 1, 3, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 2, 2, 4, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 0, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 1, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 0, 5, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 1, 1, 5, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 0, 5, 2, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 5, 2, 1, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 2, 1, 1, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨4, 0, 0, 4, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 2, 2, 5, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 3, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 5, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨4, 4, 0, 2, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨1, 0, 0, 6, by norm_num, by norm_num, ⟨1, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 5, 2, 3, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 6, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 2, 6, 0, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 4, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 5, 0, 4, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 5, 4, 1, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 2, 2, 6, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 6, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 6, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨3, 1, 6, 1, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨4, 4, 0, 4, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 2, 6, 3, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 5, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 1, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 1, 1, 7, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨4, 0, 1, 6, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 5, 2, 5, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 1, 6, 3, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨0, 2, 6, 4, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 2, 7, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 7, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 7, 3, 1, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 5, 1, 3, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 0, 5, 6, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 7, 3, 2, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 3, 1, 7, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨4, 4, 4, 4, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 2, 6, 5, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 4, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 7, 3, 3, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 4, 0, 6, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨1, 8, 0, 2, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨2, 1, 4, 7, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨3, 1, 6, 5, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨0, 2, 2, 8, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 8, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 7, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 5, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 2, 6, 6, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 8, 2, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 5, 2, 7, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 6, 3, 5, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨4, 0, 0, 8, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 8, 0, 4, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 3, 8, 3, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 7, 3, 5, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 9, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨2, 1, 4, 8, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 0, 7, 6, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 1, 9, 2, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨6, 0, 6, 4, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 0, 5, 8, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 9, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 9, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 1, 9, 3, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 5, 2, 8, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 7, 3, 6, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 3, 1, 9, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨4, 4, 0, 8, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨4, 0, 0, 9, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 3, 8, 5, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 7, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨5, 5, 1, 7, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 0, 0, 10, by norm_num, by norm_num, ⟨1, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 1, 0, 10, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 1, 1, 10, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 2, 6, 8, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 8, 5, 4, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 9, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 7, 3, 7, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 2, 10, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 10, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 5, 2, 9, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 10, 1, 3, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨4, 4, 4, 8, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨3, 2, 0, 10, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨0, 8, 5, 5, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 5, 1, 8, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨4, 0, 0, 10, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨2, 9, 4, 4, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩)⟩
  · exact ⟨1, 6, 9, 0, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩)⟩
  · exact ⟨1, 1, 9, 6, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨2, 4, 10, 0, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 2, 6, 9, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 8, 7, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 0, 11, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 1, 1, 11, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 0, 5, 10, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 5, 0, 10, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 6, 9, 3, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩)⟩
  · exact ⟨0, 8, 8, 0, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 2, 11, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 11, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 11, 1, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 8, 8, 2, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 4, 7, 8, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 3, 11, 2, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 3, 1, 11, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨2, 4, 10, 4, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 3, 8, 8, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 8, 5, 7, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 11, 3, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 6, 10, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 6, 1, 10, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 5, 4, 10, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩)⟩
  · exact ⟨1, 6, 9, 5, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩)⟩
  · exact ⟨0, 8, 8, 4, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 12, 0, 1, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 11, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 12, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 12, 0, 2, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨7, 6, 0, 8, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 5, 2, 11, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 10, 1, 7, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 2, 2, 12, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 12, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 8, 9, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 11, 5, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 4, 10, 6, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨3, 2, 0, 12, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨0, 7, 3, 10, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 9, 7, 5, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩)⟩
  · exact ⟨0, 12, 0, 4, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 6, 11, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 12, 4, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 5, 4, 11, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 8, 8, 6, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 8, 0, 10, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 3, 11, 6, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 6, 9, 7, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩)⟩
  · exact ⟨10, 2, 0, 8, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 0, 5, 12, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 8, 5, 9, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 11, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 1, 1, 13, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 3, 8, 10, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 13, 2, 1, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 6, 3, 11, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨4, 0, 12, 4, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 2, 2, 13, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 13, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 11, 7, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 12, 0, 6, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨6, 1, 0, 12, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 13, 2, 3, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 9, 10, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 2, 6, 12, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 6, 1, 12, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 5, 4, 12, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩)⟩
  · exact ⟨3, 12, 5, 3, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨7, 9, 3, 7, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩)⟩
  · exact ⟨0, 8, 5, 10, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 1, 4, 13, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨7, 9, 6, 5, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩)⟩
  · exact ⟨0, 8, 8, 8, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 7, 12, 0, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 13, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 13, 5, 1, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 12, 6, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 7, 12, 2, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 5, 2, 13, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 14, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨6, 10, 0, 8, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨2, 4, 10, 9, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 7, 3, 12, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 13, 5, 3, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 2, 14, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 14, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 14, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨6, 1, 11, 7, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 12, 0, 8, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 6, 13, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 8, 5, 11, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 11, 9, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 11, 9, 1, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨2, 4, 7, 12, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨3, 6, 12, 5, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨2, 9, 7, 9, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩)⟩
  · exact ⟨2, 14, 4, 0, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 3, 8, 12, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 7, 12, 5, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 13, 5, 5, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 4, 10, 10, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 0, 5, 14, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 13, 2, 7, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 10, 1, 11, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨4, 0, 12, 8, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 5, 2, 14, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 12, 9, 1, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 7, 3, 13, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 8, 8, 10, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 15, 0, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 15, 1, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 13, 1, 6, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨2, 14, 4, 4, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 2, 2, 15, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 15, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 15, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 2, 6, 14, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 13, 2, 8, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 15, 3, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 6, 9, 11, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩)⟩
  · exact ⟨8, 12, 4, 4, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 12, 9, 4, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 8, 13, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 13, 5, 7, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 12, 0, 10, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 15, 4, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 14, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨3, 11, 9, 6, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨10, 2, 0, 12, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 8, 8, 11, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 15, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 11, 11, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 9, 13, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨3, 6, 12, 8, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨0, 2, 15, 5, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 9, 7, 11, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩)⟩
  · exact ⟨16, 0, 0, 0, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 7, 12, 8, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 8, 5, 13, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 16, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨3, 1, 15, 5, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨0, 12, 9, 6, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 6, 9, 12, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩)⟩
  · exact ⟨13, 2, 9, 3, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩)⟩
  · exact ⟨0, 2, 2, 16, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 6, 15, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 16, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 1, 12, 11, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨6, 0, 6, 14, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 3, 8, 14, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 16, 3, 2, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨4, by norm_num⟩)⟩
  · exact ⟨1, 10, 1, 13, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 8, 8, 12, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 13, 2, 10, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 11, 12, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 13, 5, 9, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 5, 1, 15, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨2, 1, 4, 16, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 2, 15, 7, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 9, 14, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨2, 14, 4, 8, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩)⟩
  · exact ⟨0, 0, 5, 16, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 16, 5, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 7, 3, 15, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 1, 15, 7, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨0, 5, 2, 16, by norm_num, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 9, 14, 0, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨1, 6, 9, 13, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨3, by norm_num⟩)⟩
  · exact ⟨0, 12, 0, 12, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 12, 9, 8, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 17, by norm_num, by norm_num, ⟨1, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 1, 0, 17, by norm_num, by norm_num, ⟨2, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨1, 1, 1, 17, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨0, 2, 15, 8, by norm_num, by norm_num, ⟨9, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 13, 2, 11, by norm_num, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 9, 14, 3, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨0, 2, 6, 16, by norm_num, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 2, 17, by norm_num, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 0, 17, by norm_num, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 11, 13, by norm_num, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 10, 14, 2, by norm_num, by norm_num, ⟨10, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
