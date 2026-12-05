import OMAStatements.S_mo_386285
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386285.main := by
  let τ : TopologicalSpace ℝ :=
    { IsOpen := fun s => ∀ x ∈ s, ∃ ε > 0, Set.Ico x (x + ε) ⊆ s
      isOpen_univ := fun _ _ => ⟨1, one_pos, Set.subset_univ _⟩
      isOpen_inter := fun _ _ hs ht x ⟨h1, h2⟩ =>
        let ⟨a, ha, s1⟩ := hs x h1; let ⟨b, hb, s2⟩ := ht x h2
        ⟨min a b, lt_min ha hb, fun _ hy => ⟨s1 ⟨hy.1, by linarith [hy.2, min_le_left a b]⟩,
          s2 ⟨hy.1, by linarith [hy.2, min_le_right a b]⟩⟩⟩
      isOpen_sUnion := fun _ hS x ⟨t, ht, hx⟩ => let ⟨ε, hε, h⟩ := hS t ht x hx; ⟨ε, hε, fun _ hy => ⟨t, ht, h hy⟩⟩ }
  let _ : TopologicalSpace ℝ := τ
  have ico (a c : ℝ) : IsOpen (Set.Ico a c) :=
    fun z hz => ⟨c - z, sub_pos.2 hz.2, fun _ hw => ⟨hz.1.trans hw.1, by linarith [hw.2]⟩⟩
  have sep {x y : ℝ} (h : x < y) : ∃ u v, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v :=
    ⟨Set.Ico x y, Set.Ico y (y + 1), ico _ _, ico _ _, ⟨le_rfl, h⟩, ⟨le_rfl, lt_add_one _⟩,
      Set.disjoint_left.2 fun _ h1 h2 => by linarith [h1.2, h2.1]⟩
  refine ⟨ℝ, inferInstance, τ, ⟨fun x y hxy => ?_⟩, continuous_def.2 fun s hs => isOpen_prod_iff.2 fun a c hac => ?_, fun hc => ?_⟩
  · rcases lt_or_gt_of_ne hxy with h | h
    · exact sep h
    · obtain ⟨u, v, hu, hv, hy, hx, hd⟩ := sep h; exact ⟨v, u, hv, hu, hx, hy, hd.symm⟩
  · obtain ⟨ε, hε, h⟩ := hs (a + c) hac
    exact ⟨Set.Ico a (a + ε / 2), Set.Ico c (c + ε / 2), ico _ _, ico _ _, ⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩,
      fun ⟨p, q⟩ ⟨hp, hq⟩ => h ⟨by linarith [hp.1, hq.1], by linarith [hp.2, hq.2]⟩⟩
  · obtain ⟨ε, hε, h⟩ := continuous_def.1 hc (Set.Ico 0 1) (ico 0 1) 0 (by simp)
    linarith [(h (show ε / 2 ∈ Set.Ico (0 : ℝ) (0 + ε) from ⟨by linarith, by linarith⟩)).1]
