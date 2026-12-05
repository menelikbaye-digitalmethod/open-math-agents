import OMAStatements.S_mo_222329

open Filter Matrix OMA.S_mo_222329
open scoped Topology BigOperators ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_222329.main := by
  intro G _ _ _ F hF φ hφ E
  let δ : ℝ := 1 / (E.card + 1)
  obtain ⟨n, hn⟩ := ((eventually_all_finset E).2 fun e _ => (hF.2 e).eventually (gt_mem_nhds (by positivity : 0 < δ))).exists
  let bad (e : G) := (F n).filter (e * · ∉ F n)
  have hp : (0 : ℝ) < (F n).card := mod_cast (hF.1 n).card_pos
  have hc : (E.biUnion bad).card < (F n).card := by
    refine Nat.cast_lt (α := ℝ).1 ((Nat.cast_le.2 Finset.card_biUnion_le).trans_lt ?_)
    calc (↑(∑ e ∈ E, (bad e).card) : ℝ) = ∑ e ∈ E, ((bad e).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ e ∈ E, δ * (F n).card := Finset.sum_le_sum fun e he =>
          (Nat.cast_le.2 (Finset.card_le_card_of_injOn (e * ·)
            (fun a ha => let ⟨h1, h2⟩ := Finset.mem_filter.1 ha
              Finset.mem_union.2 (.inr (Finset.mem_sdiff.2 ⟨Finset.mem_image.2 ⟨a, h1, rfl⟩, h2⟩)))
            fun _ _ _ _ => mul_left_cancel)).trans ((div_lt_iff₀ hp).1 (hn e he)).le
      _ < 1 * (F n).card := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_lt_mul_of_pos_right (by dsimp [δ]; rw [mul_one_div]; exact (div_lt_one (by positivity)).2 (by linarith)) hp
      _ = (F n).card := one_mul _
  obtain ⟨a, ha, hnot⟩ := Finset.not_subset.1 fun hs => hc.not_ge (Finset.card_le_card hs)
  let f : E → F n := fun e => ⟨e.1 * a, by_contra fun hf => hnot (Finset.mem_biUnion.2 ⟨e, e.2, Finset.mem_filter.2 ⟨ha, hf⟩⟩)⟩
  convert (hφ n).submatrix f using 1
  ext u v; change φ (u.1 * v.1⁻¹) = φ (u.1 * a * (v.1 * a)⁻¹); simp [mul_assoc]
