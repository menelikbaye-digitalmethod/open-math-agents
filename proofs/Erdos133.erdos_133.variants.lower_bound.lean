import FormalConjectures.ErdosProblems.«133»

/-! Cover the graph by the root and the closed neighbourhoods of its neighbours. -/

open Filter SimpleGraph Erdos133

theorem OMA.solution : type_of% @Erdos133.erdos_133.variants.lower_bound := by
  classical
  intro ε he
  filter_upwards [eventually_ge_atTop 3, (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / ε)] with n hn hl
  let r : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨1, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  let S := starGraph r
  obtain ⟨ha, hb, hab⟩ : r ≠ a ∧ r ≠ b ∧ a ≠ b := by simp [Fin.ext_iff, r, a, b]
  have hd : S.diam = 2 := by
    have hecc : S.eccent r ≤ 1 := (eccent_le_one_iff r).2 fun _ h => starGraph_center_adj h
    have hu : S.ediam ≤ 2 := (ediam_le_two_mul_eccent r).trans (by simpa using mul_le_mul_right hecc 2)
    have hdist : S.edist a b = 2 := edist_eq_two_iff.2
      ⟨hab, by simp [S, ha.symm, hb.symm], ⟨r, starGraph_center_adj' ha, starGraph_center_adj' hb⟩⟩
    exact congrArg ENat.toNat (le_antisymm hu (hdist ▸ edist_le_ediam))
  obtain ⟨G, _, hG, hdeg⟩ := Nat.sInf_mem (s := {d : ℕ | ∃ G : SimpleGraph (Fin n),
    G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ d})
    ⟨n, S, (isAcyclic_starGraph r).cliqueFree (by decide), hd, fun v => by
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)⟩
  change ∀ v, G.degree v ≤ f n at hdeg
  have hed : G.ediam = 2 := (ENat.toNat_eq_iff (by decide)).mp hG
  have cover : (Finset.univ : Finset (Fin n)) ⊆ insert r ((G.neighborFinset r).biUnion
      fun u => insert u (G.neighborFinset u)) := by
    intro v _
    by_cases hr : v = r
    · simp [hr]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    by_cases ha : G.Adj r v
    · exact ⟨v, by simpa using ha, Finset.mem_insert_self _ _⟩
    obtain ⟨u, hu, hv⟩ : (G.commonNeighbors r v).Nonempty := by
      by_contra hempty
      exact (not_lt_of_ge (hed ▸ edist_le_ediam : G.edist r v ≤ 2))
        (two_lt_edist_iff.mpr ⟨Ne.symm hr, ha, Set.not_nonempty_iff_eq_empty.mp hempty⟩)
    exact ⟨u, by simpa using hu, Finset.mem_insert_of_mem (by simpa using hv.symm)⟩
  have h := (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)
  have b := Finset.card_biUnion_le_card_mul (G.neighborFinset r) (fun u => insert u (G.neighborFinset u)) (f n + 1) fun u _ =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hdeg u))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have hc : n ≤ (f n + 1) ^ 2 := by nlinarith [Nat.mul_le_mul_right (f n + 1) (show (G.neighborFinset r).card ≤ _ from hdeg r)]
  have hmul : 1 ≤ √(n : ℝ) * ε := (div_le_iff₀ he).mp hl
  have : √(n : ℝ) ≤ f n + 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hc⟩
  linarith
