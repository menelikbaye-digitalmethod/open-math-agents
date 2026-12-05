import OMAStatements.S_mo_268378

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_268378.main := by
  classical
  have failNeg : ¬ ∃ g : C(Prop, Prop), ∀ t, g t = (¬ t) := by
    rintro ⟨g, hg⟩
    have ht := tendsto_nhds_Prop.mp (g.continuous.tendsto False) (by simp [hg])
    have hall : ∀ t : Prop, ¬t := by simpa [hg] using ht
    exact hall True trivial
  constructor
  · refine ⟨Prop, inferInstance, True, ⟨False, by simp, fun t => ?_⟩, ?_, ?_, ?_⟩
    · by_cases h : t <;> simp [h]
    · exact fun h => failNeg (h Prop Not)
    · exact fun h => failNeg (h Prop Not)
    · have ho : IsOpen {x : ℕ → Prop | ∃ n, x n} := by
        rw [show {x : ℕ → Prop | ∃ n, x n} = ⋃ n : ℕ, {x | x n} by ext; simp]
        exact isOpen_iUnion fun n => continuous_Prop.mp (continuous_apply n)
      exact ⟨⟨fun x => ∃ n, x n, continuous_Prop.mpr ho⟩, by simp⟩
  · rintro T _ p ⟨⟨q, hpq, exhaust⟩, _, hIn, F, hF⟩ U X _ _ i
    have shape (s : Set T) :
        s = ∅ ∨ s = Set.univ ∨ s = {p} ∨ s = {q} := by
      by_cases a : p ∈ s <;> by_cases b : q ∈ s
      · right; left; ext t; rcases exhaust t with rfl | rfl <;> simp [a, b]
      · right; right; left; ext t; rcases exhaust t with rfl | rfl <;> simp [a, b, Ne.symm hpq]
      · right; right; right; ext t; rcases exhaust t with rfl | rfl <;> simp [a, b, hpq]
      · left; ext t; rcases exhaust t with rfl | rfl <;> simp [a, b]
    have hq : ¬ IsOpen ({q} : Set T) := by
      intro ho
      let spike (n j : ℕ) := if n = j then p else q
      have hlim : Tendsto spike atTop (𝓝 (fun _ : ℕ => q)) := by
        apply tendsto_pi_nhds.mpr
        intro j
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop j] with n hn
        simp [spike, hn.ne']
      have hbase : F (fun _ : ℕ => q) = q := by
        rcases exhaust (F (fun _ : ℕ => q)) with h | h
        · obtain ⟨_, he⟩ := (hF _).mp h
          exact (hpq he.symm).elim
        · exact h
      have hevent : ∀ᶠ n : ℕ in atTop, F (spike n) = q := ((F.continuous.tendsto _).comp hlim) (ho.mem_nhds (show F (fun _ : ℕ => q) ∈ ({q} : Set T) from hbase))
      obtain ⟨n, hn⟩ := hevent.exists
      have hfp : F (spike n) = p := (hF _).mpr ⟨n, by simp [spike]⟩
      exact hpq (hfp.symm.trans hn)
    have hp : IsOpen ({p} : Set T) := by
      by_contra h
      apply hIn
      intro B _ f
      refine ⟨⟨f, continuous_def.mpr ?_⟩, fun _ => rfl⟩
      intro s hs
      rcases shape s with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact (h hs).elim
      · exact (hq hs).elim
    constructor
    · intro hi
      let mark (x : X) : T := if x ∈ Set.range i then p else q
      have fiber : {x | mark x = p} = Set.range i := by
        ext x
        change (if x ∈ Set.range i then p else q) = p ↔ x ∈ Set.range i
        split_ifs with hx
        · exact iff_of_true rfl hx
        · exact iff_of_false hpq.symm hx
      have hc : Continuous mark := by
        apply continuous_def.mpr
        intro s hs
        rcases shape s with rfl | rfl | rfl | rfl
        · simp
        · simp
        · change IsOpen {x | mark x = p}
          rw [fiber]
          exact hi.isOpen_range
        · exact (hq hs).elim
      let χ : C(X,T) := ⟨mark, hc⟩
      refine ⟨χ, ⟨hi.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr fiber.symm),
        fun _ => rfl⟩, ?_⟩
      rintro ψ ⟨e, he⟩
      have hψ (x : X) : ψ x = p ↔ x ∈ Set.range i := by
        constructor
        · intro hx
          obtain ⟨u, hu⟩ := e.surjective ⟨x, hx⟩
          exact ⟨u, (he u).symm.trans (congrArg Subtype.val hu)⟩
        · rintro ⟨u, rfl⟩
          exact he u ▸ (e u).property
      ext x
      change ψ x = mark x
      by_cases hx : x ∈ Set.range i
      · rw [show mark x = p from if_pos hx]
        exact (hψ x).mpr hx
      · rw [show mark x = q from if_neg hx]
        exact (exhaust (ψ x)).resolve_left (fun h => hx ((hψ x).mp h))
    · rintro ⟨χ, ⟨e, he⟩, _⟩
      have hopen : IsOpen {x : X | χ x = p} := hp.preimage χ.continuous
      have h := hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
      convert h using 1
      exact (funext he).symm
