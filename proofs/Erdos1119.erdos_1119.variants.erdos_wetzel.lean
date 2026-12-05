import FormalConjectures.ErdosProblems.«1119»

-- Problem: Erdős Problem 1119 — erdos wetzel
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1119.lean:105 (declaration Erdos1119.erdos_1119.variants.erdos_wetzel)
-- Credit: @jlgmaarav (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Cardinal Filter Set

lemma cc {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hne : f ≠ g) : {z | f z = g z}.Countable := by
  rcases AnalyticOnNhd.eqOn_or_eventually_ne_of_preconnected (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) isPreconnected_univ with h | h
  · exact absurd (funext fun z => h (mem_univ z)) hne
  · have := mem_codiscrete'.1 (h : {z | f z ≠ g z} ∈ codiscrete ℂ)
    simp only [compl_setOf, not_not] at this
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete this.2

theorem OMA.solution : type_of% @Erdos1119.erdos_1119.variants.erdos_wetzel := by
  intro h F hF hval
  by_contra hunc
  obtain ⟨G, hGF, hG⟩ := le_mk_iff_exists_subset.mp (succ_aleph0 ▸ Order.succ_le_of_lt (not_le.1 fun x => hunc (le_aleph0_iff_set_countable.1 x)) : ℵ_ 1 ≤ #F)
  let E : {p : G × G // p.1 ≠ p.2} → Set ℂ := fun p => {z | p.1.1.1 z = p.1.2.1 z}
  have hU : #(⋃ p, E p) ≤ ℵ_ 1 := by
    calc _ ≤ #{p : G × G // p.1 ≠ p.2} * ⨆ p, #(E p) := mk_iUnion_le E
      _ ≤ ℵ_ 1 * ℵ_ 1 := mul_le_mul' (by
          calc _ ≤ #(G × G) := mk_subtype_le _
            _ = _ := by simp [mk_prod, hG, mul_eq_self (aleph0_le_aleph 1)]
          ) (ciSup_le' fun p => (le_aleph0_iff_set_countable.mpr (cc (hF _ (hGF p.1.1.2))
      (hF _ (hGF p.1.2.2)) fun heq => p.2 (Subtype.ext heq))).trans (aleph0_le_aleph 1))
      _ = _ := mul_eq_self (aleph0_le_aleph 1)
  obtain ⟨z₀, hz₀⟩ := (Set.ne_univ_iff_exists_notMem _).mp (show (⋃ p, E p) ≠ Set.univ from fun hu => by
    rw [hu, mk_univ, mk_complex] at hU
    exact absurd h (not_lt.mpr (by simpa using (Cardinal.lift_le.{_, 0}).mpr hU)))
  have hcnt := le_aleph0_iff_set_countable.mpr ((hval z₀).mono (show (fun f : ℂ → ℂ => f z₀) '' G ⊆ _ from
    by rintro y ⟨f, hf, rfl⟩; exact ⟨f, hGF hf, rfl⟩))
  rw [mk_image_eq_of_injOn _ _ (fun f hf g hg hfg => by
    by_contra hfg'
    exact hz₀ (mem_iUnion.mpr ⟨⟨(⟨f, hf⟩, ⟨g, hg⟩), fun h' => hfg' (congrArg Subtype.val h')⟩, hfg⟩)), hG] at hcnt
  exact absurd hcnt (not_le.mpr (by simpa using aleph0_lt_aleph_one))
