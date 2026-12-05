import OMAStatements.S_mo_290006

open Set Metric
open OMA.S_mo_290006

namespace MonotoneExtension

section

variable {E : Type*} [TopologicalSpace E]
variable {U D : Set E} {f : E → ℝ} {x y : E}

-- The admissible heights bound an entire path to the complement.
private noncomputable def raise (U : Set E) (f : E → ℝ) (x : E) : ℝ :=
  sInf {a : ℝ | ∃ y ∉ U, JoinedIn {z | f z ≤ a} x y}

private theorem raise_bddBelow :
    BddBelow {a : ℝ | ∃ y ∉ U, JoinedIn {z | f z ≤ a} x y} :=
  ⟨f x, fun _ ⟨_, _, hp⟩ => hp.source_mem⟩

private theorem path_meets_frontier (hD : IsOpen D) (p : Path x y)
    (hx : x ∈ D) (hy : y ∉ D) : ∃ t, p t ∈ frontier D := by
  by_contra! h
  have hsub : range p ⊆ D :=
    (isPreconnected_range p.continuous).subset_of_closure_inter_subset hD
      ⟨x, ⟨0, p.source⟩, hx⟩ (by
        rintro z ⟨hz, t, rfl⟩
        exact (show p t ∈ D ∪ frontier D from
          closure_eq_self_union_frontier D ▸ hz).resolve_right (h t))
  exact hy (hsub ⟨1, p.target⟩)

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U D : Set E} {f : E → ℝ} {x y : E} {a b : ℝ}

private theorem raise_nonempty (hU : Uᶜ.Nonempty) (hf : Continuous f) :
    {a : ℝ | ∃ y ∉ U, JoinedIn {z | f z ≤ a} x y}.Nonempty := by
  obtain ⟨y, hy⟩ := hU
  let p := Path.segment x y
  obtain ⟨z, _, hz⟩ := (isCompact_range p.continuous).exists_isMaxOn
    (range_nonempty p) hf.continuousOn
  exact ⟨f z, y, hy, p, fun t => hz (mem_range_self t)⟩

private theorem le_raise (hU : Uᶜ.Nonempty) (hf : Continuous f) :
    f x ≤ raise U f x :=
  le_csInf (raise_nonempty hU hf) fun _ ⟨_, _, hp⟩ => hp.source_mem

private theorem raise_eq (hU : Uᶜ.Nonempty) (hf : Continuous f) (hx : x ∉ U) :
    raise U f x = f x :=
  le_antisymm (csInf_le raise_bddBelow ⟨x, hx, JoinedIn.refl (le_refl (f x))⟩)
    (le_raise hU hf)

private theorem raise_lt (hU : Uᶜ.Nonempty) (hf : Continuous f) :
    raise U f x < a ↔ ∃ y ∉ U, JoinedIn {z | f z < a} x y := by
  constructor
  · intro hx
    obtain ⟨b, ⟨y, hy, hp⟩, hba⟩ := exists_lt_of_csInf_lt (raise_nonempty hU hf) hx
    exact ⟨y, hy, hp.mono fun z hz => (show f z ≤ b from hz).trans_lt hba⟩
  · rintro ⟨y, hy, p, hp⟩
    obtain ⟨z, ⟨t, rfl⟩, hz⟩ := (isCompact_range p.continuous).exists_isMaxOn
      (range_nonempty p) hf.continuousOn
    exact (csInf_le raise_bddBelow ⟨y, hy, p, fun s => hz (mem_range_self s)⟩).trans_lt (hp t)

private theorem raise_transfer (hU : Uᶜ.Nonempty) (hf : Continuous f)
    (hp : JoinedIn {z | f z ≤ b} x y) :
    raise U f x ≤ max b (raise U f y) := by
  apply le_of_forall_gt
  intro a ha
  obtain ⟨z, hz, hq⟩ := (raise_lt hU hf).1 ((le_max_right b _).trans_lt ha)
  have hb := (le_max_left b (raise U f y)).trans_lt ha
  exact (raise_lt hU hf).2 ⟨z, hz,
    (hp.mono fun w hw => (show f w ≤ b from hw).trans_lt hb).trans hq⟩

private theorem continuous_raise (hU : Uᶜ.Nonempty) (hf : Continuous f) :
    Continuous (raise U f) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.mp hf x (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hpath : JoinedIn {z | f z ≤ f x + ε / 2} x y := by
    apply ((convex_ball x δ).isPathConnected ⟨x, mem_ball_self hδ⟩).joinedIn
      x (mem_ball_self hδ) y (mem_ball.mpr hy) |>.mono
    intro z hz
    have h := hclose z (mem_ball.mp hz)
    rw [Real.dist_eq, abs_lt] at h
    change f z ≤ f x + ε / 2
    linarith [h.2]
  have hxy := raise_transfer hU hf hpath
  have hyx := raise_transfer hU hf hpath.symm
  have hfx : f x ≤ raise U f x := le_raise hU hf
  have hfy : f y ≤ raise U f y := le_raise hU hf
  have h := hclose y hy
  rw [Real.dist_eq, abs_lt] at h ⊢
  have h₁ : max (f x + ε / 2) (raise U f y) < raise U f y + ε :=
    max_lt (by linarith [h.1]) (by linarith)
  have h₂ : max (f x + ε / 2) (raise U f x) < raise U f x + ε :=
    max_lt (by linarith) (by linarith)
  constructor <;> linarith [hxy.trans_lt h₁, hyx.trans_lt h₂]

private theorem raise_minimum (hU : Uᶜ.Nonempty) (hf : Continuous f) (hD : IsOpen D)
    (hDU : D ⊆ U) (ha : ∀ z ∈ frontier D, a ≤ raise U f z) (hx : x ∈ D) :
    a ≤ raise U f x := by
  by_contra! h
  obtain ⟨y, hy, hp⟩ := (raise_lt hU hf).1 h
  let S := {z | f z < a}
  let V := pathComponentIn S x
  have hxV : x ∈ V := mem_pathComponentIn_self hp.source_mem
  have hyV : y ∈ V := hp
  have hV : IsPathConnected V := isPathConnected_pathComponentIn hp.source_mem
  obtain ⟨p, hpV⟩ := hV.joinedIn x hxV y hyV
  obtain ⟨t, ht⟩ := path_meets_frontier hD p hx (fun hyD => hy (hDU hyD))
  have htjoin : JoinedIn S (p t) y :=
    (hV.joinedIn _ (hpV t) _ hyV).mono pathComponentIn_subset
  exact ((raise_lt hU hf).2 ⟨y, hy, htjoin⟩).not_ge (ha _ ht)

private noncomputable def lower (U : Set E) (f : E → ℝ) : E → ℝ :=
  fun x => -raise U (-f) x

private theorem lower_raise_minimum (hU : Uᶜ.Nonempty) (hf : Continuous f) (hD : IsOpen D)
    (hDU : D ⊆ U) (ha : ∀ z ∈ frontier D, a ≤ lower U (raise U f) z) (hx : x ∈ D) :
    a ≤ lower U (raise U f) x := by
  let h := raise U f
  let g := lower U h
  have hh : Continuous h := continuous_raise hU hf
  have hg : Continuous g := (continuous_raise hU hh.neg).neg
  have hgh (z : E) : g z ≤ h z := by
    simpa only [g, lower, Pi.neg_apply, neg_neg] using
      neg_le_neg (le_raise (x := z) hU hh.neg)
  change a ≤ g x
  by_contra! hxg
  let S := D ∩ {z | g z < a}
  let V := pathComponentIn S x
  have hS : IsOpen S := hD.inter (isOpen_lt hg continuous_const)
  have hV : IsOpen V := hS.pathComponentIn x
  have hxS : x ∈ S := ⟨hx, hxg⟩
  have hxV : x ∈ V := mem_pathComponentIn_self hxS
  have hVD : V ⊆ D := pathComponentIn_subset.trans inter_subset_left
  have hVfront (z : E) (hz : z ∈ frontier V) : a ≤ g z := by
    have hzcl := frontier_subset_closure hz
    by_cases hzD : z ∈ D
    · by_contra! hzg
      have hzS : z ∈ S := ⟨hzD, hzg⟩
      obtain ⟨w, hwz, hwV⟩ := mem_closure_iff.mp hzcl (pathComponentIn S z)
        (hS.pathComponentIn z) (mem_pathComponentIn_self hzS)
      have hzV : z ∈ V := (show JoinedIn S x w from hwV).trans
        (show JoinedIn S z w from hwz).symm
      exact hz.2 (hV.interior_eq.symm ▸ hzV)
    · exact ha z ⟨closure_mono hVD hzcl, fun hzint => hzD (interior_subset hzint)⟩
  have hVhigh (z : E) (hz : z ∈ V) : a ≤ h z :=
    raise_minimum hU hf hV (hVD.trans hDU) (fun w hw => (hVfront w hw).trans (hgh w)) hz
  -- Within this component, every path stays above the level a for h.
  have hVlow (z : E) (hz : z ∈ V) : g z ≤ g x := by
    have hpath : JoinedIn {w | (-h) w ≤ -a} x z :=
      ((isPathConnected_pathComponentIn hxS).joinedIn x hxV z hz).mono
        (fun w hw => neg_le_neg (hVhigh w hw))
    have hza : g z < a := (show z ∈ S from pathComponentIn_subset hz).2
    have hbound : -a ≤ raise U (-h) z := by
      simpa only [g, lower, neg_neg] using neg_le_neg hza.le
    have htransfer := raise_transfer hU hh.neg hpath
    rw [max_eq_right hbound] at htransfer
    exact neg_le_neg htransfer
  have hcl : closure V ⊆ {z | g z ≤ g x} :=
    closure_minimal hVlow (isClosed_le hg continuous_const)
  have hne : V ≠ univ := by
    obtain ⟨z, hz⟩ := hU
    intro he
    exact hz (hDU (hVD (he ▸ mem_univ z)))
  obtain ⟨z, hz⟩ := nonempty_frontier_iff.mpr ⟨⟨x, hxV⟩, hne⟩
  exact hxg.not_ge ((hVfront z hz).trans (hcl (frontier_subset_closure hz)))

private theorem lower_raise_monotone [ProperSpace E] (hU : Uᶜ.Nonempty)
    (hUb : Bornology.IsBounded U) (hf : Continuous f) :
    LebesgueMonotoneOn U (lower U (raise U f)) := by
  intro D hD hDc hDU
  let g := lower U (raise U f)
  have hsub : D ⊆ U := subset_closure.trans hDU
  have hg : Continuous g := (continuous_raise hU (continuous_raise hU hf).neg).neg
  have hne : D ≠ univ := by
    obtain ⟨x, hx⟩ := hU
    intro he
    exact hx (hsub (he ▸ mem_univ x))
  have hfront := nonempty_frontier_iff.mpr ⟨hDc.nonempty, hne⟩
  have hcompact : IsCompact (frontier D) :=
    isCompact_of_isClosed_isBounded isClosed_frontier
      (hUb.subset (frontier_subset_closure.trans hDU))
  obtain ⟨a, ha, hmin⟩ := hcompact.exists_isMinOn hfront hg.continuousOn
  obtain ⟨b, hb, hmax⟩ := hcompact.exists_isMaxOn hfront hg.continuousOn
  refine ⟨a, ha, b, hb, fun y hy => ?_⟩
  rw [closure_eq_self_union_frontier] at hy
  rcases hy with hy | hy
  · refine ⟨lower_raise_minimum hU hf hD hsub (fun z hz => hmin hz) hy, ?_⟩
    have hboundary (z : E) (hz : z ∈ frontier D) : -g b ≤ raise U (-raise U f) z := by
      have hzle : -raise U (-raise U f) z ≤ g b := hmax hz
      linarith only [hzle]
    have hupper := raise_minimum hU (continuous_raise hU hf).neg hD hsub hboundary hy
    change -raise U (-raise U f) y ≤ g b
    linarith only [hupper]
  · exact ⟨hmin hy, hmax hy⟩

end MonotoneExtension

open MonotoneExtension

theorem OMA.solution : type_of% @OMA.S_mo_290006.main := by
  intro n hn O hO hOb _ f
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : Oᶜ.Nonempty := by
    apply Set.nonempty_compl.mpr
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) hOb
  obtain ⟨w, hw⟩ := f.exists_restrict_eq isClosed_frontier
  let g := lower O (raise O w)
  have hraised : Continuous (raise O w) := continuous_raise hne w.continuous
  refine ⟨g, (continuous_raise hne hraised.neg).neg.continuousOn, ?_,
    lower_raise_monotone hne hOb w.continuous⟩
  intro x
  have hx : (x : EuclideanSpace ℝ (Fin n)) ∉ O := fun hx =>
    x.property.2 (hO.interior_eq.symm ▸ hx)
  change -raise O (-(raise O w)) x = f x
  rw [raise_eq hne hraised.neg hx, Pi.neg_apply, neg_neg, raise_eq hne w.continuous hx]
  exact DFunLike.congr_fun hw x
