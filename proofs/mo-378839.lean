import OMAStatements.S_mo_378839

/- The counterexample uses a punctured Cantor cube and a compact family
in its smash product. The MathOverflow post by Jakobian (2020-12-13)
states the question. No posted answer or comment was used. -/

open Set Filter Topology
open OMA.S_mo_378839

namespace PointedCube

abbrev D := Finset ℝ
abbrev Cube := ℝ → Bool
abbrev X := {x : Cube // ∃ t, x t = false}
abbrev Y := D → Bool

def x₀ : X := ⟨fun _ => false, 0, rfl⟩
def y₀ : Y := fun _ => false
abbrev Smash := Quotient (wedgeRel x₀ y₀)
noncomputable def q : X × Y → Smash := Quotient.mk _
noncomputable def star := q (x₀, y₀)

theorem q_axis (x : X) : q (x, y₀) = star := by
  classical
  apply Quotient.sound
  change (wedgeRel x₀ y₀).r (x, y₀) (x₀, y₀)
  unfold wedgeRel
  apply Setoid.ker_def.mpr
  dsimp only
  simp

noncomputable def coords (s : D) : D := insert 0 s

noncomputable def xs (s : D) : X := by
  classical
  refine ⟨fun t => decide (t ∈ coords s), ?_⟩
  obtain ⟨t, ht⟩ := (coords s).exists_notMem
  exact ⟨t, by simp [ht]⟩

noncomputable def ys (s : D) : Y := by
  classical
  exact fun t => decide (t = s)

noncomputable def point (s : D) := q (xs s, ys s)

theorem ys_lim : Tendsto ys cofinite (𝓝 y₀) := by
  classical
  apply tendsto_pi_nhds.mpr
  intro t
  apply tendsto_const_nhds.congr'
  filter_upwards [show ∀ᶠ s : D in cofinite, s ≠ t from
    eventually_cofinite_ne t] with s hs
  simp [ys, y₀, Ne.symm hs]

theorem slice_compact (t : ℝ) : IsCompact {x : X | x.val t = false} := by
  classical
  let f : Cube → X := fun x => ⟨Function.update x t false, t, Function.update_self ..⟩
  have hf : Continuous f := (continuous_id.update t continuous_const).subtype_mk _
  have heq : Set.range f = {x : X | x.val t = false} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact Function.update_self ..
    · intro hx
      refine ⟨x.val, Subtype.ext ?_⟩
      change Function.update x.val t false = x.val
      change x.val t = false at hx
      simpa only [hx] using Function.update_eq_self (f := x.val) t
  rw [← heq]
  exact isCompact_range hf

/- An infinite set of exceptions would give a sequence missing some coordinate t.
All its first components then fit in one compact slice. The tube lemma and
coordinatewise convergence of the second components exclude that sequence. -/
theorem point_lim : Tendsto point cofinite (𝓝 star) := by
  classical
  apply tendsto_nhds.mpr
  intro U hUo hstar
  apply Filter.mem_cofinite.mpr
  by_contra hinf
  let bad := (point ⁻¹' U)ᶜ
  have hbad : bad.Infinite := hinf
  let e := hbad.natEmbedding bad
  let s : ℕ → D := fun n => (e n).val
  have hs : Function.Injective s := Subtype.val_injective.comp e.injective
  have hc : (⋃ n, (coords (s n) : Set ℝ)).Countable :=
    countable_iUnion fun n => (coords (s n)).finite_toSet.countable
  obtain ⟨t, ht⟩ : ∃ t, t ∉ ⋃ n, (coords (s n) : Set ℝ) := by
    by_contra! hall
    exact Set.not_countable_univ (hc.mono fun x _ => hall x)
  have hslice (n : ℕ) : (xs (s n)).val t = false := by
    have hn : t ∉ coords (s n) := fun h => ht (mem_iUnion.mpr ⟨n, h⟩)
    simp [xs, hn]
  have ho : IsOpen (q ⁻¹' U) := hUo.preimage continuous_quot_mk
  have hprod : {x : X | x.val t = false} ×ˢ ({y₀} : Set Y) ⊆ q ⁻¹' U := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    obtain rfl : y = y₀ := hy
    change q (x, y₀) ∈ U
    rwa [q_axis]
  obtain ⟨A, V, _, hVo, hA, hV, hAV⟩ :=
    generalized_tube_lemma (slice_compact t) isCompact_singleton ho hprod
  have hlim := ys_lim.comp hs.tendsto_cofinite
  have hev := hlim.eventually (hVo.mem_nhds (hV (mem_singleton _)))
  obtain ⟨n, hn⟩ := hev.exists
  exact (e n).property (hAV ⟨hA (hslice n), hn⟩)

noncomputable def proj (s : D) : Based y₀ false :=
  ⟨⟨fun y => y s, continuous_apply s⟩, rfl⟩

def active (s : D) (x : X) : Prop := ∀ t ∈ coords s, x.val t = true

theorem active_clopen (s : D) : IsClopen {x : X | active s x} := by
  classical
  have h (t : ℝ) : IsClopen {x : X | x.val t = true} := by
    exact (isClopen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply t).comp continuous_subtype_val)
  simpa [active, Set.ofPred_forall] using
    (isClopen_biInter_finset (s := coords s) (f := fun t => {x : X | x.val t = true})
      (fun t _ => h t))

noncomputable def testMap (s : D) : Based x₀ (baseMap y₀ false) := by
  classical
  let f (x : X) := if active s x then proj s else baseMap y₀ false
  have h : Continuous f := Continuous.if
    (fun x hx => by simp [(active_clopen s).frontier_eq] at hx)
    continuous_const continuous_const
  refine ⟨⟨f, h⟩, if_neg ?_⟩
  intro ha
  exact Bool.noConfusion (ha 0 (by simp [coords]))

/- Every compact subset of the punctured cube is covered by finitely many
coordinate-zero slices. Beyond that finite set the tests vanish on the subset. -/
theorem test_lim : Tendsto testMap atTop (𝓝 (baseMap x₀ (baseMap y₀ false))) := by
  classical
  apply tendsto_subtype_rng.mpr
  apply ContinuousMap.tendsto_nhds_compactOpen.mpr
  intro K hK U _ hKU
  let V (t : ℝ) := {x : X | x.val t = false}
  have hVo (t : ℝ) : IsOpen (V t) := by
    exact (isOpen_discrete ({false} : Set Bool)).preimage
      (show Continuous (fun x : X => x.val t) from (continuous_apply t).comp continuous_subtype_val)
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover V hVo fun x _ => mem_iUnion.mpr x.property
  filter_upwards [eventually_ge_atTop T] with s hs
  intro x hx
  obtain ⟨t, ht⟩ := mem_iUnion.mp (hT hx)
  obtain ⟨htT, hzero⟩ := mem_iUnion.mp ht
  have hno : ¬ active s x := fun h =>
    Bool.noConfusion ((show x.val t = false from hzero).symm.trans
      (h t (Finset.mem_insert_of_mem (hs htT))))
  have hu : baseMap y₀ false ∈ U := hKU hx
  simpa only [testMap, ContinuousMap.coe_mk, if_neg hno] using hu

end PointedCube

open PointedCube

theorem OMA.solution : type_of% @OMA.S_mo_378839.main := by
  classical
  intro hall
  obtain ⟨e, he⟩ := hall X Y Bool x₀ y₀ false
  let zero := baseMap x₀ (baseMap y₀ false)
  have hlim : Tendsto (fun s => (e (testMap s)).val) atTop (𝓝 (e zero).val) :=
    (continuous_subtype_val.continuousAt.tendsto.comp
      (e.continuous.continuousAt.tendsto.comp test_lim))
  -- This compact set detects a nonzero value for every test.
  let K := insert star (Set.range point)
  have hK : IsCompact K := point_lim.isCompact_insert_range_of_cofinite
  have hzero : Set.MapsTo (e zero).val K {false} := by
    intro a ha
    rcases ha with h | ⟨s, h⟩
    · subst a
      exact (e zero).property
    · subst a
      exact he zero (xs s) (ys s)
  obtain ⟨s, hs⟩ := (ContinuousMap.tendsto_nhds_compactOpen.mp hlim K hK
    {false} (isOpen_discrete _) hzero).exists
  have hval := hs (Set.mem_insert_of_mem _ (Set.mem_range_self s))
  change (e (testMap s)).val (q (xs s, ys s)) = false at hval
  rw [show (e (testMap s)).val (q (xs s, ys s)) = _ from he (testMap s) (xs s) (ys s)] at hval
  have ha : active s (xs s) := fun t ht => by simp [xs, ht]
  simp [testMap, ha, proj, ys] at hval
