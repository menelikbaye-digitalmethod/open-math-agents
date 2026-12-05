import OMAReductions.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1
-- Credit: @LordMike

/-!
The metrizable case. For each epsilon, a maximal epsilon-separated set (Zorn) has pairwise
disjoint half balls, a cellular family, so it is countable; these nets make the space second
countable, and a second countable T1 space injects into the subsets of a countable basis.
-/

open scoped Cardinal

namespace OMA.R1FCWfc4

/-- A cellular family has at most `souslinNumber X` members. -/
lemma card_le_souslin {X : Type} [TopologicalSpace X] {F : Set (Set X)}
    (hF : WeaklyFirstCountable.IsCellularFamily X F) :
    #F ≤ WeaklyFirstCountable.souslinNumber X := by
  unfold WeaklyFirstCountable.souslinNumber
  refine le_ciSup (f := fun G : {G : Set (Set X) // WeaklyFirstCountable.IsCellularFamily X G} =>
    #(G : Set (Set X))) ?_ ⟨F, hF⟩
  refine ⟨#(Set X), ?_⟩
  rintro _ ⟨G, rfl⟩
  exact Cardinal.mk_set_le G.1

/-- In a metric space with countable Souslin number, every `ε > 0` has a countable `ε`-net. -/
lemma exists_countable_net {X : Type} [MetricSpace X]
    [WeaklyFirstCountable.HasCountableSouslinNumber X] {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Set X, s.Countable ∧ ∀ x, ∃ y ∈ s, dist x y ≤ ε := by
  let S : Set (Set X) := {s | s.Pairwise fun a b => ε ≤ dist a b}
  obtain ⟨m, hm⟩ := zorn_subset S fun c hcS hc =>
    ⟨⋃₀ c, (hc.pairwise_sUnion).2 fun s hs => hcS hs, fun s hs => Set.subset_sUnion_of_mem hs⟩
  have hmS : m.Pairwise fun a b => ε ≤ dist a b := hm.prop
  -- The half balls around the points of `m` form a cellular family.
  have hinj : Set.InjOn (fun y => Metric.ball y (ε / 2)) m := by
    intro y hy z hz hyz
    by_contra hne
    have h1 : y ∈ Metric.ball z (ε / 2) := by
      have : y ∈ Metric.ball y (ε / 2) := Metric.mem_ball_self (by linarith)
      simpa [hyz] using this
    have h2 := hmS hy hz hne
    rw [Metric.mem_ball] at h1
    linarith
  have hcell : WeaklyFirstCountable.IsCellularFamily X ((fun y => Metric.ball y (ε / 2)) '' m) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hne
      have hyz : y ≠ z := fun h => hne (by rw [h])
      have h2 := hmS hy hz hyz
      refine Set.disjoint_left.2 fun w hw1 hw2 => ?_
      simp only [id, Metric.mem_ball] at hw1 hw2
      have := dist_triangle_left y z w
      linarith
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨Metric.isOpen_ball, ⟨y, Metric.mem_ball_self (by linarith)⟩⟩
  have hcard : #m ≤ ℵ₀ := by
    rw [← Cardinal.mk_image_eq_of_injOn _ _ hinj]
    exact (card_le_souslin hcell).trans
      WeaklyFirstCountable.HasCountableSouslinNumber.souslinNumber_le
  refine ⟨m, Cardinal.le_aleph0_iff_set_countable.1 hcard, fun x => ?_⟩
  by_contra hx
  push Not at hx
  have hxm : x ∉ m := fun h => by have := hx x h; simp at this; linarith
  have hins : insert x m ∈ S := by
    refine hmS.insert fun y hy _ => ⟨(hx y hy).le, ?_⟩
    rw [dist_comm]; exact (hx y hy).le
  exact hxm (hm.eq_of_subset hins (Set.subset_insert x m) ▸ Set.mem_insert x m)

/-- A second countable T1 space has at most continuum many points. -/
lemma card_le_of_secondCountable (X : Type) [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] : #X ≤ 𝔠 := by
  let b := TopologicalSpace.countableBasis X
  have hb := TopologicalSpace.isBasis_countableBasis X
  let f : X → Set b := fun x => {v | x ∈ (v : Set X)}
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra hne
    obtain ⟨v, hv, hxv, hvU⟩ := hb.exists_subset_of_mem_open (a := x)
      (Set.mem_compl_singleton_iff.2 hne) isOpen_compl_singleton
    have : (⟨v, hv⟩ : b) ∈ f y := by
      rw [← hxy]; exact hxv
    exact hvU this rfl
  calc #X ≤ #(Set b) := Cardinal.mk_le_of_injective hf
    _ = 2 ^ #b := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero
        (TopologicalSpace.countable_countableBasis X).le_aleph0
    _ = 𝔠 := Cardinal.two_power_aleph0

end OMA.R1FCWfc4

open scoped Cardinal in
theorem OMA.solution : OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1.H1 := by
  intro X t _ _ _ _
  let := TopologicalSpace.metrizableSpaceMetric X
  have : SecondCountableTopology X :=
    Metric.secondCountable_of_almost_dense_set fun ε hε => OMA.R1FCWfc4.exists_countable_net hε
  exact OMA.R1FCWfc4.card_le_of_secondCountable X
