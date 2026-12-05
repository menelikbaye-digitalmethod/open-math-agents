import OMAStatements.S_wp_connellys_blooming_conjecture

-- Reduction wp-connellys-blooming-conjecture.R1 of Connelly’s blooming conjecture
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_connellys_blooming_conjecture_R1

open Set OMA.S_wp_connellys_blooming_conjecture

/-- Local geometry of the space of collision-free, plate-rigid placements. -/
def H1 : Prop :=
  ∀ (vertices : Finset Space), let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
      IsNet P D folded flat →
      let S : Set C(D, Space) := {f | ∃ pos : Paper → Space,
        (∀ x : D, pos x = f x) ∧ RigidOnPlates P D folded pos ∧ WithoutOverlap D pos}
      LocallyPathConnectedSpace S

/-- Global obstruction: the folded and prescribed planar placements lie in one
connected component of the configuration space with the original cuts. -/
def H2 : Prop :=
  ∀ (vertices : Finset Space), let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
      IsNet P D folded flat →
      let S : Set C(D, Space) := {f | ∃ pos : Paper → Space,
        (∀ x : D, pos x = f x) ∧ RigidOnPlates P D folded pos ∧ WithoutOverlap D pos}
      ∀ a b : S, (∀ x : D, a.val x = folded x) → (∀ x : D, b.val x = flat x) →
        connectedComponent a = connectedComponent b

theorem configurationMotion
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {D : Set X} [LocallyCompactSpace D] (S : Set C(D, Y))
    [LocallyPathConnectedSpace S] (a b : S)
    (h : connectedComponent a = connectedComponent b)
    (extend : S → X → Y)
    (hExtend : ∀ (f : S) (x : D), extend f x = f.val x) :
    ∃ motion : ℝ → X → Y,
      ContinuousOn (fun z : ℝ × X => motion z.1 z.2) (Icc 0 1 ×ˢ D) ∧
      motion 0 = extend a ∧ motion 1 = extend b ∧
      ∀ t, ∃ f : S, motion t = extend f := by
  obtain ⟨p⟩ := (connectedComponent_eq_iff_joined a b).mp h
  refine ⟨fun t => extend (p.extend t), ?_, ?_, ?_, fun t => ⟨p.extend t, rfl⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have htime : Continuous (fun z : ↥(Icc (0:ℝ) 1 ×ˢ D) => z.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hspace : Continuous (fun z : ↥(Icc (0:ℝ) 1 ×ˢ D) => (⟨z.val.2, z.property.2⟩ : D)) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have heval := continuous_eval.comp
      ((continuous_subtype_val.comp (p.continuous_extend.comp htime)).prodMk hspace)
    exact heval.congr (fun z => (hExtend (p.extend z.val.1) ⟨z.val.2, z.property.2⟩).symm)
  · exact congrArg extend p.extend_zero
  · exact congrArg extend p.extend_one

theorem main : H1 → H2 → type_of% @OMA.S_wp_connellys_blooming_conjecture.main := by
  intro localGeometry globalGeometry vertices P full D folded flat net
  let S : Set C(D, Space) := {f | ∃ pos : Paper → Space,
    (∀ x : D, pos x = f x) ∧ RigidOnPlates P D folded pos ∧ WithoutOverlap D pos}
  have netFacts := net
  obtain ⟨disk, _, foldedFree, flatCont, flatRigid, flatFree, _⟩ := netFacts
  let a : S := ⟨⟨D.domRestrict folded, continuousOn_iff_continuous_domRestrict.mp disk.2.1⟩,
    folded, fun _ => rfl, by unfold RigidOnPlates; intros; rfl, foldedFree⟩
  let b : S := ⟨⟨D.domRestrict flat, continuousOn_iff_continuous_domRestrict.mp flatCont⟩,
    flat, fun _ => rfl, flatRigid, flatFree⟩
  obtain ⟨homeo⟩ := disk.1
  let : CompactSpace D := homeo.symm.compactSpace
  let : LocallyPathConnectedSpace S := localGeometry vertices full D folded flat net
  have same := globalGeometry vertices full D folded flat net a b (fun _ => rfl) (fun _ => rfl)
  let rep (f : S) : Paper → Space := f.property.choose
  have agrees (f : S) (x : D) : rep f x = f.val x := f.property.choose_spec.1 x
  obtain ⟨motion, cont, start, finish, legal⟩ := configurationMotion S a b same rep agrees
  refine ⟨motion, cont, ?_, ?_, ?_⟩
  · intro x hx
    rw [start]
    exact agrees a ⟨x, hx⟩
  · intro x hx
    rw [finish]
    exact agrees b ⟨x, hx⟩
  · intro t _
    obtain ⟨f, hf⟩ := legal t
    rw [hf]
    exact f.property.choose_spec.2

end OMA.R_wp_connellys_blooming_conjecture_R1
