import OMAStatements.S_mo_222499

namespace OMA.ProbeCharacterization

open Set TopologicalSpace OMA.S_mo_222499

private theorem cantor_test {X : Type*} [TopologicalSpace X] :
    Finite (ConnectedComponents X) ↔
    ∀ f : X → Cantor, Continuous f → (range f).Finite := by
  classical
  constructor
  · intro hc f hf
    letI := hc
    exact (finite_range hf.connectedComponentsLift).subset
      (by rintro _ ⟨x, rfl⟩; exact ⟨(x : ConnectedComponents X), rfl⟩)
  · intro h
    by_contra hn
    haveI := not_finite_iff_infinite.mp hn
    let B := {s : Set X // IsClopen s}
    have infCl : Infinite B := by
      by_contra! hc
      letI : Fintype B := Fintype.ofFinite _
      let n := Fintype.card B
      obtain ⟨U, hU, hne, hd, _⟩ :=
        ConnectedComponents.exists_fun_isClopen_of_infinite X (n+1) (by omega)
      let v : Fin (n+1) → B := fun i => ⟨U i, hU i⟩
      have hv : Function.Injective v := by
        intro i j hij
        by_contra hneij
        obtain ⟨x, hx⟩ := hne i
        have heq : U i = U j := congrArg (fun c : B => c.1) hij
        exact Set.disjoint_left.mp (hd hneij) hx (heq ▸ hx)
      have hk := Fintype.card_le_of_injective _ hv
      simp [n] at hk
    letI := infCl
    let e := Infinite.natEmbedding B
    let f : X → Cantor := fun x n => ((e n : B) : Set X).boolIndicator x
    have hf : Continuous f := continuous_pi fun n =>
      (continuous_boolIndicator_iff_isClopen _).mpr (e n).2
    haveI : Finite (range f) := h f hf
    let readBit : ℕ → (range f → Bool) := fun n y => y.val n
    have hi : Function.Injective readBit := by
      intro n m hnm
      apply e.injective
      apply Subtype.ext
      rw [← preimage_boolIndicator_true (s := (e n : Set X)),
        ← preimage_boolIndicator_true (s := (e m : Set X))]
      have eqb : (e n : Set X).boolIndicator = (e m : Set X).boolIndicator :=
        funext fun x => congrFun hnm ⟨f x, x, rfl⟩
      rw [eqb]
    haveI := Finite.of_injective _ hi
    exact not_finite ℕ

private def liftOpen (u : Set Cantor) : Set Probe
  | .generic => True
  | .point b => b ∈ u

private theorem open_lift {u : Set Cantor} (hu : IsOpen u) : IsOpen (liftOpen u) :=
  isOpen_generateFrom_of_mem (g := {s | Probe.generic ∈ s ∧ IsOpen (Probe.point ⁻¹' s)})
    (show Probe.generic ∈ liftOpen u ∧ IsOpen (Probe.point ⁻¹' liftOpen u) from ⟨trivial, hu⟩)

private theorem generic_open : IsOpen ({Probe.generic} : Set Probe) := by
  have e : ({Probe.generic} : Set Probe) = liftOpen ∅ := by
    ext z
    cases z with
    | generic => exact iff_of_true rfl trivial
    | point b => exact iff_of_false (by simp) (by exact id)
  rw [e]
  exact open_lift isOpen_empty

private def decode (v : Probe) (h : v ≠ Probe.generic) : Cantor := by
  cases v with
  | generic => exact (h rfl).elim
  | point b => exact b

private theorem point_decode (v : Probe) (h : v ≠ Probe.generic) :
    Probe.point (decode v h) = v := by
  cases v with
  | generic => exact (h rfl).elim
  | point b => rfl

private theorem forward {X : Type*} [TopologicalSpace X]
    (h : ∀ F : Set X, IsClosed F → Finite (ConnectedComponents F))
    (f : X → Probe) (hf : Continuous f) : (range f).Finite := by
  let F := {x | f x ≠ Probe.generic}
  have hF : IsClosed F := (generic_open.preimage hf).isClosed_compl
  let d : F → Cantor := fun x => decode (f x) x.property
  have hd : Continuous d := by
    rw [continuous_def]
    intro u hu
    have he : d ⁻¹' u = (fun x : F => f x) ⁻¹' liftOpen u := by
      ext x
      change decode (f x) x.property ∈ u ↔ f x ∈ liftOpen u
      conv_rhs => rw [← point_decode (f x) x.property]
      rfl
    rw [he]
    exact (open_lift hu).preimage (hf.comp continuous_subtype_val)
  have hdFin := cantor_test.mp (h F hF) d hd
  refine ((hdFin.image Probe.point).insert Probe.generic).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : f x = Probe.generic
  · simp [hx]
  · exact Or.inr ⟨d ⟨x,hx⟩, ⟨⟨x,hx⟩,rfl⟩, point_decode (f x) hx⟩

private theorem backward {X : Type*} [TopologicalSpace X]
    (h : ∀ g : X → Probe, Continuous g → (range g).Finite)
    (F : Set X) (hF : IsClosed F) : Finite (ConnectedComponents F) := by
  classical
  apply cantor_test.mpr
  intro f hf
  let g : X → Probe := fun x =>
    if hx : x ∈ F then Probe.point (f ⟨x,hx⟩) else Probe.generic
  have hg : Continuous g := by
    apply continuous_generateFrom_iff.mpr
    intro s hs
    obtain ⟨hgen, hopen⟩ := hs
    have eqc : (g ⁻¹' s)ᶜ = Subtype.val '' (f ⁻¹' (Probe.point ⁻¹' s)ᶜ) := by
      ext x
      by_cases hx : x ∈ F
      · simp [g, hx, Set.mem_image, Set.mem_preimage]
      · simp [g, hx, hgen, Set.mem_image, Set.mem_preimage]
    apply isClosed_compl_iff.mp
    rw [eqc]
    exact hF.isClosedMap_subtype_val _ (hopen.isClosed_compl.preimage hf)
  have hfimg : Probe.point '' range f ⊆ range g := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, by simp [g, x.property]⟩
  exact ((h g hg).subset hfimg).of_finite_image (fun _ _ _ _ he => Probe.point.inj he)

end OMA.ProbeCharacterization

theorem OMA.solution : type_of% @OMA.S_mo_222499.main := by
  intro X t
  exact ⟨OMA.ProbeCharacterization.forward, OMA.ProbeCharacterization.backward⟩
