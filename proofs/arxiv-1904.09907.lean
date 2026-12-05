import OMAStatements.S_arxiv_1904_09907

open Set OMA.S_arxiv_1904_09907

private theorem notChainTransitive_of_trap {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (g : C(X, X)) {R : Set X} (ho : IsOpen R)
    (hne : R.Nonempty) (hproper : ∃ b, b ∉ R) (htrap : MapsTo g (closure R) R) :
    ¬ ChainTransitive g := by
  let K := g '' closure R
  have hk : IsClosed K := (isClosed_closure.isCompact.image g.continuous).isClosed
  have hKR : K ⊆ R := htrap.image_subset
  let U : Set (Set X) := {R, Kᶜ}
  have hUopen : ∀ A ∈ U, IsOpen A := by
    intro A hA
    simp only [U, mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl
    · exact ho
    · exact hk.isOpen_compl
  have hUcover : ∀ x : X, ∃ A ∈ U, x ∈ A := by
    intro x
    by_cases hx : x ∈ R
    · exact ⟨R, by simp [U], hx⟩
    · exact ⟨Kᶜ, by simp [U], fun h => hx (hKR h)⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ := hproper
  intro ht
  have hr : ∀ {x : X}, Relation.ReflTransGen (ChainStep g U) a x → x ∈ R := by
    intro x h
    induction h with
    | refl => exact ha
    | tail _ he ih =>
      obtain ⟨A, hA, hg, hx⟩ := he
      simp only [U, mem_insert_iff, mem_singleton_iff] at hA
      rcases hA with rfl | rfl
      · exact hx
      · exact (hg ⟨_, subset_closure ih, rfl⟩).elim
  exact hb (hr (ht U hUopen hUcover a b))

private theorem chainTransitive_closed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : IsClosed {f : C(X, X) | ChainTransitive (fun x => f x)} := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro f hf
  change ¬ ChainTransitive f at hf
  unfold ChainTransitive at hf
  push Not at hf
  obtain ⟨U, hUopen, hUcover, a, b, hab⟩ := hf
  let R : Set X := {x | Relation.TransGen (ChainStep f U) a x}
  have hopen : IsOpen R := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    change Relation.TransGen (ChainStep f U) a x at hx
    cases hx with
    | single he =>
      obtain ⟨A, hA, hfa, hx⟩ := he
      exact ⟨A, fun y hy => Relation.TransGen.single ⟨A, hA, hfa, hy⟩, hUopen A hA, hx⟩
    | tail hpath he =>
      obtain ⟨A, hA, hfa, hx⟩ := he
      exact ⟨A, fun y hy => Relation.TransGen.tail hpath ⟨A, hA, hfa, hy⟩, hUopen A hA, hx⟩
  have hnonempty : R.Nonempty := by
    obtain ⟨A, hA, hfa⟩ := hUcover (f a)
    exact ⟨f a, Relation.TransGen.single ⟨A, hA, hfa, hfa⟩⟩
  have hb : b ∉ R := fun h => hab h.to_reflTransGen
  have htrap : MapsTo f (closure R) R := by
    intro x hx
    obtain ⟨A, hA, hfx⟩ := hUcover (f x)
    obtain ⟨y, hyA, hyR⟩ := mem_closure_iff.mp hx (f ⁻¹' A)
      ((hUopen A hA).preimage f.continuous) hfx
    exact Relation.TransGen.tail hyR ⟨A, hA, hyA, hfx⟩
  let W := {g : C(X, X) | MapsTo g (closure R) R}
  have hWopen : IsOpen W :=
    ContinuousMap.isOpen_setOfPred_mapsTo isClosed_closure.isCompact hopen
  exact ⟨W, fun g hg => notChainTransitive_of_trap g hopen hnonempty ⟨b, hb⟩ hg, hWopen, htrap⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_09907.main := by
  intro X _ _ _
  let : TopologicalSpace (X ≃ₜ X) :=
    TopologicalSpace.induced (fun f : X ≃ₜ X => (⟨f, f.continuous⟩ : C(X, X))) inferInstance
  have hcont : Continuous (fun f : X ≃ₜ X => (⟨f, f.continuous⟩ : C(X, X))) :=
    continuous_induced_dom
  exact (chainTransitive_closed (X := X)).preimage hcont
