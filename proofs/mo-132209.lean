import OMAStatements.S_mo_132209

open Set Filter
open scoped Topology Cardinal

namespace OMA.S_mo_132209.Work

private abbrev Intervals := Finset (ℚ × ℚ)
private abbrev Core := ℕ × Intervals
private abbrev Space := Core ⊕ Set ℝ

private def covers (A : Intervals) (x : ℝ) : Prop :=
  ∃ i ∈ A, x ∈ Ioo (i.1 : ℝ) (i.2 : ℝ)

private theorem interpolate (F : Finset ℝ) (s : Set ℝ) :
    ∃ A : Intervals, ∀ x ∈ F, covers A x ↔ x ∈ s := by
  classical
  let good := F.filter (· ∈ s)
  let bad := F.filter (· ∉ s)
  have hchoice (x : {x // x ∈ good}) :
      ∃ i : ℚ × ℚ, x.val ∈ Ioo (i.1 : ℝ) i.2 ∧ Ioo (i.1 : ℝ) i.2 ⊆ (↑bad : Set ℝ)ᶜ := by
    have hx : x.val ∈ (↑bad : Set ℝ)ᶜ := by
      have hxs : x.val ∈ s := (Finset.mem_filter.mp x.property).2
      simp [bad, hxs]
    obtain ⟨l, u, hxu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (bad.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)
    obtain ⟨a, hla, hax⟩ := exists_rat_btwn hxu.1
    obtain ⟨b, hxb, hbu⟩ := exists_rat_btwn hxu.2
    exact ⟨(a,b), ⟨hax,hxb⟩, fun y hy => hsub ⟨hla.trans hy.1, hy.2.trans hbu⟩⟩
  choose I hI using hchoice
  refine ⟨Finset.univ.image I, fun x hx => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi, hxi⟩
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hi
    have := (hI y).2 hxi
    simpa [bad, hx] using this
  · intro hxs
    let y : {x // x ∈ good} := ⟨x, Finset.mem_filter.mpr ⟨hx,hxs⟩⟩
    exact ⟨I y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _,rfl⟩, (hI y).1⟩

private def topo : TopologicalSpace Space where
  IsOpen U := ∀ s, Sum.inr s ∈ U → ∃ (F : Finset ℝ) (m : ℕ),
    ∀ (k : ℕ) (A : Intervals), m ≤ k → (∀ x ∈ F, covers A x ↔ x ∈ s) →
      Sum.inl (k,A) ∈ U
  isOpen_univ := fun _ _ => ⟨∅, 0, fun _ _ _ _ => trivial⟩
  isOpen_inter := by
    classical
    intro U V hU hV s hs
    obtain ⟨F,m,hF⟩ := hU s hs.1
    obtain ⟨G,n,hG⟩ := hV s hs.2
    exact ⟨F ∪ G, max m n, fun k A hk ha =>
      ⟨hF k A ((le_max_left ..).trans hk) (fun x hx => ha x (Finset.mem_union_left _ hx)),
       hG k A ((le_max_right ..).trans hk) (fun x hx => ha x (Finset.mem_union_right _ hx))⟩⟩
  isOpen_sUnion := by
    intro S hS s hs
    obtain ⟨U,hU,hu⟩ := hs
    obtain ⟨F,m,hF⟩ := hS U hU s hu
    exact ⟨F,m,fun k A hk ha => ⟨U,hU,hF k A hk ha⟩⟩

private def g (n : ℕ) (x : Space) : Set Space :=
  match x with
  | .inl c => {Sum.inl c}
  | .inr s => {y | y = Sum.inr s ∨ ∃ c : Core, n ≤ c.1 ∧ y = Sum.inl c}

private theorem example_exists : ∃ (X : Type) (_ : TopologicalSpace X),
    StarCountable X ∧ SemiStratifiable X ∧ 𝔠 < Cardinal.mk X := by
  classical
  letI : TopologicalSpace Space := topo
  refine ⟨Space, topo, ?_, ?_, ?_⟩
  · intro U hU hc
    refine ⟨range Sum.inl, countable_range _, fun x => ?_⟩
    obtain ⟨V,hV,hx⟩ := show x ∈ ⋃₀ U by rw [hc]; trivial
    refine ⟨V,hV,hx,?_⟩
    cases x with
    | inl c => exact ⟨_, ⟨c,rfl⟩, hx⟩
    | inr s =>
      obtain ⟨F,m,hF⟩ := hU V hV s hx
      obtain ⟨A,hA⟩ := interpolate F s
      exact ⟨_, ⟨(m,A),rfl⟩, hF m A le_rfl hA⟩
  · refine ⟨g, ?_, ?_⟩
    · intro n x
      cases x with
      | inl c =>
        exact ⟨fun s hs => by simp [g] at hs, rfl, Subset.rfl⟩
      | inr s =>
        refine ⟨?_, Or.inl rfl, ?_⟩
        · intro t _
          exact ⟨∅,n,fun k A hk _ => Or.inr ⟨(k,A),hk,rfl⟩⟩
        · rintro y (h | ⟨c,h,rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨c,by omega,rfl⟩
    · intro x f hf
      apply tendsto_const_nhds.congr'
      cases x with
      | inr s =>
        filter_upwards with n
        have h := hf n
        cases e : f n with
        | inl c => simp [e,g] at h
        | inr t => simpa [e,g] using h
      | inl c =>
        filter_upwards [eventually_ge_atTop (c.1+1)] with n hn
        have h := hf n
        cases e : f n with
        | inl b => simpa [e,g] using h
        | inr s =>
          rw [e] at h
          rcases h with h | ⟨b,hb,h⟩
          · cases h
          · have he : c = b := Sum.inl.inj h
            subst b
            omega
  · calc
      𝔠 = Cardinal.mk ℝ := Cardinal.mk_real.symm
      _ < Cardinal.mk (Set ℝ) := by rw [Cardinal.mk_set]; exact Cardinal.cantor _
      _ ≤ Cardinal.mk Space := Cardinal.mk_le_of_injective (f := @Sum.inr Core (Set ℝ)) Sum.inr_injective

end OMA.S_mo_132209.Work

theorem OMA.solution : type_of% @OMA.S_mo_132209.main := by
  exact OMA.S_mo_132209.Work.example_exists
