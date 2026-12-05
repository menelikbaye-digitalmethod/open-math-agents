import OMAStatements.S_mo_202463

open Set Filter TopologicalSpace

namespace OMA.MO202463

private def sectionAt {X Y : Type*} (s : Set (X × Y)) (y : Y) : Set X :=
  (fun x => (x, y)) ⁻¹' s

private theorem eventually_dense_section {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SecondCountableTopology X] {u : Set (X × Y)}
    (hu : IsOpen u) (hdu : Dense u) : ∀ᶠ y in residual Y, Dense (sectionAt u y) := by
  obtain ⟨b, hbc, _, hb⟩ := exists_countable_basis X
  have h (v : Set X) (hv : v ∈ b) :
      ∀ᶠ y in residual Y, v.Nonempty → (v ∩ sectionAt u y).Nonempty := by
    by_cases hvn : v.Nonempty
    · let w := Prod.snd '' ((v ×ˢ (univ : Set Y)) ∩ u)
      have hwo : IsOpen w := isOpenMap_snd _ (((hb.isOpen hv).prod isOpen_univ).inter hu)
      have hwd : Dense w := by
        apply dense_iff_inter_open.mpr
        intro t ht htn
        obtain ⟨⟨x, y⟩, hvt, hxy⟩ := hdu.inter_open_nonempty (v ×ˢ t)
          ((hb.isOpen hv).prod ht) (hvn.prod htn)
        exact ⟨y, hvt.2, ⟨(x, y), ⟨⟨hvt.1, mem_univ y⟩, hxy⟩, rfl⟩⟩
      have hw : ∀ᶠ y in residual Y, y ∈ w := residual_of_dense_open hwo hwd
      exact hw.mono (by
        rintro y ⟨⟨x, z⟩, ⟨hvz, huz⟩, rfl⟩ _
        exact ⟨x, hvz.1, huz⟩)
    · exact Eventually.of_forall (fun _ hne => (hvn hne).elim)
  exact ((eventually_countable_ball hbc).mpr h).mono (fun _ hy => hb.dense_iff.mpr hy)

-- The meagre-set direction of Kuratowski–Ulam.
private theorem eventually_meagre_section {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SecondCountableTopology X] {m : Set (X × Y)}
    (hm : IsMeagre m) : ∀ᶠ y in residual Y, IsMeagre (sectionAt m y) := by
  obtain ⟨d, hdo, hdd, hdc, hsub⟩ := mem_residual_iff.mp hm
  have h (v : Set (X × Y)) (hv : v ∈ d) : ∀ᶠ y in residual Y, sectionAt v y ∈ residual X :=
    (eventually_dense_section (hdo v hv) (hdd v hv)).mono (fun _ hd =>
      residual_of_dense_open ((hdo v hv).preimage (continuous_id.prodMk continuous_const)) hd)
  filter_upwards [(eventually_countable_ball hdc).mpr h] with y hy
  show ∀ᶠ x in residual X, (x, y) ∈ mᶜ
  exact ((eventually_countable_ball hdc).mpr hy).mono (fun _ hx => hsub (mem_sInter.mpr hx))

private theorem meagre_of_sections {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [BaireSpace X] {r : Set (X × X)} {b : Set X}
    (hr : BaireMeasurableSet r) (htotal : ∀ x ∈ b, ∀ y ∈ b, (x, y) ∈ r ∨ (y, x) ∈ r)
    (hsections : ∀ y ∈ b, IsMeagre (sectionAt r y)) : IsMeagre b := by
  classical
  obtain ⟨u, hu, hru⟩ := hr.residualEq_isOpen
  let m : Set (X × X) := {p | ¬ (p ∈ r ↔ p ∈ u)}
  have hm : IsMeagre m := hru.mono (fun _ h he => he (iff_of_eq h))
  let n := m ∪ Prod.swap ⁻¹' m
  have hn : IsMeagre n := hm.union (hm.preimage_of_isOpenMap
    (Homeomorph.prodComm X X).continuous (Homeomorph.prodComm X X).isOpenMap)
  let g : Set X := {y | IsMeagre (sectionAt n y)}
  have hg : g ∈ residual X := eventually_meagre_section hn
  let c := b ∩ g
  have no_open {y : X} (hy : y ∈ c) : ∀ x, (x, y) ∉ u := by
    have hs : IsMeagre (sectionAt n y) := hy.2
    have hsmall : IsMeagre (sectionAt u y) := ((hsections y hy.1).union hs).mono (by
      intro x hx
      by_cases hrx : (x, y) ∈ r
      · exact Or.inl hrx
      · exact Or.inr (Or.inl (fun he => hrx (he.mpr hx))))
    have hopen : IsOpen (sectionAt u y) := hu.preimage (continuous_id.prodMk continuous_const)
    exact fun x hx => not_isMeagre_of_isOpen hopen ⟨x, hx⟩ hsmall
  have hc : IsMeagre c := by
    by_cases hne : c.Nonempty
    · obtain ⟨y, hy⟩ := hne
      have hs : IsMeagre (sectionAt n y) := hy.2
      apply hs.mono
      intro x hx
      rcases htotal x hx.1 y hy.1 with hxy | hyx
      · exact Or.inl (fun he => no_open hy x (he.mp hxy))
      · exact Or.inr (fun he => no_open hx y (he.mp hyx))
    · exact IsMeagre.empty.mono (fun x hx => (hne ⟨x, hx⟩).elim)
  have hgc : IsMeagre gᶜ := by simpa only [IsMeagre, compl_compl] using hg
  apply (hc.union hgc).mono
  intro y hy
  by_cases hyg : y ∈ g
  · exact Or.inl ⟨hy, hyg⟩
  · exact Or.inr hyg

end OMA.MO202463

open OMA.MO202463

theorem OMA.solution : type_of% @OMA.S_mo_202463.main := by
  intro X _ _ I _ _ A hA hBP
  let s : Set X := ⋃ i, A i
  let r : Set (X × X) := {p | (∃ i, p.1 ∈ A i) ∧ (∃ i, p.2 ∈ A i) ∧
    ∀ j, p.2 ∈ A j → ∃ i ≤ j, p.1 ∈ A i}
  let initial (j : I) : Set X := {x | ∃ i ≤ j, x ∈ A i}
  have least {x : X} (hx : x ∈ s) : ∃ i, x ∈ A i ∧ ∀ j, x ∈ A j → i ≤ j := by
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | x ∈ A i} (mem_iUnion.mp hx)
    exact ⟨i, hi, fun j hj => le_of_not_gt (hmin j hj)⟩
  have total (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ s) : (x, y) ∈ r ∨ (y, x) ∈ r := by
    obtain ⟨i, hi, hix⟩ := least hx
    obtain ⟨j, hj, hjy⟩ := least hy
    rcases le_total i j with hij | hji
    · exact Or.inl ⟨⟨i, hi⟩, ⟨j, hj⟩, fun k hk => ⟨i, hij.trans (hjy k hk), hi⟩⟩
    · exact Or.inr ⟨⟨j, hj⟩, ⟨i, hi⟩, fun k hk => ⟨j, hji.trans (hix k hk), hj⟩⟩
  have section_subset {y : X} {j : I} (hy : y ∈ A j) : sectionAt r y ⊆ initial j :=
    fun _ hx => hx.2.2 j hy
  have meagre_subset {b : Set X} (hb : b ⊆ s)
      (hs : ∀ y ∈ b, IsMeagre (sectionAt r y)) : IsMeagre b :=
    meagre_of_sections hBP (fun x hx y hy => total x (hb hx) y (hb hy)) hs
  have initial_meagre (j : I) : IsMeagre (initial j) := by
    refine (wellFounded_lt (α := I)).induction (C := fun k => IsMeagre (initial k)) j ?_
    intro k ih
    let earlier : Set X := {x | ∃ i < k, x ∈ A i}
    have hearlier : IsMeagre earlier := meagre_subset (by
      rintro x ⟨i, _, hx⟩
      exact mem_iUnion.mpr ⟨i, hx⟩) (by
      rintro y ⟨i, hi, hy⟩
      exact (ih i hi).mono (section_subset hy))
    apply (hearlier.union (hA k)).mono
    rintro x ⟨i, hi, hx⟩
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact Or.inl ⟨i, hlt, hx⟩
    · exact Or.inr hx
  apply meagre_subset (Subset.rfl : s ⊆ s)
  intro y hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  exact (initial_meagre j).mono (section_subset hj)
