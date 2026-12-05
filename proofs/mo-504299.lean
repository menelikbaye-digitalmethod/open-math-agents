import OMAStatements.S_mo_504299
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push

namespace OMA.S_mo_504299

open scoped BigOperators

section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private theorem iterateUntilFixed_preserves {α : Type*} [DecidableEq α] {step : α → α}
    {P : α → Prop} (hstep : ∀ x, P x → P (step x)) (fuel : ℕ) (x : α) (hx : P x) :
    P (iterateUntilFixed step fuel x) := by
  induction fuel generalizing x with
  | zero => exact hx
  | succ fuel ih =>
    by_cases h : step x = x
    · simpa [iterateUntilFixed, h] using hx
    · simpa [iterateUntilFixed, h] using ih (step x) (hstep x hx)

private theorem iterateUntilFixed_eq_iterate {α : Type*} [DecidableEq α] (step : α → α)
    (fuel : ℕ) (x : α) : iterateUntilFixed step fuel x = step^[fuel] x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : step x = x
    · simp [iterateUntilFixed, h, Function.iterate_fixed h]
    · simpa [iterateUntilFixed, h] using ih (step x)

omit [Group G] in
private theorem fixed_at_capacity {step : Finset G → Finset G} (hstep : ∀ s, s ⊆ step s)
    (fuel : ℕ) (s : Finset G) (hbound : Fintype.card G ≤ s.card + fuel) :
    step (iterateUntilFixed step fuel s) = iterateUntilFixed step fuel s := by
  induction fuel generalizing s with
  | zero =>
    exact (Finset.eq_of_subset_of_card_le (hstep s)
      ((step s).card_le_univ.trans (by simpa using hbound))).symm
  | succ fuel ih =>
    by_cases h : step s = s
    · simp [iterateUntilFixed, h]
    · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hstep s, Ne.symm h⟩)
      simpa [iterateUntilFixed, h] using ih (step s) (by omega)

omit [Fintype G] in
private theorem carrierStep_extends (s : Finset G) : s ⊆ carrierStep s :=
  Finset.subset_union_left.trans Finset.subset_union_left

private theorem subset_closeCarrier (s : Finset G) : s ⊆ closeCarrier s :=
  iterateUntilFixed_preserves
    (fun t h => h.trans (carrierStep_extends t)) _ _ (Finset.subset_insert _ _)

private theorem mem_closeCarrier {s : Finset G} {g : G} :
    g ∈ closeCarrier s ↔ g ∈ Subgroup.closure (s : Set G) := by
  let H := Subgroup.closure (s : Set G)
  have hstart : ∀ a ∈ insert 1 s, a ∈ H := by
    intro a ha
    obtain rfl | ha := Finset.mem_insert.mp ha
    · exact H.one_mem
    · exact Subgroup.subset_closure ha
  constructor
  · exact iterateUntilFixed_preserves (P := fun t => ∀ a ∈ t, a ∈ H) (fun t ht a ha => by
      obtain ha | ha := Finset.mem_union.mp ha
      · obtain ha | ha := Finset.mem_union.mp ha
        · exact ht a ha
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          exact H.inv_mem (ht b hb)
      · obtain ⟨b, hb, ha⟩ := Finset.mem_biUnion.mp ha
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
        exact H.mul_mem (ht b hb) (ht c hc)) _ _ hstart g
  · have hfixed : carrierStep (closeCarrier s) = closeCarrier s :=
      fixed_at_capacity carrierStep_extends _ _ (Nat.le_add_left _ _)
    let K : Subgroup G :=
      { carrier := (closeCarrier s : Set G)
        one_mem' := iterateUntilFixed_preserves (P := fun t => (1 : G) ∈ t)
          (fun t h => carrierStep_extends t h) _ _ (Finset.mem_insert_self _ _)
        mul_mem' := fun ha hb => hfixed ▸ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨_, ha, Finset.mem_image_of_mem _ hb⟩)
        inv_mem' := fun ha => hfixed ▸ Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)) }
    exact fun hg => (Subgroup.closure_le (K := K)).mpr (subset_closeCarrier s) hg

private theorem mem_properCarriers (s : Finset G) : s ∈ properCarriers G ↔ ProperCarrier s := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro hs
    let H : Subgroup G :=
      { carrier := (s : Set G)
        one_mem' := hs.1
        mul_mem' := fun ha hb => hs.2.1 _ ha _ hb
        inv_mem' := fun ha => hs.2.2.1 _ ha }
    refine Finset.mem_filter.mpr ⟨?_, hs⟩
    rw [iterateUntilFixed_eq_iterate]
    have reach (fuel : ℕ) :
        ∃ t ∈ (carrierTableStep^[fuel]) ({{1}} : Finset (Finset G)),
          t ⊆ s ∧ (t = s ∨ fuel < t.card) := by
      induction fuel with
      | zero =>
        exact ⟨{1}, Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr hs.1,
          Or.inr (by simp)⟩
      | succ fuel ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨t, ht, hts, hprogress⟩ := ih
        by_cases hEq : t = s
        · exact ⟨t, Finset.mem_union_left _ ht, hts, Or.inl hEq⟩
        have hsize := hprogress.resolve_left hEq
        obtain ⟨g, hgs, hgt⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.mpr ⟨hts, hEq⟩)
        let u := closeCarrier (insert g t)
        have hin : insert g t ⊆ u := subset_closeCarrier _
        have hus : u ⊆ s := by
          intro a ha
          exact (Subgroup.closure_le (K := H)).mpr
            (Finset.insert_subset_iff.mpr ⟨hgs, hts⟩) (mem_closeCarrier.mp ha)
        have htu : t ⊂ u := Finset.ssubset_iff_subset_ne.mpr
          ⟨(Finset.subset_insert g t).trans hin, fun he =>
            hgt (he.symm ▸ hin (Finset.mem_insert_self _ _))⟩
        refine ⟨u, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩),
          hus, Or.inr (lt_of_le_of_lt (Nat.succ_le_of_lt hsize) (Finset.card_lt_card htu))⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgt⟩)
    obtain ⟨t, ht, _, hEq | hlt⟩ := reach (Fintype.card G)
    · exact hEq ▸ ht
    · exact (hlt.not_ge t.card_le_univ).elim

private theorem generates_iff (s : Finset G) :
    Subgroup.closure (s : Set G) = ⊤ ↔
      ∀ h ∈ maximalCarriers G, ∃ g ∈ s, g ∉ h := by
  classical
  constructor
  · intro hgen h hh
    have hp : ProperCarrier h :=
      (mem_properCarriers h).mp (Finset.mem_filter.mp hh).1
    let H : Subgroup G :=
      { carrier := (h : Set G)
        one_mem' := hp.1
        mul_mem' := fun ha hb => hp.2.1 _ ha _ hb
        inv_mem' := fun ha => hp.2.2.1 _ ha }
    by_contra hnone
    push Not at hnone
    have hsub : Subgroup.closure (s : Set G) ≤ H :=
      (Subgroup.closure_le (K := H)).mpr hnone
    rw [hgen] at hsub
    apply hp.2.2.2
    exact Finset.eq_univ_of_forall fun g => hsub (show g ∈ (⊤ : Subgroup G) by simp)
  · intro hhit
    by_contra hnot
    let H := Subgroup.closure (s : Set G)
    let t := (H : Set G).toFinset
    have ht : ∀ g : G, g ∈ t ↔ g ∈ H := fun g => Set.mem_toFinset
    have hproper : t ∈ properCarriers G := by
      apply (mem_properCarriers t).mpr
      refine ⟨(ht 1).2 H.one_mem, ?_, ?_, ?_⟩
      · intro a ha b hb
        exact (ht _).2 (H.mul_mem ((ht a).1 ha) ((ht b).1 hb))
      · intro a ha
        exact (ht _).2 (H.inv_mem ((ht a).1 ha))
      · intro huniv
        apply hnot
        apply top_unique
        intro g _
        exact (ht g).1 (huniv ▸ Finset.mem_univ g)
    obtain ⟨h, hh, htSub, hmax⟩ : ∃ h ∈ properCarriers G, t ⊆ h ∧
        ∀ j ∈ properCarriers G, h ⊆ j → h = j := by
      let choices := (properCarriers G).filter (t ⊆ ·)
      obtain ⟨h, hh, hbest⟩ :=
        Finset.exists_max_image choices Finset.card
          ⟨t, Finset.mem_filter.mpr ⟨hproper, Finset.Subset.rfl⟩⟩
      obtain ⟨hh, hth⟩ := Finset.mem_filter.mp hh
      refine ⟨h, hh, hth, fun j hj hsub => ?_⟩
      exact Finset.eq_of_subset_of_card_le hsub
        (hbest j (Finset.mem_filter.mpr ⟨hj, hth.trans hsub⟩))
    obtain ⟨g, hg, hgo⟩ := hhit h (Finset.mem_filter.mpr ⟨hh, hmax⟩)
    exact hgo (htSub ((ht g).2 (Subgroup.subset_closure hg)))

private theorem irredundant_iff_witnesses (s : Finset G) :
    IrredundantGenerating s ↔
      (∀ h ∈ maximalCarriers G, ∃ g ∈ s, g ∉ h) ∧
      ∀ g ∈ s, ∃ h ∈ maximalCarriers G, g ∉ h ∧
        ∀ a ∈ s, a ∉ h → a = g := by
  classical
  rw [IrredundantGenerating, generates_iff]
  constructor
  · rintro ⟨hgen, hdel⟩
    refine ⟨hgen, fun g hg => ?_⟩
    have hw := hdel g hg
    simp only [ne_eq, generates_iff] at hw
    push Not at hw
    obtain ⟨h, hh, hrest⟩ := hw
    have hunique : ∀ a ∈ s, a ∉ h → a = g := by
      intro a ha hao
      by_contra hne
      exact hao (hrest a (Finset.mem_erase.mpr ⟨hne, ha⟩))
    obtain ⟨a, ha, hao⟩ := hgen h hh
    exact ⟨h, hh, hunique a ha hao ▸ hao, hunique⟩
  · rintro ⟨hgen, hprivate⟩
    refine ⟨hgen, fun g hg hdel => ?_⟩
    obtain ⟨h, hh, _, hunique⟩ := hprivate g hg
    obtain ⟨a, ha, hao⟩ := (generates_iff _).mp hdel h hh
    obtain ⟨hne, hamem⟩ := Finset.mem_erase.mp ha
    exact hne (hunique a hamem hao)

private theorem mem_profile {g : G} {h : Finset G} :
    h ∈ profile g ↔ h ∈ maximalCarriers G ∧ g ∉ h :=
  Finset.mem_filter

private theorem irredundant_iff_profiles (s : Finset G) :
    IrredundantGenerating s ↔
      ValidProfileSet (s.image profile) ∧ Set.InjOn profile (s : Set G) := by
  rw [irredundant_iff_witnesses]
  constructor
  · rintro ⟨hgen, hprivate⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h hh
      obtain ⟨g, hg, hgo⟩ := hgen h hh
      exact ⟨profile g, Finset.mem_image_of_mem _ hg, mem_profile.mpr ⟨hh, hgo⟩⟩
    · intro p hp
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨h, hh, hgo, hunique⟩ := hprivate g hg
      refine ⟨h, mem_profile.mpr ⟨hh, hgo⟩, fun q hq hqh => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      rw [hunique a ha (mem_profile.mp hqh).2]
    · intro a ha b hb hab
      obtain ⟨h, hh, hbo, hunique⟩ := hprivate b hb
      exact hunique a ha (mem_profile.mp (hab.symm ▸ mem_profile.mpr ⟨hh, hbo⟩)).2
  · rintro ⟨⟨hcover, hprivate⟩, hinj⟩
    constructor
    · intro h hh
      obtain ⟨p, hp, hph⟩ := hcover h hh
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨g, hg, (mem_profile.mp hph).2⟩
    · intro g hg
      obtain ⟨h, hph, hunique⟩ := hprivate (profile g) (Finset.mem_image_of_mem _ hg)
      obtain ⟨hh, hgo⟩ := mem_profile.mp hph
      refine ⟨h, hh, hgo, fun a ha hao => hinj ha hg ?_⟩
      exact hunique (profile a) (Finset.mem_image_of_mem _ ha) (mem_profile.mpr ⟨hh, hao⟩)

private theorem mem_profileSets {k : ℕ} {s : Finset (Finset (Finset G))} :
    s ∈ profileSets G k ↔
      (s ⊆ Finset.univ.image profile ∧ s.card = k) ∧ ValidProfileSet s := by
  rw [profileSets, Finset.mem_filter, Finset.mem_powersetCard]

private theorem profile_of_choice {k : ℕ} (ticket : SamplingTicket G k)
    (p : ticket.1.val) : profile (ticket.2 p).val = p.val := by
  have hm := (ticket.2 p).property
  exact (Finset.mem_filter.mp hm).2

private theorem sample_profiles {k : ℕ} (ticket : SamplingTicket G k) :
    (sample ticket).image profile = ticket.1.val := by
  ext p
  constructor
  · intro hp
    obtain ⟨g, hg, hgp⟩ := Finset.mem_image.mp hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hg
    rw [profile_of_choice] at hgp
    exact hgp ▸ q.property
  · intro hp
    let q : ticket.1.val := ⟨p, hp⟩
    exact Finset.mem_image.mpr ⟨(ticket.2 q).val,
      Finset.mem_image_of_mem _ (Finset.mem_attach _ q), profile_of_choice ticket q⟩

private theorem sample_profile_injective {k : ℕ} (ticket : SamplingTicket G k) :
    Set.InjOn profile (sample ticket : Set G) := by
  intro a ha b hb hab
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hb
  rw [profile_of_choice, profile_of_choice] at hab
  exact congrArg (fun j => (ticket.2 j).val) (Subtype.ext hab)

private theorem sample_correct {k : ℕ} (ticket : SamplingTicket G k) :
    (sample ticket).card = k ∧ IrredundantGenerating (sample ticket) := by
  obtain ⟨⟨_, hcard⟩, hvalid⟩ := mem_profileSets.mp ticket.1.property
  have hinj := sample_profile_injective ticket
  constructor
  · rw [← Finset.card_image_of_injOn hinj, sample_profiles]
    exact hcard
  · apply (irredundant_iff_profiles _).mpr
    rw [sample_profiles]
    exact ⟨hvalid, hinj⟩

private theorem sample_injective {k : ℕ} : Function.Injective (@sample G _ _ _ k) := by
  intro a b hab
  have hs : a.1 = b.1 := Subtype.ext
    ((sample_profiles a).symm.trans
      ((congrArg (fun u => u.image profile) hab).trans (sample_profiles b)))
  obtain ⟨s, f⟩ := a
  obtain ⟨t, g⟩ := b
  change s = t at hs
  subst t
  congr 1
  funext p
  apply Subtype.ext
  have hleft : (f p).val ∈ sample (⟨s, f⟩ : SamplingTicket G k) :=
    Finset.mem_image_of_mem _ (Finset.mem_attach _ p)
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (hab ▸ hleft)
  have hpq : q = p := by
    apply Subtype.ext
    calc
      q.val = profile (g q).val := (profile_of_choice ⟨s, g⟩ q).symm
      _ = profile (f p).val := congrArg profile hq
      _ = p.val := profile_of_choice ⟨s, f⟩ p
  subst q
  exact hq.symm

private theorem sample_exists {k : ℕ} {s : Finset G} (hc : s.card = k)
    (hi : IrredundantGenerating s) : ∃ ticket : SamplingTicket G k, sample ticket = s := by
  classical
  obtain ⟨hvalid, hinj⟩ := (irredundant_iff_profiles s).mp hi
  let shape : (profileSets G k) :=
    ⟨s.image profile, mem_profileSets.mpr
      ⟨⟨Finset.image_subset_image (Finset.subset_univ _),
        (Finset.card_image_of_injOn hinj).trans hc⟩, hvalid⟩⟩
  have hpre (p : shape.val) : ∃ g ∈ s, profile g = p.val :=
    Finset.mem_image.mp p.property
  choose g hg hgp using hpre
  let ticket : SamplingTicket G k :=
    ⟨shape, fun p => ⟨g p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp p⟩⟩⟩
  refine ⟨ticket, Finset.Subset.antisymm ?_ ?_⟩
  · intro a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    exact hg p
  · intro a ha
    let p : shape.val := ⟨profile a, Finset.mem_image_of_mem _ ha⟩
    have heq : g p = a := hinj (hg p) ha (hgp p)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_attach _ p, heq⟩


end

end OMA.S_mo_504299

open OMA.S_mo_504299 in
theorem OMA.solution : type_of% @OMA.S_mo_504299.main := by
  intro n k
  let rank := @ticketRank (Equiv.Perm (Fin n)) _ _ _ (permutationOrder n) k
  constructor
  · intro i
    exact sample_correct (rank.symm i)
  · intro s hc hi
    obtain ⟨ticket, ht⟩ := sample_exists hc hi
    refine ⟨rank ticket, ?_, fun i hi => ?_⟩
    · change sample (rank.symm (rank ticket)) = s
      simpa only [Equiv.symm_apply_apply] using ht
    · have he : rank.symm i = ticket := sample_injective (hi.trans ht.symm)
      simpa only [Equiv.apply_symm_apply] using congrArg rank he
