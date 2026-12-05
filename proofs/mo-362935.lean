import OMAStatements.S_mo_362935
import Mathlib

namespace OMA.S_mo_362935

open Set Function Cardinal Ordinal TopologicalSpace
open scoped Ordinal Cardinal

private abbrev Index := Iio (ω₁ : Ordinal.{0})

private lemma initial_countable (a : Index) : (Iio a).Countable := by
  have ha : (Iio a.val).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0,
      ← Cardinal.lt_aleph_one_iff]
    exact Cardinal.lt_omega_iff_card_lt.mp a.2
  have : Countable (Iio a.val) := ha.to_subtype
  apply Set.countable_coe_iff.mp
  have hinj : Injective (fun b : Iio a => (⟨b.val.val, b.2⟩ : Iio a.val)) :=
    fun x y h => by
      have he : x.val.val = y.val.val := congrArg (fun b : Iio a.val => b.val) h
      exact Subtype.ext (Subtype.ext he)
  exact hinj.countable

private lemma index_not_countable : ¬ Countable Index := by
  intro hc
  have h := Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_coe_iff.mp hc)
  rw [Cardinal.mk_Iio_ordinal, Ordinal.card_omega, Cardinal.lift_le_aleph0] at h
  exact Cardinal.aleph0_lt_aleph_one.not_ge h

private def EventuallyLess (f g : ℕ → ℕ) : Prop := ∃ N, ∀ n ≥ N, f n < g n

private lemma exists_upper {I : Type*} [Countable I] (f : I → ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ i, EventuallyLess (f i) g := by
  classical
  obtain hi | hi := isEmpty_or_nonempty I
  · exact ⟨fun _ => 0, fun i => isEmptyElim i⟩
  · obtain ⟨e, he⟩ := countable_iff_exists_surjective.mp (inferInstance : Countable I)
    refine ⟨fun n => (Finset.range (n + 1)).sup (fun j => f (e j) n) + 1, ?_⟩
    intro i
    obtain ⟨j, rfl⟩ := he i
    refine ⟨j, fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => f (e j) n) ?_)⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hn)

private noncomputable def next (a : Index) (f : ∀ b : Index, b < a → ℕ → ℕ) : ℕ → ℕ :=
  letI := (initial_countable a).to_subtype
  (exists_upper (fun b : Iio a => f b.val b.2)).choose

private lemma next_spec (a : Index) (f : ∀ b : Index, b < a → ℕ → ℕ)
    {b : Index} (hb : b < a) : EventuallyLess (f b hb) (next a f) :=
  letI := (initial_countable a).to_subtype
  (exists_upper (fun c : Iio a => f c.val c.2)).choose_spec ⟨b, hb⟩

private noncomputable def seq (a : Index) : ℕ → ℕ :=
  wellFounded_lt.fix next a

private lemma eventually_seq_lt {a b : Index} (hab : a < b) :
    EventuallyLess (seq a) (seq b) := by
  have he : seq b = next b (fun a _ => seq a) :=
    wellFounded_lt.fix_eq next b
  rw [he]
  exact next_spec b (fun a _ => seq a) hab

private def bits (f : ℕ → ℕ) (i j : ℕ) : Bool := decide (j < f i)

private lemma bits_injective : Injective bits := by
  intro f g h
  funext i
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have he := congrFun (congrFun h i) (g i)
    simp [bits, hlt] at he
  · by_contra! hlt
    have he := congrFun (congrFun h i) (f i)
    simp [bits, hlt] at he

private noncomputable def cantorCoding : (ℕ → ℕ → Bool) ≃ₜ cantorSet :=
  cantorSpaceHomeomorphNatToCantorSpace.symm.trans cantorSetHomeomorphNatToBool.symm

private noncomputable def point (a : Index) : ℝ := (cantorCoding (bits (seq a))).val

private lemma point_injective : Injective point := by
  intro a b h
  have he : seq a = seq b :=
    bits_injective (cantorCoding.injective (Subtype.ext h))
  rcases lt_trichotomy a b with hab | hab | hba
  · obtain ⟨N, hN⟩ := eventually_seq_lt hab
    exact ((hN N le_rfl).ne (congrFun he N)).elim
  · exact hab
  · obtain ⟨N, hN⟩ := eventually_seq_lt hba
    exact ((hN N le_rfl).ne (congrFun he.symm N)).elim

private lemma has_no_isolated_uncountable_part {R : Set ℝ} (hR : ¬ R.Countable) :
    ∃ S ⊆ R, ¬ S.Countable ∧ ∀ x : S, ¬ IsOpen ({x} : Set S) := by
  classical
  let B := {U ∈ countableBasis ℝ | (R ∩ U).Countable}
  let bad := ⋃ U ∈ B, R ∩ U
  let S := R \ bad
  have hB : B.Countable := (countable_countableBasis ℝ).mono fun _ h => h.1
  have hbad : bad.Countable := hB.biUnion fun U hU => hU.2
  have hS : ¬ S.Countable := by
    intro h
    apply hR
    exact (h.union hbad).mono fun x hx => by
      by_cases hx' : x ∈ bad
      · exact Or.inr hx'
      · exact Or.inl ⟨hx, hx'⟩
  refine ⟨S, sdiff_subset, hS, ?_⟩
  intro x hx
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp hx
  have hxU : (x : ℝ) ∈ U := by
    have h : x ∈ ({x} : Set S) := mem_singleton x
    rwa [← he] at h
  obtain ⟨V, hVB, hxV, hVU⟩ := (isBasis_countableBasis ℝ).isOpen_iff.mp hU _ hxU
  have hcount : (R ∩ V).Countable := by
    refine (hbad.union (countable_singleton (x : ℝ))).mono fun y hy => ?_
    by_cases h : y ∈ bad
    · exact Or.inl h
    · let z : S := ⟨y, ⟨hy.1, h⟩⟩
      have hz : z ∈ ((↑) : S → ℝ) ⁻¹' U := hVU hy.2
      have hz' : z = x := mem_singleton_iff.mp (he ▸ hz)
      exact Or.inr (mem_singleton_iff.mpr (congrArg Subtype.val hz'))
  exact x.2.2 (mem_iUnion₂.mpr ⟨V, ⟨hVB, hcount⟩, x.2.1, hxV⟩)


private lemma countable_initial_closed (a : Index) : (Iic a).Countable := by
  convert (initial_countable a).insert a using 1
  ext x
  simp [le_iff_lt_or_eq, or_comm]

private lemma eventuallyLess_not_reverse {f g : ℕ → ℕ}
    (h : EventuallyLess f g) (hr : EventuallyLess g f) : False := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨M, hM⟩ := hr
  exact (hN (max N M) (le_max_left _ _)).not_ge (hM _ (le_max_right _ _)).le

private lemma countable_meagre {t : Set ℝ} (ht : ∀ x : t, ¬ IsOpen ({x} : Set t))
    {D : Set t} (hD : D.Countable) : IsMeagre D := by
  have hs (x : t) : IsMeagre ({x} : Set t) := by
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense, isClosed_singleton.closure_eq]
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    have he : y = x := mem_singleton_iff.mp (interior_subset hy)
    subst y
    have he' : interior ({x} : Set t) = {x} :=
      Subset.antisymm interior_subset (singleton_subset_iff.mpr hy)
    exact ht x (he' ▸ isOpen_interior)
  have he : D = ⋃ x ∈ D, ({x} : Set t) := by
    ext x
    simp
  rw [he]
  exact isMeagre_biUnion hD fun x _ => hs x

private lemma subspace_meagre (t : Set ℝ) (h : t ⊆ range point)
    (ht : ∀ x : t, ¬ IsOpen ({x} : Set t)) : IsMeagre (univ : Set t) := by
  classical
  choose index hindex using fun x : t => h x.2
  have hindexInj : Injective index := by
    intro x y he
    apply Subtype.ext
    rw [← hindex x, ← hindex y, he]
  let code (x : t) : cantorSet :=
    ⟨x.val, hindex x ▸ (cantorCoding (bits (seq (index x)))).2⟩
  let decode (x : t) := cantorCoding.symm (code x)
  have hcCode : Continuous code := continuous_subtype_val.subtype_mk _
  have hcDecode : Continuous decode := cantorCoding.symm.continuous.comp hcCode
  have hdecode (x : t) : decode x = bits (seq (index x)) := by
    have he : code x = cantorCoding (bits (seq (index x))) := Subtype.ext (hindex x).symm
    change cantorCoding.symm (code x) = _
    rw [he, Homeomorph.symm_apply_apply]
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense t
  have : Countable D := hDc.to_subtype
  let a : Index := ⟨⨆ x : D, (index x.val).val,
    Ordinal.iSup_lt_omega_one (fun x => (index x.val).2)⟩
  have hbound {x : t} (hx : x ∈ D) : index x ≤ a :=
    Ordinal.le_iSup (fun y : D => (index y.val).val) ⟨x, hx⟩
  let initial : Set t := index ⁻¹' Iic a
  have hcInitial : initial.Countable := (countable_initial_closed a).preimage hindexInj
  let tail (N : ℕ) := ⋂ m : ℕ, ⋂ (_ : N ≤ m), {x : t | decode x m (seq a m) = true}
  have hcTail (N : ℕ) : IsClosed (tail N) := by
    apply isClosed_iInter
    intro m
    apply isClosed_iInter
    intro _
    have hcont := (continuous_apply (seq a m)).comp ((continuous_apply m).comp hcDecode)
    exact isClosed_singleton.preimage hcont
  have htail (N : ℕ) (x : t) : x ∈ tail N ↔ ∀ n ≥ N, seq a n < seq (index x) n := by
    simp [tail, hdecode, bits]
  have htailDisjoint (N : ℕ) : Disjoint (tail N) D := by
    refine Set.disjoint_left.mpr fun x hx hDx => ?_
    have hf : EventuallyLess (seq a) (seq (index x)) := ⟨N, (htail N x).mp hx⟩
    rcases (hbound hDx).lt_or_eq with hlt | he
    · exact eventuallyLess_not_reverse hf (eventually_seq_lt hlt)
    · obtain ⟨M, hM⟩ := hf
      exact (lt_irrefl (seq a M)) (he ▸ hM M le_rfl)
  have hmTail (N : ℕ) : IsMeagre (tail N) := by
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense, (hcTail N).closure_eq]
    by_contra! hn
    obtain ⟨x, hxD, hxO⟩ := hD.exists_mem_open isOpen_interior hn
    exact Set.disjoint_left.mp (htailDisjoint N) (interior_subset hxO) hxD
  have hcover : (univ : Set t) ⊆ initial ∪ ⋃ N, tail N := by
    intro x _
    by_cases hia : index x ≤ a
    · exact Or.inl hia
    · obtain ⟨N, hN⟩ := eventually_seq_lt (lt_of_not_ge hia)
      exact Or.inr (mem_iUnion.mpr ⟨N, (htail N x).mpr hN⟩)
  exact ((countable_meagre ht hcInitial).union (isMeagre_iUnion hmTail)).mono hcover

private lemma counterexample :
    ¬ (∀ s : Set ℝ, (∀ x : s, ¬ IsOpen ({x} : Set s)) → ¬ s.Countable →
      ∃ t : Set ℝ, t ⊆ s ∧ (∀ x : t, ¬ IsOpen ({x} : Set t)) ∧
        ¬ t.Countable ∧ ¬ IsMeagre (univ : Set t)) := by
  intro h
  have hr : ¬ (range point).Countable := by
    intro hc
    have : Countable (range point) := hc.to_subtype
    exact index_not_countable (point_injective.codRestrict fun a => mem_range_self a).countable
  obtain ⟨S, hSR, hSc, hS⟩ := has_no_isolated_uncountable_part hr
  obtain ⟨t, hts, ht, _, htm⟩ := h S hS hSc
  exact htm (subspace_meagre t (hts.trans hSR) ht)

end OMA.S_mo_362935

theorem OMA.solution : type_of% @OMA.S_mo_362935.main :=
  OMA.S_mo_362935.counterexample
