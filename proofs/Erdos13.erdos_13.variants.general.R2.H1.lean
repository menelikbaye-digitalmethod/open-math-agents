import OMAReductions.R_Erdos13_erdos_13_variants_general_R2
/-! -/
open _root_ renaming Finset→ Ψ,ZMod→ Á,Disjoint→ É,congrArg→ Ø,mul_comm→ î,mul_le_mul_of_nonneg_left→ Ĉ,mul_assoc→ ĉ,cauchy_davenport_add_of_linearOrder_isCancelAdd→ ĝ,add_comm→ Ħ,dvd_mul_left→ Į,le_rfl→ eN,mul_one→ am,pow_pos→ aW,pow_succ→ aX,zero_add→ aY,if_neg→ aZ,dvd_mul_right→ b0,min_le_left→ bI,if_pos→ bJ,mul_le_mul_of_nonneg_right→ cL,min_le_right→ cM,mul_nonneg→ cN,one_mul→ cO,le_trans→ ň,smul_eq_mul→ Ň,nsmul_eq_mul→ qE,smul_mul_smul_comm→ qG,subset_trans→ qH,DecidableEq→ ķ,AddCommGroup→ qK,addOrderOf_dvd_iff_nsmul_eq_zero→ qL
open Finset renaming Icc→ À,filter_subset→ Ä,card_le_card→ Å,disjoint_left→ Ë,Ioc→ Ñ,card_union_of_disjoint→ Ó,add_mem_add→ ç,mem_add→ Ą,Ico→ Đ,mem_union→ ĥ,add_subset_add→ Ś,card_le_card_of_injOn→ qd,mem_image→ ű,sum_congr→ b2,mem_singleton→ al,univ→ aM,nonempty_iff_ne_empty→ aO,mem_filter→ Ŋ,mul_sum→ ō,sum_const→ bF,card_range→ bG,card_singleton→ bH,card→ cD,sum_comm→ cK,card_image_of_injective→ eC,gcd_dvd→ eF,sum_le_sum→ Ŷ,coe_vadd_finset→ eP,coe_inj→ eQ,coe_sort_coe→ k3,add_nonempty→ k7,gcd_cons→ k8,card_eq_sum_card_fiberwise→ kb,sum_add_distrib→ kc,card_empty→ kd,card_pos→ kk,eq_of_subset_of_card_le→ kt,image_nsmul→ kw,image_image→ kA,prod_const→ kH,prod_div_distrib→ kI,mem_Icc→ Ű,mem_Ioc→ ų,mem_Ico→ aw,mem_inter→ b1,mem_sdiff→ ŵ,mem_univ→ bc,mem_range→ Ō,mem_erase→ bt,mem_insert→ bB,mem_product→ c0,mem_div→ cb,filter→ Ů,image→ ů,erase→ dv,Nonempty→ ř,not_nonempty_iff_eq_empty→ Ķ,card_image_iff→ Ŝ,union_subset→ ĭ,inter_subset_right→ ŋ,inter_subset_left→ qg,mul_subset_mul_left→ qh,mul_subset_mul→ qi,mem_union_right→ qj,mem_union_left→ qk,card_sdiff_of_subset→ ql,card_le_card_mul_right→ qm,card_union_le→ qn,mem_image_of_mem→ qo,card_eq_zero→ qp,mem_vadd_finset→ qq,smul_finset_subset_smul→ qr,card_smul_finset→ qs,mem_smul_finset→ qt,vadd_mem_vadd_finset→ qu,union_inter_distrib_right→ qv,vadd_finset_subset_add→ qw,sum_range_succ→ qx,range→ ś,eq_empty_iff_forall_notMem→ qz,not_subset→ qA,sum_le_sum_of_subset_of_nonneg→ qB,mem_of_mem_inter_right→ qC
open Nat renaming mul_le_mul_left→ È,dvd_iff_mod_eq_zero→ Ð,mul_le_mul_right→ Õ,mod_lt→ á,zero_le→ í,sub_add_cancel→ û,add_mod→ ý,mod_add_div→ ć,eq_of_mul_eq_mul_left→ ē,mul_comm→ Ĕ,Coprime→ Ĝ,mul_add→ Ĥ,dvd_of_mod_eq_zero→ qe,le_of_dvd→ qc,Prime→ qJ,mul_one→ qD,mod_mod_of_dvd→ e1,le_div_iff_mul_le→ aQ,modEq_and_modEq_iff_modEq_mul→ qf,add_mul→ bs,one_mul→ bA,div_add_mod→ dV,le_of_mul_le_mul_left→ qy,ne_of_gt→ de,exists_eq_succ_of_ne_zero→ cB,div_mul_le_self→ ar,add_assoc→ cp,pos_of_ne_zero→ ag,div_pos→ ah,succ_mul→ ai,div_lt_iff_lt_mul→ aj,mul_le_mul→ ak,sub_le→ aL,add_sub_of_le→ aP,le_add_right→ aR,card_Icc→ aS,mul_assoc→ aT,add_le_add_left→ aU,add_left_cancel→ bz,pow_pos→ bC,card_Ioc→ bD,card_eq_fintype_card→ cu,strong_induction_on→ cw,div_le_div_right→ cA,mul_div_le→ cC,div_mul_cancel→ cE,Ioc_filter_dvd_card_eq_div→ cF,cast_nonneg→ cG,cast_add→ eG,mul_pos→ eH,le_sub_iff_add_le→ eI,mod_eq_of_lt→ eJ,le_of_mul_le_mul_right→ eO,mul_lt_mul_of_pos_left→ eS,cast_id→ eT,pow_le_pow_right→ eU,le_mul_of_pos_left→ eV,find_spec→ k6,add_right_cancel→ k9,modEq_iff_exists_eq_add→ ke,sub_pos_of_lt→ kg,mul_mod_mul_left→ kj,add_le_add→ ks,le_of_lt_succ→ kB,mod_injOn_Ico→ kC,le_mul_of_pos_right→ kD,not_le_of_lt→ kE,pow_le_pow_left→ kF,cast_div_le→ kG,cast_prod→ kK,ordProj_mul_ordCompl_eq_self→ kN,mul_div_cancel'→ Ŵ,one_le_iff_ne_zero→ qM
open ZMod renaming natCast_eq_natCast_iff→ Ò,natCast_eq_zero_iff→ â,card→ aN,val_natCast_of_lt→ cz,val→ eD,natCast_eq_natCast_iff'→ Ų
open Or renaming inl→ ê,inr→ ð
open Real renaming log→ þ,log_le_log→ aV,log_pow→ bE,log_le_sub_one_of_pos→ cI,sq_sqrt→ kL,log_mul→ kM
open Set renaming InjOn→ ă,image→ cs,mem_range_self→ ct
open Int renaming natCast_nonneg→ cJ,ofNat_sub→ cv,natCast_add→ eu,le_of_dvd→ k5
open And renaming intro→ ap
open Function renaming Injective→ cy
open Fin renaming sum_univ_two→ eK,sum_univ_succ→ eL,forall_fin_two→ km,cons_zero→ kp,cons_succ→ kq
open Fintype renaming card_fin→ eM,card_congr→ k4,ofFinite→ kx,card_pos→ kz
open List renaming sum_ofFn→ kv
open SetLike renaming mem_coe→ qN
section
open Function MulAction
open scoped Pointwise
namespace Finset
variable {ι α : Type*}
section Group
variable [Group α] [ķ α] {s t : Ψ α} {a : α}
instance (s : Ψ α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  λ a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)
def Ã (s : Ψ α) : Ψ α := {a ∈ s / s | a • s = s}
@[simp]
lemma ø (d : ř s) : a ∈ s.Ã ↔ a • s = s := by
  rw [Ã, Ŋ, cb, and_iff_right_of_imp]
  let ⟨b, c⟩ := d
  exact λ h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset c, _, c, mul_div_cancel_right _ _⟩
lemma i9 (c : a ∈ s) : s.Ã ⊆ s / {a} := by
  refine λ b hb ↦ cb.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [ø ⟨a, c⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset c
@[simp]
lemma ď (b : ř s) : (s.Ã : Set α) = stabilizer α (s : Set α) := by
  ext; simp [ø b]
lemma h7 (b : ř s) : a ∈ s.Ã ↔ s ⊆ a • s := by
  rw [← qN, ď b, qN, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]
lemma dL (b : ř s) : a ∈ s.Ã ↔ a • s ⊆ s := by
  rw [← qN, ď b, qN, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]
lemma ø' (c : ř s) : a ∈ s.Ã ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← qN, ď c, qN, stabilizer_coe_finset, mem_stabilizer_finset']
@[simp]
lemma dC : Ã (∅ : Ψ α) = ∅ := by simp [Ã]
lemma Nonempty.q3 : s.Ã.Nonempty → ř s := by
  simp_rw [aO, not_imp_not]; rintro rfl; exact dC
@[simp]
lemma Ł : (1 : α) ∈ s.Ã ↔ ř s :=
  ⟨λ h ↦ Nonempty.q3 ⟨_, h⟩, λ h ↦ (ø h).2 <| one_smul _ _⟩
lemma Nonempty.Ã (h : ř s) : s.Ã.Nonempty := ⟨_, (Ł.2 h)⟩
lemma Nonempty.q2 (h : ř s) : s.Ã.Nontrivial ↔ s.Ã ≠ 1 :=
  nontrivial_iff_ne_singleton (Ł.2 h)
lemma dK (b : ř t) : s.Ã ⊆ (s * t).Ã := by
  obtain rfl | g := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, ø g, ø (g.mul b)]
  rintro a h
  rw [← smul_mul_assoc, h]
@[simp]
lemma cg (s : Ψ α) : s.Ã * s = s := by
  obtain rfl | d := s.eq_empty_or_nonempty
  · rfl
  · simp only [← coe_inj, d, coe_mul, ď, stabilizer_mul_self]
lemma gL (b : ř t) : s * t ⊆ t ↔ s ⊆ t.Ã := by
  simp_rw [← Ň, ← biUnion_smul_finset, biUnion_subset,
    ← dL b, subset_iff]
lemma aK (b : a ∈ s.Ã) : a • s.Ã = s.Ã := by
  obtain rfl | d := s.eq_empty_or_nonempty
  · simp
  rw [← qN, ď d, qN] at b
  rw [← coe_inj, coe_smul_finset, ď d, smul_coe_set b]
@[simp]
lemma ł (s : Ψ α) : s.Ã * s.Ã = s.Ã := by
  obtain rfl | d := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← Ň, ← biUnion_smul_finset, biUnion_congr rfl λ _ ↦ aK,
      ← sup_eq_biUnion, sup_const d.Ã]
lemma iS : s.Ã ∩ t.Ã ⊆ (s ∪ t).Ã := by
  obtain rfl | c := s.eq_empty_or_nonempty
  · simp
  obtain rfl | d := t.eq_empty_or_nonempty
  · simp
  intro x b
  rw [ø (c.mono subset_union_left), smul_finset_union,
    (ø c).1 (mem_of_mem_inter_left b),
    (ø d).1 (qC b)]
end Group
variable [CommGroup α] [ķ α] {s t : Ψ α} {a : α}
lemma iY (b : ř s) : t.Ã ⊆ (s * t).Ã := by
  rw [î]; exact dK b
@[simp]
lemma aq (s : Ψ α) : s * s.Ã = s := by rw [î]; exact cg _
lemma gD (b : a ∈ s) : a • s.Ã ⊆ s :=
  (qr b).trans s.aq.subset
lemma iF (b : ř s) : s * t ⊆ s ↔ t ⊆ s.Ã := by
  rw [î, gL b]
@[simp]
lemma iT (a : α) (s : Ψ α) : (a • s).Ã = s.Ã := by
  obtain rfl | d := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, ď d, ď d.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]
lemma iv (b : ř s) :
    (s.image (↑) : Ψ (α ⧸ stabilizer α (s : Set α))).Ã = 1 := by
  simp_rw [← coe_inj, ď (b.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]
lemma dy (b : ř t) (s) :
    QuotientGroup.mk ⁻¹' (cs ((↑) : α → α ⧸ stabilizer α (t : Set α)) s) = s * t.Ã := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, ď b, stabilizer_coe_finset]
lemma gN (s : Ψ α) :
    QuotientGroup.mk ⁻¹' (cs ((↑) : α → α ⧸ stabilizer α (s : Set α)) s) = s := by
  obtain rfl | j := s.eq_empty_or_nonempty
  · simp
  · rw [dy j s, ← coe_mul, aq]
lemma bZ (s : Ψ α) :
    (Set.range λ a : α ↦ a • s.Ã).PairwiseDisjoint id := by
  obtain rfl | z := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, ď z]
  exact λ h ↦ isBlock_subgroup h
lemma ea :
    ¬a • s.Ã ⊆ t * s.Ã → É (a • s.Ã) (t * s.Ã) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← Ň, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, k, h⟩
  rw [s.bZ.eq (ct _) (ct _) h]
  grind
lemma br (s t : Ψ α) : #t.Ã ∣ #(s * t.Ã) :=
  card_dvd_card_smul_right <|
    t.bZ.subset <| Set.image_subset_range _ _
abbrev dD (b : ř s) : Fintype (stabilizer α s) where
  elems := s.Ã.attach.map
    ⟨Subtype.map id λ _ ↦ (ø b).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (ø b).2 a.2⟩, mem_attach _ ⟨_, (ø b).2 a.2⟩, Subtype.ext rfl⟩
lemma cT (b : ř s) (h : s.Ã ⊆ t.Ã) :
    #s.Ã ∣ #t.Ã := by
  obtain rfl | x := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, ď b, ď x, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := dD b
  let : Fintype (stabilizer α t) := dD x
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, cu]
    change _ = #(s.Ã.attach.map
    ⟨Subtype.map id λ _ ↦ (ø b).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, cu]
    change _ = #(t.Ã.attach.map
      ⟨Subtype.map id λ _ ↦ (ø x).1, Subtype.map_injective _ injective_id⟩)
    simp
lemma q0 (s t : Ψ α)
    [ķ (α ⧸ stabilizer α (t : Set α))] :
    #t.Ã * #(ů ((↑) : α → α ⧸ stabilizer α (t : Set α)) s) = #(s * t.Ã) := by
  obtain rfl | j := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ (cs ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)
  let c : ↥(stabilizer α (t : Set α)) = ↥t.Ã := by simp_all
  let b := this.trans ((Equiv.cast c).prodCongr (Equiv.refl _))
  rw [dy j] at b
  simpa [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, ű, Set.mem_image, qN, forall_const, eq_comm]
    using k4 b
lemma ed (s t : Ψ α) :
    #(s * t) = #(s * t).Ã * #(ů ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (s * t)) := by
  obtain rfl | j := s.eq_empty_or_nonempty
  · simp
  obtain rfl | x := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    cs ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) ↑(s * t)
  let c : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).Ã := by
    rw [← SetLike.coe_sort_coe, ← ď (j.mul x), k3]
  let b := this.trans <| (Equiv.cast c).prodCongr (Equiv.refl _)
  rw [gN] at b
  simpa [-coe_mul] using k4 b
end Finset
open Function MulAction
open scoped Pointwise
variable {α : Type*} [CommGroup α] [ķ α] {s s' t t' C : Ψ α} {a b : α}
namespace Finset
lemma bN (A : (ř (s ∩ a • C.Ã)))
    (B : (ř (t ∩ b • C.Ã))) (g : ¬(a * b) • C.Ã ⊆ s * t) :
    (s ∩ a • C.Ã * (t ∩ b • C.Ã)).Ã ⊂ C.Ã := by
  have e : ř C := by
    contrapose! g
    simp [g, dC, smul_finset_empty, empty_subset]
  obtain ⟨x, j⟩ := A
  obtain ⟨y, l⟩ := B
  obtain ⟨c, q, o⟩ := qt.1 (qC j)
  obtain ⟨d, r, p⟩ := qt.1 (qC l)
  have f : (s ∩ a • C.Ã * (t ∩ b • C.Ã)).Ã ⊆ C.Ã := by
    have h:= mul_mem_mul j l
    apply qH (i9 h)
    have : s ∩ a • C.Ã * (t ∩ b • C.Ã) ⊆ (x * y) • C.Ã := by
      apply qH (qi ŋ ŋ)
      rw [qG]
      rw [← o, ← p, qG, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x j y l
      rw [aK r, aK q, ø e, ← smul_smul,
        (ø e).1 l, (ø e).1 j]
    apply qH (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, ĉ]
  have : (a * b) • C.Ã = (a * c * (b * d)) • C.Ã := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, Ň, ĉ, î c _, ← ĉ, ←
      ĉ, ← ĉ, ĉ _ a b, inv_mul_cancel (a * b), cO, ← Ň,
      smul_assoc, aK q, aK r]
  have i : s ∩ a • C.Ã * (t ∩ b • C.Ã) ⊆ (a * b) • C.Ã := by
    apply qH (qi ŋ ŋ)
    simp [qG, ł, subset_refl]
  have n:= mul_mem_mul j l
  rw [this] at i
  rw [this] at g
  obtain ⟨z, u, k⟩ := qA.1 g
  obtain ⟨w, v, m⟩ := qt.1 u
  refine (Finset.ssubset_iff_of_subset f).2 ⟨w, v, ?_⟩
  rw [ø' ⟨x * y, n⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [Ň, î w, ← Ň (b := w), m]
  exact notMem_mono (qi qg qg) k
lemma e5 (A : (ř (s ∩ a • C.Ã))) (B : (ř (t ∩ b • C.Ã)))
    (f : ¬(a * b) • C.Ã ⊆ s * t)
    (j : É C (s ∩ a • C.Ã * (t ∩ b • C.Ã))) :
    (C ∪ s ∩ a • C.Ã * (t ∩ b • C.Ã)).Ã =
      (s ∩ a • C.Ã * (t ∩ b • C.Ã)).Ã := by
  obtain rfl | z := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (bN A B f).subset Subset.rfl).trans
          iS).antisymm'
      λ x hx ↦ ?_
  replace hx := (ø <| (A.mul B).mono subset_union_right).1 hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.Ã by
    rw [(ø z).1 hxC] at hx
    rw [h7 (A.mul B)]
    exact j.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [dL z]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.Ã * (t ∩ b • C.Ã))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  let i :
    ((C.biUnion λ y ↦ x • y • C.Ã) ∩
        (s ∩ a • C.Ã * (t ∩ b • C.Ã))).Nonempty := by
    have : (x • C.biUnion λ y ↦ y • C.Ã) = C.biUnion λ y ↦ x • y • C.Ã :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, Ň] at i
  let ⟨y, k, g⟩ := i
  let d : (x * y) • C.Ã ⊆ x • C := by
    rw [← Ň, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact gD k
  let c : É ((x * y) • C.Ã) C := by
    convert ea λ c ↦ _
    · exact C.aq.symm
    rw [aq] at c
    exact g.not_disjoint (j.mono_left c)
  suffices s ∩ a • C.Ã * (t ∩ b • C.Ã) ⊂ (a * b) • C.Ã by
    have := (Å (c.left_le_of_le_sup_left (d.trans <| subset_union_left.trans hx.subset))).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [qs]
  apply ssubset_of_subset_not_subset
  · refine (qi ŋ ŋ).trans ?_
    simp [qG, ł, subset_refl]
  · contrapose f
    exact (ň f (qi qg qg))
lemma d9
    (g : #(s' * (s' * t').Ã) + #(t' * (s' * t').Ã) ≤ #(s' * t') + #(s' * t').Ã)
    (d : #(s ∩ t) + #((s ∪ t) * C.Ã) ≤ #C + #C.Ã)
    (c :
      #(C ∪ s' * t') + #(C ∪ s' * t').Ã < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').Ã))
    (f : (C ∪ s' * t').Ã = (s' * t').Ã) (e : É C (s' * t')) :
    (#((s ∪ t) * C.Ã) - #((s ∪ t) * (s' * t').Ã) : ℤ) <
      #C.Ã - #(s' * (s' * t').Ã) - #(t' * (s' * t').Ã) := by
  set H := C.Ã
  set H' := (s' * t').Ã
  set C' := C ∪ s' * t'
  zify at d c g
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← f]
      linarith [d, c]
    _ = #H - #(s' * t') - #H' := by
      rw [Ó e, eu]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [g]
lemma dN (d : s ⊆ t) (c : ¬a • s.Ã ⊆ t) :
    É s (a • s.Ã) := by
  suffices É (a • s.Ã) (s * s.Ã) by
    simpa [î, disjoint_comm, cg]
  apply ea
  simp_all;grind
lemma ep {a : α} (b : α) {s t C : Ψ α} (l : a ∈ s)
    (h : É t (a • C.Ã))
    (f : (s ∩ a • C.Ã * (t ∩ b • C.Ã)).Ã ⊆ C.Ã) :
    (#C.Ã : ℤ) -
        #(s ∩ a • C.Ã * (s ∩ a • C.Ã * (t ∩ b • C.Ã)).Ã) ≤
      #((s ∪ t) * C.Ã) -
        #((s ∪ t) * (s ∩ a • C.Ã * (t ∩ b • C.Ã)).Ã) := by
  obtain rfl | z := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.Ã : ℤ) -
          #(s ∩ a • C.Ã * (s ∩ a • C.Ã * (t ∩ b • C.Ã)).Ã) =
        #(a • C.Ã \
            (s ∩ a • C.Ã * (s ∩ a • C.Ã * (t ∩ b • C.Ã)).Ã)) := by
      rw [ql
          (qH (qh f)
            (qH (mul_subset_mul_right ŋ) _)),
        qs, cv]
      · apply le_trans (Å (qh f))
        apply
          le_trans (Å inter_mul_subset)
            (le_of_le_of_eq (Å ŋ) _)
        rw [smul_mul_assoc, ł, qs]
      · simp [smul_mul_assoc, ł, Subset.rfl]
    _ ≤ #((s ∪ t) * C.Ã) -
          #((s ∪ t) * (s ∩ a • C.Ã * (t ∩ b • C.Ã)).Ã) := by
      rw [← cv (Å (qh f)),
        ← ql (qh f)]
      norm_cast
      gcongr #?_
      refine λ x hx ↦ ŵ.2 ⟨?_, ?_⟩
      · apply qr (qk t l) (ŵ.1 hx).1
      have i := (ŵ.1 hx).2
      contrapose i
      obtain ⟨y, g, d, m, e⟩ := mem_mul.1 i
      obtain ⟨c, n, j⟩ := qt.1 (ŵ.1 hx).1
      rw [← j, ← eq_mul_inv_iff_mul_eq] at e
      let k : y ∈ a • C.Ã := by
        rw [e, smul_mul_assoc, smul_mem_smul_finset_iff, ← ł]
        apply mul_mem_mul n ((ø z).2 (inv_smul_eq_iff.2 _))
        exact Eq.symm ((ø z).1 (f m))
      replace g : y ∈ s := by
        apply or_iff_not_imp_right.1 (ĥ.1 g)
        contrapose h
        exact not_disjoint_iff.2 ⟨y, h, k⟩
      rw [eq_mul_inv_iff_mul_eq, j] at e
      rw [← e]
      exact mul_mem_mul (b1.2 ⟨g, k⟩) m
lemma eX {a} {s t C : Ψ α} (j : a ∈ s)
    (f : (s ∩ a • C.Ã * (t ∩ a • C.Ã)).Ã ⊆ C.Ã) :
    (#C.Ã : ℤ) -
          #(s ∩ a • C.Ã * (s ∩ a • C.Ã * (t ∩ a • C.Ã)).Ã) -
        #(t ∩ a • C.Ã * (s ∩ a • C.Ã * (t ∩ a • C.Ã)).Ã) ≤
      #((s ∪ t) * C.Ã) -
        #((s ∪ t) * (s ∩ a • C.Ã * (t ∩ a • C.Ã)).Ã) := by
  obtain rfl | z := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.Ã : ℤ) -
            #(s ∩ a • C.Ã * (s ∩ a • C.Ã * (t ∩ a • C.Ã)).Ã) -
          #(t ∩ a • C.Ã * (s ∩ a • C.Ã * (t ∩ a • C.Ã)).Ã) ≤
        #(a • C.Ã \
            ((s ∩ a • C.Ã ∪ t ∩ a • C.Ã) *
              (s ∩ a • C.Ã * (t ∩ a • C.Ã)).Ã)) := by
      rw [ql, cv (Å _), qs]
      · grw [union_mul, le_sub_iff_add_le, qn]
        norm_num
      all_goals
        apply qH (qh f)
        rw [← qv]
        refine qH (mul_subset_mul_right ŋ) ?_
        simp [smul_mul_assoc, ł, Subset.rfl]
    _ ≤ #((s ∪ t) * C.Ã) -
          #((s ∪ t) * (s ∩ a • C.Ã * (t ∩ a • C.Ã)).Ã) := by
      rw [← cv (Å (qh f)),
        ← ql (qh f)]
      norm_cast
      apply Å
      refine λ x hx ↦ ŵ.2 ⟨?_, ?_⟩
      · apply qr (qk t j) (ŵ.1 hx).1
      have g := (ŵ.1 hx).2
      contrapose g
      rw [← qv]
      obtain ⟨y, h, d, l, e⟩ := mem_mul.1 g
      let ⟨c, m, i⟩ := qt.1 (ŵ.1 hx).1
      rw [← i, ← eq_mul_inv_iff_mul_eq] at e
      let k : y ∈ a • C.Ã := by
        rw [e, smul_mul_assoc, smul_mem_smul_finset_iff, ← ł]
        apply mul_mem_mul m ((ø z).2 (inv_smul_eq_iff.2 _))
        exact Eq.symm ((ø z).1 (f l))
      rw [eq_mul_inv_iff_mul_eq, i] at e
      rw [← e]
      exact mul_mem_mul (b1.2 ⟨h, k⟩) l
lemma dE (f : ř C) (e : s' ⊆ s) (g : t' ⊆ t)
    (d : C ⊆ s * t) (c : É C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← ql (qi e g), kk]
        exact f.mono (subset_sdiff.2 ⟨d, c⟩)) <|
    Å e
variable (s t)
lemma jO :
    #(s * (s * t).Ã) + #(t * (s * t).Ã)
      ≤ #(s * t) + #(s * t).Ã := by
  set n : ℕ := #(s * t) + #s with δ
  clear_value n
  induction n using cw generalizing α with | h n ih =>
  subst δ
  obtain rfl | i := s.eq_empty_or_nonempty
  · simp
  obtain rfl | j := t.eq_empty_or_nonempty
  · simp
  obtain B | B := ne_or_eq (s * t).Ã 1
  · have g :
      ((ů (↑) (s * t)) : Ψ (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        (ů (↑) s) * (ů (↑) t) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(s * t).Ã *
          (#((ů (↑) s) : Ψ (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #((ů (↑) t) : Ψ (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
      rw [mul_tsub, am, mul_add, tsub_le_iff_left, q0,
        q0] at hineq
      convert! hineq using 1
      exact Ħ _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (ed s t).symm
    have := ih _ ?_ ((ů (↑) s) : Ψ (α ⧸ stabilizer α (↑(s * t) : Set α))) (ů (↑) t) rfl
    · classical
      simpa [← g, iv (i.mul j), am,
        tsub_le_iff_right, card_one] using this
    rw [← g, ed]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((i.mul j).image _).card_pos <|
          Finset.one_lt_card.2 ((i.mul j).q2.2 B))
        card_image_le
  simp [B, am, card_one] at ih ⊢
  replace ih := λ s' y h ↦ @ih _ h α _ _ s' y rfl
  obtain ⟨a, rfl⟩ | ⟨a, z, b, Ê, ψ⟩ := i.exists_eq_singleton_or_nontrivial
  · rw [bH, card_singleton_mul, Ħ]
  have : b / a ∉ t.Ã := by
    refine λ h ↦ ψ (Eq.symm (eq_of_div_eq_one ?_))
    replace h := iY i h
    rw [B, mem_one] at h
    exact h
  simp [ø' j, Ň, Classical.not_forall, exists_prop] at this
  obtain ⟨c, γ, q⟩ := this
  set y := (a / c) • t with w
  clear_value y
  rw [← inv_smul_eq_iff] at w
  subst w
  rename' y => t
  rw [mem_inv_smul_finset_iff, Ň, div_mul_cancel] at γ
  rw [div_mul_comm, mem_inv_smul_finset_iff, Ň, ← ĉ, div_mul_div_cancel',
    div_self', cO] at q
  rw [smul_finset_nonempty] at j
  simp [mul_smul_comm, iT, qs] at *
  have o : (ř (s ∩ t)) := ⟨_, b1.2 ⟨z, γ⟩⟩
  have x : s ∩ t ⊂ s :=
    ⟨qg, qA.2 ⟨_, Ê, λ h => q <| ŋ h⟩⟩
  clear! a b
  set A : Set (Ψ α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.Ã) ≤ #C + #C.Ã}
  have e : A.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (Å <|
      subset_mul_left _ <| Ł.2 <| o.mul <| i.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (Å inter_mul_union_subset) (card_lt_card x)
  let C := argminOn (λ C : Ψ α ↦ #C.Ã) _ e
  set H := C.Ã with l
  obtain ⟨d, f⟩ : C ∈ A := argminOn_mem _ _ _
  have p (D : Ψ α) (hDH : D.Ã ⊂ H) : D ∉ A := λ hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (λ D : Ψ α => #D.Ã) _ hD
  clear_value C
  clear e
  obtain rfl | Λ := C.eq_empty_or_nonempty
  · simp [o.ne_empty] at f
  obtain K | K := eq_singleton_or_nontrivial (Ł.2 Λ)
  · simp [K, bH, card_mul_singleton, card_inter_add_card_union] at f
    grw [f, d]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [iF (i.mul j), B, ← coe_subset, coe_one]
    exact K.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, z, b, Ê, rfl⟩, ψ⟩ := this
  set R := s ∩ a • H with Ρ
  set σ := s ∩ b • H with Φ
  set M := t ∩ b • H with Ν
  set τ := t ∩ a • H with À
  have υ : R ⊆ s := qg
  have Η : σ ⊆ s := qg
  have Γ : M ⊆ t := qg
  have Ι : τ ⊆ t := qg
  have Δ : a ∈ R := b1.2 ⟨z, qt.2 ⟨1, Ł.2 Λ, am _⟩⟩
  have Μ : b ∈ M := b1.2 ⟨Ê, qt.2 ⟨1, Ł.2 Λ, am _⟩⟩
  have V : R.Nonempty := ⟨_, Δ⟩
  have W : M.Nonempty := ⟨_, Μ⟩
  set Ì := C ∪ R * M
  set Í := C ∪ σ * τ
  set Æ := (R * M).Ã with Ë
  set Ä := (σ * τ).Ã
  have Ζ : Ì ⊆ s * t := ĭ d (qi υ Γ)
  have Ε : Í ⊆ s * t := ĭ d (qi Η Ι)
  have Β : R * M ⊆ (a * b) • H := by
    rw [l, ← ł C, ← qG]
    apply qi ŋ ŋ
  have ω : σ * τ ⊆ (a * b) • H := by
    rw [l, ← ł C, ← qG, î σ τ]
    apply qi ŋ ŋ
  have ι := disjoint_of_subset_right Β (dN d ψ)
  have θ := disjoint_of_subset_right ω (dN d ψ)
  have Θ : #(R * M) + #R < #(s * t) + #s :=
    dE Λ υ Γ d ι
  have Κ : #(σ * τ) + #σ < #(s * t) + #s :=
    dE Λ Η Ι d θ
  have ξ : Ì.Ã = Æ := e5 V W ψ ι
  have L : Æ ⊂ H := bN V W ψ
  have η :=
    d9 (ih _ _ Θ) f
      (not_le.1 λ h ↦ p _ (ξ.trans_ssubset L) ⟨Ζ, h⟩) ξ ι
  obtain À | μ := τ.eq_empty_or_nonempty
  · have ο :=
      ep b (υ Δ) (disjoint_iff_inter_eq_empty.2 À) L.subset
    linarith [η, ο, cJ #(M * (R * M).Ã)]
  obtain Φ | U := σ.eq_empty_or_nonempty
  · have ζ :
      (#C.Ã : ℤ) - #(M * (R * M).Ã) ≤
        #((s ∪ t) * C.Ã) - #((s ∪ t) * (R * M).Ã) := by
      simpa [union_comm, î R M] using
        ep a (Γ Μ) (disjoint_iff_inter_eq_empty.2 Φ)
          (by rw [î]; exact L.subset)
    linarith [η, ζ, cJ #(R * (R * M).Ã)]
  have ν : Í.Ã = Ä := e5 U μ (by rwa [î]) θ
  have Α : Ä ⊂ H := bN U μ (by rwa [î])
  have Τ :=
    d9 (ih _ _ Κ) f
      (not_le.1 λ h ↦ p _ (ν.trans_ssubset Α) ⟨Ε, h⟩) ν θ
  obtain χ | χ := eq_or_ne (a • H) (b • H)
  · rw [Ë, Ρ, Ν, ← χ, l] at L
    refine η.not_ge ?_
    simp [Ρ, Ν, ← χ, eX (υ Δ) L.subset, H]
  set S := a • H \ (R ∪ τ) with hS
  set T := b • H \ (σ ∪ M) with ε
  have β : É S T :=
    (C.bZ (ct _) (ct _)
          χ).mono
      sdiff_le sdiff_le
  have r : S ⊆ a • H \ (s ∪ t) := by
    simp [hS, Ρ, À, ← qv, sdiff_inter_self_right, Subset.rfl]
  have u : T ⊆ b • H \ (s ∪ t) := by
    simp [ε, Φ, Ν, ← qv, sdiff_inter_self_right, Subset.rfl]
  have v : É (S ∪ T) (s ∪ t) := (subset_sdiff.1 r).2.sup_left (subset_sdiff.1 u).2
  have k : s * t ∉ A := by
    apply p (s * t)
    rw [B]
    refine (Λ.q2.1 K).symm.ssubset_of_subset ?_
    simp [one_subset, Ł, Λ]
  simp [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, B, am, card_one,
    A] at k
  zify at k
  have m : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← Ó β, ← Ó v, ← am (s ∪ t)]
    refine Å
      (ĭ (ĭ ?_ ?_) <| qh <| one_subset.2 (Ł.2 Λ))
    · exact (ň r (sdiff_subset.trans <| qr <| qk _ z))
    · exact (ň u (sdiff_subset.trans <| qr <| qj _ Ê))
  have ρ : Æ.Nonempty := (V.mul W).Ã
  have κ : Ä.Nonempty := (U.mul μ).Ã
  have Â : (#R : ℤ) + #M + #Æ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (k5 ((sub_nonneg_of_le <| Nat.cast_le.2 <| Å <|
      qh L.subset).trans_lt η) <| dvd_sub
        (dvd_sub (cT (V.mul W) L.subset).natCast
          (br _ _).natCast) <|
        (br _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact qm ρ
  have Á : (#σ : ℤ) + #τ + #Ä ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (k5 ((sub_nonneg_of_le <| Nat.cast_le.2 <| Å <|
      qh Α.subset).trans_lt Τ) <| dvd_sub
        (dvd_sub (cT (U.mul μ) Α.subset).natCast
          (br _ _).natCast) <|
        (br _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| qm κ) <|
      Nat.cast_le.2 <| qm κ) _
  have Ξ : (#S : ℤ) + #T + #R + #M - #Æ < #H :=
    calc
      (#S : ℤ) + #T + #R + #M - #Æ
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(R * M) := by
        have È :=
          (add_le_add (qm ρ) <| qm ρ).trans
            (ih _ _ Θ)
        zify at È
        linarith [k, È]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(R * M) ≤ #(s * t) by linarith [this, m]
        · norm_cast
          simpa only [← Ó ι] using Å Ζ
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← eu, Int.ofNat_le, Ħ _ #C,
          Ħ _ #(s ∩ t)] using f
  have Υ : (#S : ℤ) + #T + #σ + #τ - #Ä < #H :=
    calc
      (#S : ℤ) + #T + #σ + #τ - #Ä
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(σ * τ) := by
        have Ç :=
          (add_le_add (qm κ) <| qm κ).trans
            (ih _ _ Κ)
        zify at k Ç
        linarith [Ç]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(σ * τ) ≤ #(s * t) by linarith [this, m]
        · norm_cast
          simpa only [← Ó θ] using Å Ε
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← eu, Int.ofNat_le, Ħ _ #C,
          Ħ _ #(s ∩ t)] using f
  have Ο : #H ≤ #S + (#R + #τ) := by
    grw [← qs a H, card_le_card_sdiff_add_card, qn]
  have Χ : #H ≤ #T + (#σ + #M) := by
    grw [← qs b H, card_le_card_sdiff_add_card, qn]
  linarith [Â, Á, Ξ, Υ, Ο, Χ]
variable {G : Type*} [qK G] [ķ G]
def å (s : Ψ G) : Ψ G :=
  @Ã (Multiplicative G) _ _ s
lemma b7 {s : Ψ G} {x} (c : ř s) :
    x ∈ s.å ↔ x +ᵥ s = s :=
  @ø (Multiplicative G) _ _ s x c
lemma e9 (s t : Ψ G) :
    #(s + (s + t).å) + #(t + (s + t).å) ≤
      #(s + t) + #((s + t).å) :=
  @jO (Multiplicative G) _ _ s t
open scoped Pointwise
lemma cn {G} [qK G] [ķ G]
    {s : Ψ G} (a : ř s) :
    (s.å : Set G) = AddAction.stabilizer G (s : Set G) := by
  ext x
  change x ∈ s.å ↔ x +ᵥ (s : Set G) = (s : Set G)
  rw [b7 a]
  exact ⟨λ h ↦ by simpa using Ø (λ t : Ψ G ↦ (t : Set G)) h,
    λ h ↦ Finset.coe_injective (by simpa using h)⟩
lemma Nonempty.q1 {G : Type*} [qK G] [ķ G]
    {s : Ψ G} (a : ř s) : 0 ∈ s.å := by
  rw [b7 a]
  exact zero_vadd _ _
@[simp] lemma ch {G : Type*} [qK G] [ķ G] (s : Ψ G) :
    s + s.å = s := @aq (Multiplicative G) _ _ s
end Finset
open Finset Nat
open scoped Pointwise
namespace a2
def Ú (S : Ψ ℕ) (M : ℕ) : Ψ ℕ := À 0 M \ S
@[simp] lemma ŕ {S} {M x} :
    x ∈ Ú S M ↔ x ≤ M ∧ x ∉ S := by
  simp [Ú]
lemma Ņ {S} {M} (hS : S ⊆ À 0 M) :
    #(Ú S M) = M + 1 - #S := by
  rw [Ú, ql hS]
  simp
def Ý (S : Ψ ℕ) (a b : ℕ) : Ψ ℕ := À a b \ S
@[simp] lemma đ {S} {a b x} :
    x ∈ Ý S a b ↔ a ≤ x ∧ x ≤ b ∧ x ∉ S := by
  simp [Ý, ŵ, Ű]
  aesop
lemma c7 {S} {M a b}
    (_ha : a ≤ b) (e : b ≤ M) : Ý S a b ⊆ Ú S M := by
  intro x d
  simp_all;omega
lemma b5 {S} {M a b}
    (c : a ≤ b) (d : b ≤ M) :
    #(Ý S a b) ≤ #(Ú S M) :=
  Å (c7 c d)
lemma cW {S} {a b} :
    #(Ý S a b) ≤ b + 1 - a := by
  exact (Å sdiff_subset).trans_eq (by simp)
lemma Ż {S} {M a b c d}
    (l : a ≤ b) (i : c ≤ d) (m : b ≤ M) (k : d ≤ M) :
    #(Ý S a b) + #(Ý S c d) ≤
      #(Ú S M) + #(Ý S (max a c) (min b d)) := by
  let X := Ý S a b
  let Y := Ý S c d
  let j : X ∪ Y ⊆ Ú S M := by
    exact ĭ (c7 l m)
      (c7 i k)
  let e : X ∩ Y ⊆ Ý S (max a c) (min b d) := by
    intro x o
    let n := đ.1 (mem_of_mem_inter_left o)
    let p := đ.1 (qC o)
    exact đ.2 ⟨by omega, by omega, n.2.2⟩
  let f := Å j
  let g := Å e
  grind
def Ř (A B : Ψ ℕ) (M N : ℕ) : Ψ ℕ :=
  À 0 (M + N) \ (A + B)
def ģ (A B : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  Ů (λ x ↦ x ∉ A + B) (Ú B N)
def Ğ (A B : Ψ ℕ) (M N : ℕ) : Ψ ℕ :=
  Ů (λ x ↦ x + M ∉ A + B) (Ú B N)
def İ (A B : Ψ ℕ) (M N : ℕ) : Ψ ℕ :=
  ģ A B N ∪ Ğ A B M N
def Ŕ (A B : Ψ ℕ) (M N : ℕ) : Ψ ℕ :=
  Ú B N \ İ A B M N
@[simp] lemma Ĭ {A B} {N x} :
    x ∈ ģ A B N ↔ x ≤ N ∧ x ∉ B ∧ x ∉ A + B := by
  simp [ģ, Ŋ, ŕ]
  aesop
@[simp] lemma ğ {A B} {M N x} :
    x ∈ Ğ A B M N ↔
      x ≤ N ∧ x ∉ B ∧ x + M ∉ A + B := by
  simp [Ğ, Ŋ, ŕ]
  aesop
@[simp] lemma bg {A B} {M N x} :
    x ∈ İ A B M N ↔
      x ∈ ģ A B N ∨ x ∈ Ğ A B M N := by
  simp [İ]
@[simp] lemma gn {A B} {M N x} :
    x ∈ Ŕ A B M N ↔
      x ≤ N ∧ x ∉ B ∧ x ∉ İ A B M N := by
  simp [Ŕ, ŵ, ŕ]
  aesop
lemma b4 {A B} {M N x : ℕ}
    (_hA : A ⊆ À 0 M) (_hB : B ⊆ À 0 N) (_hxN : x ≤ N)
    (r : x ∉ A + B) :
    x + 1 ≤ #(Ý A 0 x) + #(Ý B 0 x) := by
  let U := À 0 x
  let X := Ů (λ b ↦ x - b ∉ A) U
  let Y := Ý B 0 x
  let g : U ⊆ X ∪ Y := by
    intro b j
    let f := Ű.1 j
    by_cases l : x - b ∈ A
    · let p : b ∉ B := by
        intro i
        apply r
        rw [← (û f.2)]
        exact ç l i
      exact qj _ (đ.2 ⟨by omega, f.2, p⟩)
    · grind
  let t : (ů (λ b ↦ x - b) X) ⊆ Ý A 0 x := by
    intro a l
    simp [ű] at l
    obtain ⟨b, j, rfl⟩ := l
    have f := Ŋ.1 j
    exact đ.2 ⟨by omega, aL _ _, f.2⟩
  have k : ă (λ b : ℕ ↦ x - b) X := by
    intro b j c q o
    let s := Ű.1 (Ŋ.1 j).1
    let u := Ű.1 (Ŋ.1 q).1
    change x - b = x - c at o
    omega
  let m : #X ≤ #(Ý A 0 x) := by
    rw [← Ŝ.2 k]
    exact Å t
  let e := Å g
  let d := qn X Y
  let h : #U = x + 1 := by simp [U]
  rw [h] at e
  grind
lemma b6 {A B} {M N z}
    (y : N ≤ M) (u : M ≤ z) (s : z ≤ M + N)
    (α : z ∉ A + B) :
    M + N - z + 1 ≤
      #(Ý A (z - N) M) + #(Ý B (z - M) N) := by
  let U := À (z - M) N
  let X := Ů (λ b ↦ z - b ∉ A) U
  let Y := Ý B (z - M) N
  let g : U ⊆ X ∪ Y := by
    intro b j
    let f := Ű.1 j
    by_cases m : z - b ∈ A
    · let q : b ∉ B := by
        intro i
        apply α
        let l : b ≤ z := by omega
        let p:= û l
        rw [← p]
        exact ç m i
      exact qj _ (đ.2 ⟨f.1, f.2, q⟩)
    · grind
  let x : (ů (λ b ↦ z - b) X) ⊆ Ý A (z - N) M := by
    intro a m
    simp [ű] at m
    obtain ⟨b, j, rfl⟩ := m
    have f := Ŋ.1 j
    have o := Ű.1 f.1
    exact đ.2 ⟨by omega, by omega, f.2⟩
  let k : ă (λ b : ℕ ↦ z - b) X := by
    intro b j c t r
    let o := Ű.1 (Ŋ.1 j).1
    let v := Ű.1 (Ŋ.1 t).1
    change z - b = z - c at r
    omega
  let n : #X ≤ #(Ý A (z - N) M) := by
    rw [← Ŝ.2 k]
    exact Å x
  let e := Å g
  let d := qn X Y
  let h : #U = M + N - z + 1 := by
    simp [U, card_Icc]
    omega
  rw [h] at e
  grind
lemma bV {A B} {M N}
    (δ : N ≤ M) (_hA : A ⊆ À 0 M) (z : B ⊆ À 0 N)
    (w : #(Ú A M) + 1 ≤ #B) :
    À N M ⊆ A + B := by
  intro x β
  let i := Ű.1 β
  by_contra hxsum
  let U := À 0 N
  let X := Ů (λ b ↦ x - b ∉ A) U
  let Y := Ú B N
  let f : U ⊆ X ∪ Y := by
    intro b k
    let g := Ű.1 k
    by_cases n : x - b ∈ A
    · let v : b ∉ B := by
        intro j
        apply hxsum
        let o:= g.2.trans i.1
        rw [← (û o)]
        exact ç n j
      exact qj _ (ŕ.2 ⟨g.2, v⟩)
    · grind
  let γ : (ů (λ b ↦ x - b) X) ⊆ Ú A M := by
    intro a n
    simp [ű] at n
    obtain ⟨b, k, rfl⟩ := n
    have g := Ŋ.1 k
    exact ŕ.2 ⟨by omega, g.2⟩
  have m : ă (λ b : ℕ ↦ x - b) X := by
    intro b k c α y
    change x - b = x - c at y
    let o:= (Ű.1 (Ŋ.1 k).1).2.trans i.1
    let ζ:= (Ű.1 (Ŋ.1 α).1).2.trans i.1
    omega
  let q : #X ≤ #(Ú A M) := by
    rw [← Ŝ.2 m]
    exact Å γ
  let e := Å f
  let d := qn X Y
  let h : #U = N + 1 := by simp [U]
  let l : N + 1 ≤ #X + #(Ú B N) := by grind
  let ε := Ņ z
  let p : #B ≤ N + 1 := by
    simpa using Å z
  omega
lemma cU {A B} {M N}
    (z : N ≤ M) (t : A ⊆ À 0 M) (s : B ⊆ À 0 N)
    (v : #(Ú A M) + 2 ≤ #B) :
    É (ģ A B N) (Ğ A B M N) := by
  rw [Ë]
  intro x r w
  let e := Ĭ.1 r
  let δ := b4 t s e.1 e.2.2
  let ε := b6 z (by omega) (by omega) (ğ.1 w).2.2
  let β : N - x + 1 ≤
      #(Ý A (x + M - N) M) + #(Ý B x N) := by
    grind
  let h := Ż
    (S := A) (M := M) (a := 0) (b := x) (c := x + M - N) (d := M)
    (by omega) (by omega) (by omega) (by omega)
  let j := Ż
    (S := B) (M := N) (a := 0) (b := x) (c := x) (d := N)
    (by omega) (by omega) (by omega) (by omega)
  let p : #(Ý A (max 0 (x + M - N)) (min x M)) ≤ 1 := by
    let f : Ý A (max 0 (x + M - N)) (min x M) ⊆ {x} := by
      intro y u
      let g := đ.1 u
      simp [al]
      omega
    exact (Å f).trans_eq (by simp)
  let q : #(Ý B (max 0 x) (min x N)) ≤ 1 := by
    let f : Ý B (max 0 x) (min x N) ⊆ {x} := by
      intro y u
      let g := đ.1 u
      simp [max_eq_right (í x), min_eq_left e.1] at g
      simp [al]
      omega
    exact (Å f).trans_eq (by simp)
  let α := Ņ t
  let γ := Ņ s
  let n : #A ≤ M + 1 := by simpa using Å t
  let l : #B ≤ N + 1 := by simpa using Å s
  omega
@[simp] lemma aJ {A B} {M N z} :
    z ∈ Ř A B M N ↔ z ≤ M + N ∧ z ∉ A + B := by
  simp [Ř]
def Ĵ (M N z : ℕ) : ℕ :=
  if z < N then z else z - M
lemma dO {A B} {M N}
    (d : A ⊆ À 0 M) (g : B ⊆ À 0 N) :
    A + B ⊆ À 0 (M + N) := by
  intro z c
  simp [Ą] at c
  grind
lemma gE {A B} {M N}
    (a : A ⊆ À 0 M) (b : B ⊆ À 0 N) :
    #(Ř A B M N) = M + N + 1 - #(A + B) := by
  rw [Ř, ql (dO a b)]
  simp
lemma jP {A B} {M N}
    (n : N ≤ M) (r : A ⊆ À 0 M) (q : B ⊆ À 0 N)
    (m : 0 ∈ A) (k : M ∈ A)
    (l : #(Ú A M) + 2 ≤ #B) :
    (ů (Ĵ M N) (Ř A B M N)) =
      İ A B M N := by
  let o := bV n r q (by omega)
  ext x
  constructor
  · intro g
    simp only [ű] at g
    obtain ⟨z, t, rfl⟩ := g
    have c := aJ.1 t
    by_cases b : z < N
    · have a : z ∉ B := by
        intro a
        apply c.2
        simpa using ç m a
      apply bg.2
      left
      simpa only [Ĵ, bJ b] using
        (Ĭ.2 ⟨by omega, a, c.2⟩)
    · let p : M < z := by
        grind
      let d : z - M ≤ N := by omega
      let a : z - M ∉ B := by
        intro a
        apply c.2
        let j : M + (z - M) = z := by omega
        rw [← j]
        exact ç k a
      apply bg.2
      right
      simp only [Ĵ, aZ b]
      let s : z - M + M = z := û (by omega)
      exact ğ.2 ⟨d, a, by simpa [s] using c.2⟩
  · intro g
    rcases bg.1 g with h | C
    · let e := Ĭ.1 h
      let i : x < N := by grind
      apply ű.2
      refine ⟨x, aJ.2 ⟨by omega, e.2.2⟩, ?_⟩
      simp [Ĵ, i]
    · let f := ğ.1 C
      let z := x + M
      let b : ¬ z < N := by omega
      apply ű.2
      refine ⟨z, aJ.2 ⟨by omega, f.2.2⟩, ?_⟩
      simp [Ĵ, z, b]
lemma k2 {A B} {M N}
    (r : N ≤ M) (v : A ⊆ À 0 M) (u : B ⊆ À 0 N)
    (p : 0 ∈ A) (n : M ∈ A)
    (k : #(Ú A M) + 2 ≤ #B) :
    ă (Ĵ M N) (Ř A B M N) := by
  let i := bV r v u (by omega)
  let f := cU r v u k
  intro z γ w β g
  let d := aJ.1 γ
  let c := aJ.1 β
  by_cases h : z < N
  · let b : z ∉ B := by
      intro b
      exact d.2 (by simpa using ç p b)
    let s : z ∈ ģ A B N :=
      Ĭ.2 ⟨by omega, b, d.2⟩
    by_cases e : w < N
    · simpa [Ĵ, h, e] using g
    · let α : M < w := by
        by_contra hnot
        exact c.2 (i (Ű.2 ⟨by omega, by omega⟩))
      let j : w - M ∉ B := by
        intro q
        apply c.2
        let l : M + (w - M) = w := by omega
        rw [← l]
        exact ç n q
      let o : w - M ∈ Ğ A B M N :=
        ğ.2 ⟨by omega, j, by
          let l : w - M + M = w := û (by omega)
          simpa [l] using c.2⟩
      let a : z = w - M := by simpa [Ĵ, h, e] using g
      rw [← a] at o
      exact (Ë.1 f s o).elim
  · let y : M < z := by
      by_contra hnot
      exact d.2 (i (Ű.2 ⟨by omega, by omega⟩))
    by_cases e : w < N
    · let j : w ∉ B := by
        intro q
        exact c.2 (by simpa using ç p q)
      let t : w ∈ ģ A B N :=
        Ĭ.2 ⟨by omega, j, c.2⟩
      let b : z - M ∉ B := by
        intro q
        apply d.2
        let l : M + (z - M) = z := by omega
        rw [← l]
        exact ç n q
      let m : z - M ∈ Ğ A B M N :=
        ğ.2 ⟨by omega, b, by
          let l : z - M + M = z := û (by omega)
          simpa [l] using d.2⟩
      let a : z - M = w := by simpa [Ĵ, h, e] using g
      rw [a] at m
      exact (Ë.1 f t m).elim
    · let x : z - M = w - M := by simpa [Ĵ, h, e] using g
      omega
lemma fv {A B} {M N}
    (b : N ≤ M) (e : A ⊆ À 0 M) (f : B ⊆ À 0 N)
    (c : 0 ∈ A) (d : M ∈ A)
    (a : #(Ú A M) + 2 ≤ #B) :
    #(İ A B M N) = #(Ř A B M N) := by
  rw [← jP b e f c d a,
    Ŝ.2 (k2 b e f c d a)]
lemma jc (A B) (M N) :
    İ A B M N ⊆ Ú B N := by
  intro x b
  simp_all;grind
lemma jh (A B) (M N) :
    #(İ A B M N) + #(Ŕ A B M N) =
      #(Ú B N) := by
  rw [Ħ]
  simpa [Ŕ] using card_sdiff_add_card_eq_card (jc A B M N)
lemma gC {L R : Ψ ℕ}
    (e : ∃ x ∈ L, ∃ y ∈ R, y < x) :
    ∃ x ∈ L, ∃ y ∈ R, y < x ∧
      ∀ z, y < z → z < x → z ∉ L ∪ R := by
  let P : ℕ → Prop := λ d ↦ ∃ x ∈ L, ∃ y ∈ R, y < x ∧ x - y = d
  let g : ∃ d, P d := by tauto
  let d := Nat.find g
  let ⟨x, f, y, h, b, c⟩ := k6 g
  refine ⟨x, f, y, h, b, ?_⟩
  intro z j i l
  rcases ĥ.1 l with k | q
  · let a : d ≤ z - y := Nat.find_min' g ⟨z, k, y, h, j, rfl⟩
    dsimp [d] at c a
    omega
  · let a : d ≤ x - z := Nat.find_min' g ⟨x, f, z, q, i, rfl⟩
    dsimp [d] at c a
    omega
lemma iX {A B : Ψ ℕ} {M N r : ℕ}
    (t : N ≤ M) (p : A ⊆ À 0 M) (o : B ⊆ À 0 N)
    (υ : 0 ∈ A) (ρ : M ∈ A)
    (h : #(Ú A M) + 2 ≤ #B)
    (v : #(A + B) + 1 = #A + #B + r)
    (R : r + 3 ≤ #B) :
    ∀ x ∈ ģ A B N, ∀ y ∈ Ğ A B M N, x < y := by
  let u := cU t p o h
  let e := dO p o
  let m : #(A + B) ≤ M + N + 1 := by
    simpa using Å e
  let μ : #A ≤ M + 1 := by simpa using Å p
  let ι : #B ≤ N + 1 := by simpa using Å o
  let G := Ņ p
  let K := Ņ o
  let H := gE p o
  let β := fv t p o υ ρ h
  let n := jh A B M N
  let κ : #(Ú A M) + #A = M + 1 := by omega
  let ν : #(Ú B N) + #B = N + 1 := by omega
  let ξ : #(Ř A B M N) + #(A + B) = M + N + 1 := by omega
  let q : #(Ŕ A B M N) + #(Ú A M) = r := by omega
  intro x i y j
  by_contra hxy
  let w : y < x := by
    let F : x ≠ y := by
      intro O
      subst y
      exact Ë.1 u i j
    omega
  let γ : ∃ x ∈ ģ A B N, ∃ y ∈ Ğ A B M N, y < x :=
    ⟨x, i, y, j, w⟩
  let ⟨x, i, y, j, w, ε⟩ := gC γ
  let l := Ĭ.1 i
  let η := ğ.1 j
  let P := b4 p o l.1 l.2.2
  let J := b6 t (by omega) (by omega) η.2.2
  let Q : N - y + 1 ≤
      #(Ý A (y + M - N) M) + #(Ý B y N) := by
    grind
  let δ := Ż
    (S := A) (M := M) (a := 0) (b := x) (c := y + M - N) (d := M)
    (by omega) (by omega) (by omega) (by omega)
  let θ := Ż
    (S := B) (M := N) (a := 0) (b := x) (c := y) (d := N)
    (by omega) (by omega) (by omega) (by omega)
  let ο :
      #(Ý B (max 0 y) (min x N)) ≤
        #(Ŕ A B M N) + 2 := by
    let α : Ý B (max 0 y) (min x N) ⊆
        Ŕ A B M N ∪ {y, x} := by
      intro z χ
      let ζ := đ.1 χ
      by_cases E : z = y
      · subst z
        exact qj _ (by simp)
      by_cases D : z = x
      · subst z
        exact qj _ (by simp)
      let ψ : y < z := by omega
      let s : z < x := by omega
      let f : z ∉ İ A B M N := by
        intro g
        exact ε z ψ s (by simpa [İ] using g)
      exact qk _ (gn.2 ⟨by omega, ζ.2.2, f⟩)
    let ω := Å α
    let L := qn (Ŕ A B M N) {y, x}
    let σ : #({y, x} : Ψ ℕ) ≤ 2 := by
      rw [Finset.card_pair (by omega)]
    omega
  by_cases C : x < y + M - N
  · let k :
        #(Ý A (max 0 (y + M - N)) (min x M)) = 0 := by
      apply qp.2
      apply qz.2
      intro z χ
      let ζ := đ.1 χ
      omega
    let τ : #(Ý B (max 0 y) (min x N)) ≤ x - y + 1 := by grind
    omega
  · let k :
        #(Ý A (max 0 (y + M - N)) (min x M)) ≤
          x - y + N - M + 1 := by
      let ω := cW (S := A)
        (a := max 0 (y + M - N)) (b := min x M)
      omega
    omega
lemma bm {A B} {M N lo c : ℕ}
    (p : N ≤ M) (t : A ⊆ À 0 M) (s : B ⊆ À 0 N)
    (m : 0 ∈ A) (h : M ∈ A)
    (d : #(Ú A M) + 1 ≤ #B)
    (v : c ≤ N + 1)
    (e : ∀ x ∈ ģ A B N, x < lo)
    (b : ∀ x ∈ Ğ A B M N, c ≤ x) :
    À lo (M + c - 1) ⊆ A + B := by
  let f := bV p t s d
  intro z w
  let j := Ű.1 w
  by_contra hzsum
  by_cases u : z < N
  · let i : z ∉ B := by
      intro o
      exact hzsum (by simpa using ç m o)
    let k : z ∈ ģ A B N :=
      Ĭ.2 ⟨by omega, i, hzsum⟩
    exact (not_lt_of_ge j.1) (e z k)
  · let r : M < z := by
      by_contra hnot
      exact hzsum (f (Ű.2 ⟨by omega, by omega⟩))
    let x := z - M
    let g : x ≤ N := by omega
    let l : x ∉ B := by
      intro o
      apply hzsum
      let a : M + x = z := by omega
      rw [← a]
      exact ç h o
    let n : x ∈ Ğ A B M N := by
      apply ğ.2
      refine ⟨g, l, ?_⟩
      let a : x + M = z := by omega
      simpa [a] using hzsum
    let q := b x n
    dsimp [x] at q
    omega
lemma fS {A B} {M N r : ℕ}
    (l : N ≤ M) (β : A ⊆ À 0 M) (q : B ⊆ À 0 N)
    (v : 0 ∈ A) (s : M ∈ A) (_hB0 : 0 ∈ B) (_hBN : N ∈ B)
    (χ : M + 3 ≤ #A + #B)
    (p : #(A + B) + 1 = #A + #B + r)
    (E : r + 3 ≤ #B) :
    ∃ lo, À lo (lo + (#A + #B - 2)) ⊆ A + B := by
  let ο : #A ≤ M + 1 := by simpa using Å β
  let ξ : #B ≤ N + 1 := by simpa using Å q
  let ω := Ņ β
  let θ : #(Ú A M) + 2 ≤ #B := by omega
  let L := ģ A B N
  let R := Ğ A B M N
  by_cases υ : ř L
  · let e := L.max' υ
    let γ : e ∈ L := L.max'_mem υ
    let ι : e ≤ N := (Ĭ.1 γ).1
    let u : ∀ x ∈ L, x < e + 1 := by
      intro x n
      exact Nat.lt_succ_of_le (L.le_max' x n)
    by_cases η : ř R
    · let c := R.min' η
      let o : c ∈ R := R.min'_mem η
      let τ : c ≤ N := (ğ.1 o).1
      let h : ∀ x ∈ R, c ≤ x := by
        intro x n
        exact R.min'_le x n
      let C : e < c := (iX l β q v s θ p E) e γ c o
      let ψ := b4 β q ι (Ĭ.1 γ).2.2
      let j := b6 l (by omega) (by omega)
        (ğ.1 o).2.2
      let D : N - c + 1 ≤
          #(Ý A (c + M - N) M) + #(Ý B c N) := by
        let ζ : M + N - (c + M) = N - c := by omega
        rw [ζ] at j
        let t : c + M - M = c := by omega
        rw [t] at j
        exact j
      let κ := Ż
        (S := A) (M := M) (a := 0) (b := e) (c := c + M - N) (d := M)
        (by omega) (by omega) (by omega) (by omega)
      let ν := Ż
        (S := B) (M := N) (a := 0) (b := e) (c := c) (d := N)
        (by omega) (by omega) (by omega) (by omega)
      let ρ :
          #(Ý A (max 0 (c + M - N)) (min e M)) = 0 := by
        apply qp.2
        apply qz.2
        intro z w
        let k := đ.1 w
        omega
      let σ : #(Ý B (max 0 c) (min e N)) = 0 := by
        apply qp.2
        apply qz.2
        intro z w
        let k := đ.1 w
        omega
      let μ := Ņ q
      let m : #(Ú B N) + #B = N + 1 := by omega
      let y : #A + #B - 1 ≤ M + c - (e + 1) := by omega
      let f := bm l β q v s (by omega) (by omega)
        (lo := e + 1) (c := c) (by simpa [L] using u) (by simpa [R] using h)
      refine ⟨e + 1, ?_⟩
      intro z w
      apply f
      let k := Ű.1 w
      exact Ű.2 ⟨k.1, by omega⟩
    · let g : R = ∅ := Ķ.1 η
      let F := b4 β q ι (Ĭ.1 γ).2.2
      let ε := b5 (S := A) (M := M)
        (a := 0) (b := e) (by omega) (by omega)
      let α := b5 (S := B) (M := N)
        (a := 0) (b := e) (by omega) (by omega)
      let μ := Ņ q
      let m : #(Ú B N) + #B = N + 1 := by omega
      let y : #A + #B - 1 ≤ M + (N + 1) - (e + 1) := by omega
      let f := bm l β q v s (by omega) (by omega)
        (lo := e + 1) (c := N + 1) (by simpa [L] using u)
        (by intro x n; simp [R, g] at n)
      refine ⟨e + 1, ?_⟩
      intro z w
      apply f
      let k := Ű.1 w
      exact Ű.2 ⟨k.1, by omega⟩
  · let i : L = ∅ := Ķ.1 υ
    by_cases η : ř R
    · let c := R.min' η
      let o : c ∈ R := R.min'_mem η
      let τ : c ≤ N := (ğ.1 o).1
      let h : ∀ x ∈ R, c ≤ x := by
        intro x n
        exact R.min'_le x n
      let j := b6 l (by omega) (by omega)
        (ğ.1 o).2.2
      let D : N - c + 1 ≤
          #(Ý A (c + M - N) M) + #(Ý B c N) := by
        let ζ : M + N - (c + M) = N - c := by omega
        rw [ζ] at j
        let t : c + M - M = c := by omega
        rw [t] at j
        exact j
      let ε := b5 (S := A) (M := M)
        (a := c + M - N) (b := M) (by omega) (by omega)
      let α := b5 (S := B) (M := N)
        (a := c) (b := N) (by omega) (by omega)
      let μ := Ņ q
      let m : #(Ú B N) + #B = N + 1 := by omega
      let y : #A + #B - 1 ≤ M + c := by omega
      let f := bm l β q v s (by omega) (by omega)
        (lo := 0) (c := c) (by intro x n; simp [L, i] at n)
        (by simpa [R] using h)
      refine ⟨0, ?_⟩
      intro z w
      apply f
      let k := Ű.1 w
      exact Ű.2 ⟨by omega, by omega⟩
    · let g : R = ∅ := Ķ.1 η
      let y : #A + #B - 1 ≤ M + (N + 1) := by omega
      let f := bm l β q v s (by omega) (by omega)
        (lo := 0) (c := N + 1) (by intro x n; simp [L, i] at n)
        (by intro x n; simp [R, g] at n)
      refine ⟨0, ?_⟩
      intro z w
      apply f
      let k := Ű.1 w
      exact Ű.2 ⟨by omega, by omega⟩
def Ù (S : Ψ ℕ) (v : ℕ) : Ψ (Á v) :=
  S.image λ x : ℕ ↦ (x : Á v)
def ū (S : Ψ ℕ) (v : ℕ) (c : Á v) : Ψ ℕ :=
  Ů (λ x ↦ (x : Á v) = c) S
@[simp] lemma ö {S} {v} {c} :
    c ∈ Ù S v ↔ ∃ x ∈ S, (x : Á v) = c := by
  simp [Ù]
@[simp] lemma bb {S} {v x} {c} :
    x ∈ ū S v c ↔ x ∈ S ∧ (x : Á v) = c := by
  simp [ū]
lemma cl {S} {v} {c}
    (b : c ∈ Ù S v) : (ř (ū S v c)) := by
  let ⟨x, d, a⟩ := ö.1 b
  exact ⟨x, bb.2 ⟨d, a⟩⟩
noncomputable def Ŭ (S : Ψ ℕ) (v : ℕ)
    (c : ↑(Ù S v)) : ℕ :=
  (ū S v c.1).min' (cl c.2)
lemma ee (S) (v) (c : ↑(Ù S v)) :
    Ŭ S v c ∈ S := by
  exact (bb.1 ((ū S v c.1).min'_mem (cl c.2))).1
lemma bo (S) (v) (c : ↑(Ù S v)) :
    ((Ŭ S v c : ℕ) : Á v) = c.1 := by
  exact (bb.1 ((ū S v c.1).min'_mem (cl c.2))).2
lemma fl {S} {v z} (c : ↑(Ù S v))
    (b : z ∈ S) (a : (z) = c.1) : Ŭ S v c ≤ z := by
  apply (ū S v c.1).min'_le z
  exact bb.2 ⟨b, a⟩
lemma fg (S) (v) :
    cy (Ŭ S v) := by
  intro c d a
  apply Subtype.ext
  rw [← bo S v c, ← bo S v d, a]
noncomputable def Ş (S : Ψ ℕ) (v : ℕ) : Ψ ℕ :=
  (Ù S v).attach.image (Ŭ S v)
lemma fe (S) (v) :
    #(Ş S v) = #(Ù S v) := by
  rw [Ş, eC _ (fg S v)]
  simp
lemma iK (S) (v) : Ş S v ⊆ S := by
  intro z a
  simp only [Ş, ű] at a
  obtain ⟨c, b, rfl⟩ := a
  exact ee S v c
lemma iH (A B) (v) :
    Ù (A + B) v = Ù A v + Ù B v := by
  ext c
  constructor
  · intro d
    obtain ⟨z, j, g⟩ := ö.1 d
    simp [Ą] at j
    obtain ⟨a, i, b, e, rfl⟩ := j
    apply Ą.2
    refine ⟨(a : Á v), ö.2 ⟨a, i, rfl⟩,
      (b : Á v), ö.2 ⟨b, e, rfl⟩, ?_⟩
    simpa using g
  · intro d
    simp only [Ą] at d
    obtain ⟨a, i, b, e, rfl⟩ := d
    obtain ⟨x, k, h⟩ := ö.1 i
    obtain ⟨y, l, f⟩ := ö.1 e
    apply ö.2
    refine ⟨x + y, ç k l, ?_⟩
    push_cast
    rw [h, f]
def Œ (A : Ψ ℕ) (v : ℕ) : Ψ ℕ := A.image λ a ↦ a + v
lemma db (A) (v) : #(Œ A v) = #A := by
  rw [Œ, eC]
  intro x y h
  grind
lemma dr {A B} {v} (b : v ∈ B) :
    Œ A v ⊆ A + B := by
  intro z c
  simp [Œ, ű] at c
  obtain ⟨a, d, rfl⟩ := c
  exact ç d b
lemma cR {A B} {u v : ℕ}
    (k : A ⊆ À 0 u) (_huv : u ≤ v) (o : 0 < v)
    (_hA0 : 0 ∈ A) (g : 0 ∈ B) :
    É (Ş (A + B) v) (Œ A v) := by
  rw [Ë]
  intro z f e
  simp [Œ, ű] at e
  obtain ⟨a, j, rfl⟩ := e
  simp only [Ş, ű] at f
  obtain ⟨c, n, b⟩ := f
  have d : c.1 = (a : Á v) := by
    rw [← bo (A + B) v c, b]
    simp
  let h : ↑(Ù (A + B) v) :=
    ⟨(a : Á v), ö.2 ⟨a, ç j g, rfl⟩⟩
  have m : c = h := by
    apply Subtype.ext
    exact d
  subst c
  have i :=
    fl h (ç j g) rfl
  dsimp [h] at b i
  omega
lemma fc {A B} {u v : ℕ}
    (f : A ⊆ À 0 u) (c : u ≤ v) (g : 0 < v) (d : 0 ∈ A)
    (e : 0 ∈ B) (b : v ∈ B) :
    #(Ù (A + B) v) + #A ≤ #(A + B) := by
  rw [← fe (A + B) v, ← db A v,
    ← Ó (cR f c g d e)]
  exact Å (ĭ (iK (A + B) v) (dr (A := A) b))
lemma er {v} :
    ă (λ x : ℕ ↦ (x : Á v)) (Đ 0 v) := by
  intro x e y f c
  let a := Ø eD c
  rw [cz (aw.1 e).2, cz (aw.1 f).2] at a
  exact a
lemma f2 {S} {u v : ℕ}
    (hS : S ⊆ À 0 u) (b : u < v) : #(Ù S v) = #S := by
  apply Ŝ.2
  apply (er (v := v)).mono
  intro x c
  grind
lemma fd {S} {v} (hS : S ⊆ À 0 v) :
    (dv S v) ⊆ Đ 0 v := by
  intro x d
  grind
lemma fR {S} {v} (g : 0 < v)
    (f : 0 ∈ S) (_hvS : v ∈ S) : Ù (dv S v) v = Ù S v := by
  ext c
  constructor
  · intro b
    let ⟨x, d, a⟩ := ö.1 b
    exact ö.2 ⟨x, mem_of_mem_erase d, a⟩
  · intro b
    let ⟨x, d, a⟩ := ö.1 b
    by_cases e : x = v
    · subst x
      apply ö.2
      refine ⟨0, bt.2 ⟨by omega, f⟩, ?_⟩
      simpa using a
    · exact ö.2 ⟨x, bt.2 ⟨e, d⟩, a⟩
lemma cQ {S} {v} (c : 0 < v)
    (hS : S ⊆ À 0 v) (d : 0 ∈ S) (a : v ∈ S) :
    #(Ù S v) + 1 = #S := by
  let b :=
    (er (v := v)).mono (fd hS)
  rw [← fR c d a, Ù, Ŝ.2 b,
    card_erase_of_mem a]
  grind
lemma d3 {S} {v} (a : 0 ∈ S) :
    (0 : Á v) ∈ Ù S v := ö.2 ⟨0, a, by simp⟩
lemma c6 {G : Type*} [qK G] [ķ G]
    {C : Ψ G} (a : ř C) : 0 ∈ C.å := by
  exact a.q1
lemma jI {G : Type*} [qK G] [ķ G]
    {C : Ψ G} (c : ř C) {x y}
    (a : x ∈ C.å) (b : y ∈ C.å) : x + y ∈ C.å := by
  rw [← qN, cn c] at a b ⊢
  exact (AddAction.stabilizer G (C : Set G)).add_mem a b
lemma fJ {G : Type*} [qK G] [ķ G]
    {C : Ψ G} (b : ř C) {x}
    (a : x ∈ C.å) : -x ∈ C.å := by
  rw [← qN, cn b] at a ⊢
  exact (AddAction.stabilizer G (C : Set G)).neg_mem a
lemma je {S : Ψ ℕ} {v : ℕ}
    (e : S.gcd (λ n ↦ (n : ℤ)) = 1)
    (K : AddSubgroup (Á v)) (hS : ∀ n ∈ S, (n : Á v) ∈ K) : K = ⊤ := by
  obtain ⟨g, j⟩ := Finset.gcd_eq_sum_mul S (λ n ↦ (n : ℤ))
  have b : ∀ n ∈ S, (n : Á v) * (g n : Á v) ∈ K := by
    intro n h
    have f := K.zsmul_mem (hS n h) (g n)
    simpa [Ň, î] using f
  have c : ((∑ n ∈ S, (n : ℤ) * g n : ℤ) : Á v) ∈ K := by
    push_cast
    exact K.sum_mem λ n h ↦ b n h
  have d : (1 : Á v) ∈ K := by simp_all
  apply (AddSubgroup.eq_top_iff' K).2
  intro x
  obtain ⟨z, f⟩ := ZMod.intCast_surjective x
  rw [← f]
  simpa [Ň] using K.zsmul_mem d z
noncomputable def b3 (S : Ψ ℕ) (v : ℕ)
    (D : Ψ (Á v)) (c : ↑(Ù S v \ D)) : ℕ :=
  Ŭ S v ⟨c.1, (ŵ.1 c.2).1⟩
noncomputable def Ĺ (S : Ψ ℕ) (v : ℕ)
    (D : Ψ (Á v)) : Ψ ℕ :=
  (Ù S v \ D).attach.image (b3 S v D)
lemma iw (S) (v) (D : Ψ (Á v))
    (c : ↑(Ù S v \ D)) : b3 S v D c ∈ S := by
  exact ee S v ⟨c.1, (ŵ.1 c.2).1⟩
lemma bW (S) (v) (D : Ψ (Á v))
    (c : ↑(Ù S v \ D)) :
    ((b3 S v D c : ℕ) : Á v) = c.1 := by
  exact bo S v ⟨c.1, (ŵ.1 c.2).1⟩
lemma jw (S) (v) (D : Ψ (Á v)) :
    cy (b3 S v D) := by
  intro c e a
  apply Subtype.ext
  rw [← bW S v D c,
    ← bW S v D e, a]
lemma fo (S) (v) (D : Ψ (Á v)) :
    #(Ĺ S v D) = #(Ù S v \ D) := by
  rw [Ĺ,
    eC _ (jw S v D)]
  simp
lemma g0 (S) (v) (D : Ψ (Á v)) :
    Ĺ S v D ⊆ S := by
  intro z a
  simp only [Ĺ, ű] at a
  obtain ⟨c, -, rfl⟩ := a
  exact iw S v D c
lemma iN {S : Ψ ℕ} {v}
    {D : Ψ (Á v)} {z} (a : z ∈ Ĺ S v D) :
    (z : Á v) ∉ D := by
  simp [Ĺ, ű] at a
  obtain ⟨c, -, rfl⟩ := a
  rw [bW]
  grind
def af (A B : Ψ ℕ) (v : ℕ)
    (D : Ψ (Á v)) : Ψ ℕ :=
  Ů (λ z ↦ (z : Á v) ∈ D) (A + B)
@[simp] lemma bR {A B} {v}
    {D : Ψ (Á v)} {z} :
    z ∈ af A B v D ↔ z ∈ A + B ∧ (z : Á v) ∈ D := by
  simp [af]
lemma gi {A B} {u v : ℕ}
    (D : Ψ (Á v))
    (α : A ⊆ À 0 u) (t : u ≤ v) (β : 0 < v) (r : 0 ∈ A)
    (k : 0 ∈ B) (p : v ∈ B)
    (y : D ⊆ Ù (A + B) v)
    (s : É D (Ù A v)) :
    #(Ù (A + B) v) + #A +
        #(af A B v D) ≤ #(A + B) + #D := by
  let R := Ĺ (A + B) v D
  let E := Œ A v
  let F := af A B v D
  have w : R ⊆ A + B := g0 (A + B) v D
  have j : E ⊆ A + B := dr p
  have n : F ⊆ A + B := Ä _ _
  have o : É R E := by
    apply Disjoint.mono_left _ (cR α t β r k)
    intro z i
    change z ∈ Ĺ (A + B) v D at i
    simp only [Ĺ, Ş, ű] at i ⊢
    obtain ⟨c, -, rfl⟩ := i
    exact ⟨⟨c.1, (ŵ.1 c.2).1⟩, by simp,
      rfl⟩
  have l : É R F := by
    rw [Ë]
    intro z g b
    exact iN g
      (bR.1 b).2
  have m : É E F := by
    rw [Ë]
    intro z f b
    simp [E, Œ, ű] at f
    obtain ⟨a, γ, rfl⟩ := f
    have q : (a : Á v) ∈ D := by
      simpa using (bR.1 b).2
    exact (Ë.1 s) q
      (ö.2 ⟨a, γ, rfl⟩)
  have h : É (R ∪ E) F := by simp_all
  have e := Å (ĭ (ĭ w j) n)
  rw [Ó h, Ó o,
    fo, db] at e
  have d := card_sdiff_add_card_eq_card y
  linarith
def ĳ (S : Ψ ℕ) (v : ℕ)
    (D : Ψ (Á v)) : Ψ ℕ :=
  Ů (λ z ↦ (z : Á v) ∈ D) S
@[simp] lemma a8 {S} {v}
    {D : Ψ (Á v)} {z} :
    z ∈ ĳ S v D ↔ z ∈ S ∧ (z : Á v) ∈ D := by
  simp [ĳ]
lemma gZ (S) (v)
    (D : Ψ (Á v)) :
    Ù (ĳ S v D) v = Ù S v ∩ D := by
  ext c
  constructor
  · intro e
    let ⟨z, f, a⟩ := ö.1 e
    let b := a8.1 f
    exact b1.2 ⟨ö.2 ⟨z, b.1, a⟩, by simpa [a] using b.2⟩
  · intro e
    let d := b1.1 e
    let ⟨z, f, a⟩ := ö.1 d.1
    apply ö.2
    exact ⟨z, a8.2 ⟨f, by simpa [a] using d.2⟩, a⟩
lemma ix (S) (v) :
    #(Ù S v) ≤ #S := by
  exact card_image_le
lemma dI
    {S} {v} {H : Ψ (Á v)} {a}
    (j : (0 : Á v) ∈ H) (k : a ∈ Ù S v) :
    #(Ù S v) + #H ≤
      #(Ù S v + H) +
        #(ĳ S v (a +ᵥ H)) := by
  let X := Ù S v
  let D := a +ᵥ H
  let g : X ⊆ X + H := by
    intro x f
    have : x + 0 ∈ X + H := ç f j
    simpa using this
  let i : D ⊆ X + H := qw k
  let e : X ∪ D ⊆ X + H := ĭ g i
  let b : #(X ∩ D) ≤ #(ĳ S v D) := by
    rw [← gZ]
    exact ix _ _
  let d := Å e
  let c:= card_vadd_finset a H
  let h := card_union_add_card_inter X D
  linarith
lemma j0 {G : Type*} [qK G] [ķ G]
    {X H : Ψ G} {c : G}
    (a : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H)
    (b : ∀ x ∈ H, -x ∈ H) (f : c ∉ X + H) :
    É (c +ᵥ H) (X + H) := by
  rw [Ë]
  intro z d e
  let ⟨k, L, B⟩ := qq.1 d
  let ⟨x, g, J, K, F⟩ := Ą.1 e
  change c + k = z at B
  apply f
  apply Ą.2
  refine ⟨x, g, J + -k, a J K (-k) (b k L), ?_⟩
  calc
    x + (J + -k) = (x + J) + -k := by abel
    _ = z + -k := by rw [F]
    _ = (c + k) + -k := by rw [B]
    _ = c := by abel
lemma et {G : Type*} [qK G] [ķ G]
    {H : Ψ G} {b : G}
    (a : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H)
    (c : ∀ x ∈ H, -x ∈ H) (g : b ∉ H) :
    É H (b +ᵥ H) := by
  rw [Ë]
  intro z e f
  let ⟨h, i, d⟩ := qq.1 f
  change b + h = z at d
  apply g
  have : z + -h ∈ H := a z e (-h) (c h i)
  convert this using 1
  rw [← d]
  abel
lemma fB
    {A B : Ψ ℕ} {v : ℕ} {H : Ψ (Á v)} {a b c : Á v}
    (j : a + b = c)
    (d : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) :
    ĳ A v (a +ᵥ H) + ĳ B v (b +ᵥ H) ⊆
      af A B v (c +ᵥ H) := by
  intro z l
  obtain ⟨x, k, y, m, rfl⟩ := Ą.1 l
  have f := a8.1 k
  have e := a8.1 m
  obtain ⟨q, E, i⟩ := qq.1 f.2
  let ⟨C, D, g⟩ := qq.1 e.2
  change a + q = (x : Á v) at i
  change b + C = (y : Á v) at g
  apply bR.2
  constructor
  · exact ç f.1 e.1
  · apply qq.2
    refine ⟨q + C, d q E C D, ?_⟩
    change c + (q + C) = ((x + y : ℕ) : Á v)
    push_cast
    rw [← i, ← g, ← j]
    abel
lemma fq
    {A B : Ψ ℕ} {u v : ℕ}
    (f : A ⊆ À 0 u) (l : B ⊆ À 0 v) (V : u ≤ v)
    (G : 0 < v) (η : 0 ∈ A) (Ä : u ∈ A)
    (ε : 0 ∈ B) (χ : v ∈ B)
    (O : (A ∪ B).gcd (λ n ↦ (n : ℤ)) = 1) :
    min (#A + v)
      (#A + #B + min #A #B - 3) ≤ #(A + B) := by
  let _ : NeZero v := ⟨de G⟩
  let Δ := Ù A v
  let Ζ := Ù B v
  let Γ := Δ + Ζ
  let H := Γ.å
  have Α : (0 : Á v) ∈ Δ := d3 η
  have β : (0 : Á v) ∈ Ζ := d3 ε
  have Κ : Δ.Nonempty := ⟨0, Α⟩
  have Ξ : Ζ.Nonempty := ⟨0, β⟩
  have Ε : Γ.Nonempty := by
    rw [k7]
    exact ⟨Κ, Ξ⟩
  let d : (0 : Á v) ∈ H := c6 Ε
  let e : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H := by
    intro x È y Õ
    exact jI Ε È Õ
  let i : ∀ x ∈ H, -x ∈ H := by
    intro x È
    exact fJ Ε È
  have Λ : Δ ⊆ Γ := by
    intro a Ê
    exact Ą.2 ⟨a, Ê, 0, β, by simp⟩
  have Μ : Ζ ⊆ Γ := by
    intro b L
    exact Ą.2 ⟨0, Α, b, L, by simp⟩
  have Θ : Δ ⊆ Δ + H := by
    intro a Ê
    exact Ą.2 ⟨a, Ê, 0, d, by simp⟩
  have Ã : Ζ ⊆ Ζ + H := by
    intro b L
    exact Ą.2 ⟨b, L, 0, d, by simp⟩
  have Η : Δ + H ⊆ Γ := by
    let q := Ś Λ (subset_rfl : H ⊆ H)
    simpa [H, ch] using q
  have Â : Ζ + H ⊆ Γ := by
    let q := Ś Μ (subset_rfl : H ⊆ H)
    simpa [H, ch] using q
  have Υ : #Ζ + 1 = #B := by
    exact cQ G l ε χ
  have Φ : #A ≤ #Δ + 1 := by
    by_cases w0 : u < v
    · let h := f2 f w0
      change #Δ = #A at h
      omega
    · have ß : u = v := by omega
      subst u
      have h := cQ G f η Ä
      change #Δ + 1 = #A at h
      omega
  have Β : Γ = Ù (A + B) v := by
    exact (iH A B v).symm
  let Ú : #Γ + #A ≤ #(A + B) := by
    rw [Β]
    exact fc f V G η ε χ
  let t : #(Δ + H) + #(Ζ + H) ≤ #Γ + #H := by
    let Ë := Finset.e9 Δ Ζ
    change #(Δ + Γ.å) + #(Ζ + Γ.å) ≤
      #Γ + #(Γ.å) at Ë
    exact Ë
  let Z : #H ≤ v := by
    calc
      #H ≤ #(aM : Ψ (Á v)) := Å (subset_univ H)
      _ = v := by simp [aN]
  by_cases v1 : #H = v
  · have Τ : H ⊆ Γ := by
      intro h γ
      exact Η (Ą.2 ⟨0, Α, h, γ, by simp⟩)
    have Ν : #Γ ≤ v := by
      calc
        #Γ ≤ #(aM : Ψ (Á v)) :=
          Å (subset_univ Γ)
        _ = v := by simp [aN]
    have Χ : #Γ = v := by
      have := Å Τ
      omega
    apply (bI _ _).trans
    omega
  · let Ø : #H < v := by omega
    let k : ¬ (Δ ⊆ H ∧ Ζ ⊆ H) := by
      rintro ⟨Ι, Ρ⟩
      let K : AddSubgroup (Á v) := AddAction.stabilizer (Á v) (Γ : Set (Á v))
      let Q : (H : Set (Á v)) = (K : Set (Á v)) := by
        exact cn Ε
      let Ô : ∀ n ∈ A ∪ B, (n : Á v) ∈ K := by
        intro n Ñ
        let Ï : (n : Á v) ∈ H := by
          rcases ĥ.1 Ñ with Æ | Ç
          · exact Ι (ö.2 ⟨n, Æ, rfl⟩)
          · exact Ρ (ö.2 ⟨n, Ç, rfl⟩)
        let ρ : (n : Á v) ∈ (H : Set (Á v)) := Ï
        rw [Q] at ρ
        exact ρ
      let τ := je O K Ô
      let δ : H = (aM : Ψ (Á v)) := by
        ext x
        simp [bc, iff_true]
        let Ð : x ∈ K := by rw [τ]; trivial
        let σ : x ∈ (K : Set (Á v)) := Ð
        rw [← Q] at σ
        exact σ
      have : #H = v := by simp [δ, aN]
      omega
    by_cases Ρ : Ζ ⊆ H
    · let U : ¬ Δ ⊆ H := λ Ι ↦ k ⟨Ι, Ρ⟩
      let ⟨a, ζ, haH⟩ := qA.1 U
      let ψ : É H (a +ᵥ H) :=
        et e i haH
      let υ : H ⊆ Δ + H := by
        intro h γ
        exact Ą.2 ⟨0, Α, h, γ, by simp⟩
      let o : a +ᵥ H ⊆ Δ + H := qw ζ
      let Ý : 2 * #H ≤ #(Δ + H) := by
        let N := Å (ĭ υ o)
        rw [Ó ψ, card_vadd_finset] at N
        omega
      let p : Ζ + H = H := by
        apply Subset.antisymm
        · intro z Í
          obtain ⟨b, L, h, γ, rfl⟩ := Ą.1 Í
          exact e b (Ρ L) h γ
        · intro h γ
          exact Ą.2 ⟨0, β, h, γ, by simp⟩
      have Ο : 2 * #H ≤ #Γ := by
        rw [p] at t
        omega
      let M : #B ≤ #H + 1 := by
        let N := Å Ρ
        omega
      apply (cM _ _).trans
      let Î := bI #A #B
      omega
    · let ⟨b', E, P⟩ := qA.1 Ρ
      let r : É H (b' +ᵥ H) :=
        et e i P
      let κ : H ⊆ Ζ + H := by
        intro h γ
        exact Ą.2 ⟨0, β, h, γ, by simp⟩
      let α : b' +ᵥ H ⊆ Ζ + H := qw E
      let Ü : 2 * #H ≤ #(Ζ + H) := by
        let N := Å (ĭ κ α)
        rw [Ó r, card_vadd_finset] at N
        omega
      let Þ : 0 < #H := card_pos.2 ⟨0, d⟩
      let g : ¬ Γ ⊆ Δ + H := by
        intro q
        let N := Å q
        omega
      let ⟨c, J, hcA⟩ := qA.1 g
      let θ : c +ᵥ H ⊆ Γ := by
        let q : c +ᵥ H ⊆ Γ + H := qw J
        change c +ᵥ H ⊆ Γ + Γ.å at q
        simpa [ch] using q
      let j : É (c +ᵥ H) (Δ + H) :=
        j0 e i hcA
      let s : É (c +ᵥ H) Δ :=
        j.mono_right Θ
      let ⟨a, ζ, b, T, hab⟩ := Ą.1 J
      let X := a +ᵥ H
      let Y := b +ᵥ H
      let D := c +ᵥ H
      let R := ĳ A v X
      let S := ĳ B v Y
      let F := af A B v D
      let ο : ř R := by
        let ⟨x, hxA, hxa⟩ := ö.1 ζ
        refine ⟨x, a8.2 ⟨hxA, ?_⟩⟩
        apply qq.2
        exact ⟨0, d, by simpa using hxa.symm⟩
      let ν : ř S := by
        let ⟨y, hyB, hyb⟩ := ö.1 T
        refine ⟨y, a8.2 ⟨hyB, ?_⟩⟩
        apply qq.2
        exact ⟨0, d, by simpa using hyb.symm⟩
      let Ò : R + S ⊆ F := by
        exact fB hab e
      let w := ĝ ο ν
      let W : #R + #S ≤ #F + 1 := by
        let q := Å Ò
        let Ö : 0 < #R := card_pos.2 ο
        let Û : 0 < #S := card_pos.2 ν
        omega
      let μ : #Δ + #H ≤ #(Δ + H) + #R := by
        exact dI d ζ
      let ξ : #Ζ + #H ≤ #(Ζ + H) + #S := by
        exact dI d T
      let ι : #D = #H := card_vadd_finset c H
      let m : D ⊆ Ù (A + B) v := by
        rw [← Β]
        exact θ
      let ω : #Γ + #A + #F ≤
          #(A + B) + #H := by
        let Ì := gi D f V G η ε χ
          m s
        rw [← Β, ι] at Ì
        exact Ì
      apply (cM _ _).trans
      let Î := bI #A #B
      omega
lemma gI
    {A B} {u v : ℕ}
    (t : A ⊆ À 0 u) (s : B ⊆ À 0 v) (m : u ≤ v)
    (y : 0 < v) (f : 0 ∈ A) (i : u ∈ A)
    (d : 0 ∈ B) (j : v ∈ B)
    (k : (A ∪ B).gcd (λ n ↦ (n : ℤ)) = 1) :
    #A + #B + min #A #B ≤ #(A + B) + 3 ∨
      ∃ lo, À lo (lo + (#A + #B - 2)) ⊆ A + B := by
  by_cases c :
      #A + #B + min #A #B ≤ #(A + B) + 3
  · exact ê c
  · right
    let o : ř A := ⟨0, f⟩
    let h : ř B := ⟨0, d⟩
    let l := ĝ o h
    let w : #A + #B ≤ #(A + B) + 1 := by
      omega
    let r := #(A + B) + 1 - (#A + #B)
    let b : #(A + B) + 1 = #A + #B + r := by
      omega
    let z : r + 3 ≤ #A := by omega
    let p := fq t s m y f i d j k
    let g : v + 3 ≤ #B + #A := by omega
    let e := fS (A := B) (B := A)
      (M := v) (N := u) (r := r) m s t d j f i
      g (by simpa [Ħ] using b) z
    let ⟨lo, q⟩ := e
    refine ⟨lo, ?_⟩
    simpa [Ħ (a := #B) #A, Ħ (a := B) A] using q
lemma fK (S : Ψ ℕ) :
    S.gcd (λ n ↦ (n : ℤ)) =
      ((S.gcd (λ n : ℕ ↦ n) : ℕ) : ℤ) := by
  induction S using Finset.cons_induction_on with
  | empty => simp
  | cons a S ha ih =>
    rw [k8 ha, k8 ha, ih]
    rw [← Int.coe_gcd]
    rfl
def Ă (S : Ψ ℕ) (m d : ℕ) : Ψ ℕ :=
  S.image λ x ↦ (x - m) / d
lemma ļ {S} {m d q} :
    q ∈ Ă S m d ↔ ∃ x ∈ S, (x - m) / d = q := by
  simp [Ă]
lemma dl {S} {m d}
    (f : 0 < d) (a : ∀ x ∈ S, m ≤ x) (b : ∀ x ∈ S, d ∣ x - m)
    {q} : q ∈ Ă S m d ↔ ∃ x ∈ S, x = m + d * q := by
  constructor
  · intro e
    obtain ⟨x, j, rfl⟩ := ļ.1 e
    refine ⟨x, j, ?_⟩
    have c := Ŵ (b x j)
    have g := a x j
    omega
  · rintro ⟨x, j, rfl⟩
    apply ļ.2
    refine ⟨m + d * q, j, ?_⟩
    have : m + d * q - m = d * q := by omega
    rw [this]
    exact Nat.mul_div_cancel_left q f
lemma dM {S} {m d}
    (_hd : 0 < d) (a : ∀ x ∈ S, m ≤ x) (b : ∀ x ∈ S, d ∣ x - m) :
    #(Ă S m d) = #S := by
  apply Ŝ.2
  intro x g y h c
  let e := Ŵ (b x g)
  let f := Ŵ (b y h)
  grind
lemma cP {S} {m d M}
    (hS : S ⊆ À m M) : Ă S m d ⊆ À 0 ((M - m) / d) := by
  intro q c
  obtain ⟨x, b, rfl⟩ := ļ.1 c
  exact Ű.2 ⟨í _, cA (Nat.sub_le_sub_right (Ű.1 (hS b)).2 m)⟩
lemma dZ {S} {m d} (a : m ∈ S) :
    0 ∈ Ă S m d := by
  apply ļ.2
  exact ⟨m, a, by simp⟩
lemma b9 {S} {m d M} (a : M ∈ S) :
    (M - m) / d ∈ Ă S m d := by
  apply ļ.2
  exact ⟨M, a, rfl⟩
lemma cj {S T} {s t d}
    (o : 0 < d) (f : ∀ x ∈ S, s ≤ x) (c : ∀ x ∈ T, t ≤ x)
    (g : ∀ x ∈ S, d ∣ x - s) (e : ∀ x ∈ T, d ∣ x - t) :
    S + T = (Ă S s d + Ă T t d).image
      (λ q ↦ s + t + d * q) := by
  ext z
  constructor
  · intro m
    obtain ⟨x, j, y, k, rfl⟩ := Ą.1 m
    let a := (x - s) / d
    let b := (y - t) / d
    have n : a ∈ Ă S s d := ļ.2 ⟨x, j, rfl⟩
    let l : b ∈ Ă T t d := ļ.2 ⟨y, k, rfl⟩
    apply ű.2
    refine ⟨a + b, ç n l, ?_⟩
    let w := Ŵ (g x j)
    let u := Ŵ (e y k)
    let v := f x j
    let p := c y k
    let i : x = s + d * a := by dsimp [a]; omega
    let h : y = t + d * b := by dsimp [b]; omega
    rw [i, h]
    ring
  · intro m
    obtain ⟨q, r, rfl⟩ := ű.1 m
    obtain ⟨a, n, b, l, rfl⟩ := Ą.1 r
    obtain ⟨x, j, i⟩ := (dl o f g).1 n
    obtain ⟨y, k, h⟩ := (dl o c e).1 l
    apply Ą.2
    refine ⟨x, j, y, k, ?_⟩
    rw [i, h]
    ring
lemma jD {S T} {s t d}
    (h : 0 < d)
    (b : ∀ x ∈ S, s ≤ x) (e : ∀ x ∈ T, t ≤ x)
    (c : ∀ x ∈ S, d ∣ x - s) (a : ∀ x ∈ T, d ∣ x - t) :
    #(S + T) = #(Ă S s d + Ă T t d) := by
  rw [cj h b e c a,
    Ŝ.2]
  intro x i y j g
  exact ē h (bz g)
def Í (a d len : ℕ) : Ψ ℕ :=
  (ś len).image λ j ↦ a + d * j
@[simp] lemma Ü {a d len x} :
    x ∈ Í a d len ↔ ∃ j < len, a + d * j = x := by
  simp [Í]
def ã (U : Ψ ℕ) (d : ℕ) : Prop :=
  ∃ r : Á d, ∀ x ∈ U, (x : Á d) = r
lemma eb {S T : Ψ ℕ}
    (hS : ř S) (ζ : ř T)
    (ρ : S.max' hS - S.min' hS ≤ T.max' ζ - T.min' ζ) :
    #S + #T + min #S #T ≤ #(S + T) + 3 ∨
      ∃ a d : ℕ, 0 < d ∧
        Í a d (#S + #T - 1) ⊆ S + T ∧
        ã (S + T) d := by
  let s := S.min' hS
  let t := T.min' ζ
  let χ := S.max' hS
  let ψ := T.max' ζ
  let u := χ - s
  let v := ψ - t
  let N : s ∈ S := S.min'_mem hS
  let O : t ∈ T := T.min'_mem ζ
  let ε : χ ∈ S := S.max'_mem hS
  let δ : ψ ∈ T := T.max'_mem ζ
  let c : ∀ x ∈ S, s ≤ x := λ x G ↦ S.min'_le x G
  let e : ∀ x ∈ T, t ≤ x := λ x G ↦ T.min'_le x G
  let θ : ∀ x ∈ S, x ≤ χ := λ x G ↦ S.le_max' x G
  let ο : ∀ x ∈ T, x ≤ ψ := λ x G ↦ T.le_max' x G
  let P : u ≤ v := by omega
  by_cases μ : v = 0
  · let U : u = 0 := by omega
    let H : #S = 1 := by
      let C : S = {s} := by
        grind
      simp [C]
    let L : #T = 1 := by
      let E : T = {t} := by
        grind
      simp [E]
    left
    let α : (ř (S + T)) := Finset.add_nonempty.2 ⟨hS, ζ⟩
    have : 0 < #(S + T) := card_pos.2 α
    omega
  · let ι : 0 < v := ag μ
    let J := Ă S s 1
    let Y := Ă T t 1
    let W := J ∪ Y
    let d := W.gcd (λ n : ℕ ↦ n)
    have Δ : u ∈ J := by
      have := b9 (m := s) (d := 1) ε
      simpa [J, u, χ, s] using this
    have X : v ∈ Y := by
      have := b9 (m := t) (d := 1) δ
      simpa [Y, v, ψ, t] using this
    let υ : v ∈ W := qj J X
    let F : d ≠ 0 := by
      intro M
      let ω := (Finset.gcd_eq_zero_iff.1 M) v υ
      exact μ ω
    let b : 0 < d := ag F
    let f : ∀ x ∈ S, d ∣ x - s := by
      intro x G
      apply eF
      apply qk Y
      apply ļ.2
      exact ⟨x, G, by simp⟩
    let g : ∀ x ∈ T, d ∣ x - t := by
      intro x G
      apply eF
      apply qj J
      apply ļ.2
      exact ⟨x, G, by simp⟩
    let Q : d ∣ v := by
      exact eF υ
    let η : d ≤ v := qc ι Q
    let γ : 0 < v / d := ah η b
    let A := Ă S s d
    let B := Ă T t d
    let ν : A ⊆ À 0 (u / d) := by
      apply cP
      intro x G
      exact Ű.2 ⟨c x G, θ x G⟩
    let ξ : B ⊆ À 0 (v / d) := by
      apply cP
      intro x G
      exact Ű.2 ⟨e x G, ο x G⟩
    let p : 0 ∈ A := dZ N
    let w : 0 ∈ B := dZ O
    let τ : u / d ∈ A := by
      have := b9 (m := s) (d := d) ε
      simpa [A, u, χ, s] using this
    let σ : v / d ∈ B := by
      have := b9 (m := t) (d := d) δ
      simpa [B, v, ψ, t] using this
    let l : u / d ≤ v / d := cA P
    let D : A ∪ B = (ů (λ z ↦ z / d) W) := by
      ext q
      simp [A, B, W, J, Y, Ă, ĥ, ű]
      constructor
      · rintro (⟨x, G, rfl⟩ | ⟨y, Β, rfl⟩)
        · exact ⟨x - s, ê ⟨x, G, by simp⟩, rfl⟩
        · exact ⟨y - t, ð ⟨y, Β, by simp⟩, rfl⟩
      · rintro ⟨z, (⟨x, G, Α⟩ | ⟨y, Β, Γ⟩), rfl⟩
        · left
          refine ⟨x, G, ?_⟩
          simpa using Ø (λ n ↦ n / d) Α
        · right
          refine ⟨y, Β, ?_⟩
          simpa using Ø (λ n ↦ n / d) Γ
    let κ : W.gcd (λ z ↦ z / d) = 1 := by
      exact Finset.gcd_div_id_eq_one υ μ
    let h : (A ∪ B).gcd (λ n : ℕ ↦ n) = 1 := by
      rw [D, Finset.gcd_image]
      exact κ
    let i : (A ∪ B).gcd (λ n ↦ (n : ℤ)) = 1 := by
      rw [fK, h]
      norm_num
    let β : #A = #S := dM b c f
    let r : #B = #T := dM b e g
    let k : #(S + T) = #(A + B) :=
      jD b c e f g
    rcases (gI ν ξ l γ p τ w σ i) with o | ⟨lo, Ε⟩
    · left
      simpa [β, r, ← k] using o
    · right
      let a := s + t + d * lo
      refine ⟨a, d, b, ?_, ?_⟩
      · intro z ω
        obtain ⟨j, V, rfl⟩ := Ü.1 ω
        have R : lo + j ∈ A + B := by
          grind
        rw [cj b c e f g]
        apply ű.2
        refine ⟨lo + j, R, ?_⟩
        ring
      · refine ⟨((s + t : ℕ) : Á d), ?_⟩
        intro z ω
        rw [cj b c e f g] at ω
        obtain ⟨q, R, rfl⟩ := ű.1 ω
        push_cast
        simp
lemma f6 {S T : Ψ ℕ} (hS : ř S) (c : ř T) :
    #S + #T + min #S #T ≤ #(S + T) + 3 ∨
      ∃ a d : ℕ, 0 < d ∧
        Í a d (#S + #T - 1) ⊆ S + T ∧
        ã (S + T) d := by
  rcases le_total (S.max' hS - S.min' hS) (T.max' c - T.min' c) with b | b
  · exact eb hS c b
  · let h := eb c hS b
    simpa [Ħ (a := #T) #S, min_comm, Ħ (a := T) S] using h
end a2
open Finset Nat
open scoped Pointwise
namespace a5
def Γ (A : Ψ ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < min b c → ¬a ∣ b + c
namespace Γ
lemma mono {A B : Ψ ℕ} (f : Γ A) (d : B ⊆ A) :
    Γ B := by
  intro a i b h c g e
  exact f a (d i) b (d h) c (d g) e
lemma q6 {A : Ψ ℕ} (f : Γ A)
    {a b c} (i : a ∈ A) (h : b ∈ A) (g : c ∈ A)
    (d : a < b) (e : a < c) : ¬a ∣ b + c := by
  exact f a i b h c g (by simpa [lt_min_iff] using ap d e)
lemma q4 {A : Ψ ℕ} (e : Γ A)
    {a b} (f : a ∈ A) (d : b ∈ A) (c : a < b) : ¬a ∣ 2 * b := by
  simpa [two_mul] using e.q6 f d d c c
lemma q5 {A : Ψ ℕ} (e : Γ A)
    {a b} (g : a ∈ A) (f : b ∈ A) (d : a < b) : ¬a ∣ b := by
  intro c
  exact e.q4 g f d (c.mul_left 2)
lemma q7 {A : Ψ ℕ} (_hA : Γ A)
    (b : A ⊆ À 1 N) {a} (c : a ∈ A) : 0 < a := by
  have := (Ű.1 (b c)).1
  omega
lemma q8 {A} (q : Γ A) {k} (s : 0 < k)
    (e : ∀ a ∈ A, k ∣ a) :
    Γ (ů (λ a ↦ a / k) A) := by
  intro a p b o c n m
  simp [ű] at p o n
  obtain ⟨B, C, rfl⟩ := p
  obtain ⟨E, z, rfl⟩ := o
  obtain ⟨D, F, rfl⟩ := n
  intro j
  let g : k * (B / k) = B := by
    simpa [î] using Ŵ (e B C)
  let h : k * (E / k) = E := by
    simpa [î] using Ŵ (e E z)
  let f : k * (D / k) = D := by
    simpa [î] using Ŵ (e D F)
  let i : B < min E D := by
    rw [← g, ← h, ← f, min_mul_mul_left]
    exact (Nat.mul_lt_mul_left s).2 m
  apply q B C E z D F i
  let ⟨d, r⟩ := j
  refine ⟨d, ?_⟩
  grind
end Γ
namespace a6
def ŷ (A : Ψ ℕ) (N p q r s : ℕ) : Ψ ℕ :=
  Ů (λ x ↦ p * N < q * x ∧ s * x ≤ r * N) A
def ì (A : Ψ ℕ) (r q : ℕ) : Ψ ℕ :=
  Ů (λ x ↦ x % q = r % q) A
@[simp] lemma Ē {A} {N p q r s x} :
    x ∈ ŷ A N p q r s ↔ x ∈ A ∧ p * N < q * x ∧ s * x ≤ r * N := by
  simp [ŷ]
@[simp] lemma ÿ {A} {r q x} :
    x ∈ ì A r q ↔ x ∈ A ∧ x % q = r % q := by
  simp [ì]
lemma gk (A) (N p q r s) :
    ŷ A N p q r s ⊆ A := by
  intro x a
  exact (Ē.1 a).1
lemma i3 {S} {r q : ℕ} (_hq : 0 < q)
    (hS : ∀ x ∈ S, x % q = r % q) : ă (λ x : ℕ ↦ x / q) S := by
  intro x c y d b
  change x / q = y / q at b
  calc
    x = q * (x / q) + x % q := (dV x q).symm
    _ = q * (y / q) + y % q := by rw [b, ((hS x c).trans (hS y d).symm)]
    _ = y := dV y q
lemma ī {S} {L U} (hS : S ⊆ À L U) :
    #S ≤ (U + 1) - L := by
  simpa using Å hS
lemma Û {S : Ψ ℕ} {L U q : ℕ} (i : Á q)
    (hS : S ⊆ À L U) (g : ∀ x ∈ S, (x : Á q) = i) :
    q * #S ≤ (U + q) - L := by
  let f : ℕ × ℕ → ℕ := λ xt ↦ xt.1 + xt.2
  let P := S ×ˢ ś q
  have h : ă f P := by
    rintro ⟨x, t⟩ B ⟨y, u⟩ C A
    have d : x ∈ S ∧ t < q := by
      simpa [P] using B
    have e : y ∈ S ∧ u < q := by
      simpa [P] using C
    have j : (t : Á q) = (u : Á q) := by
      have a := Ø (λ n : ℕ ↦ (n : Á q)) A
      simp [f, eG] at a
      rw [g x d.1, g y e.1] at a
      exact add_left_cancel a
    have l : t = u := by
      have b := Ø eD j
      rw [cz d.2, cz e.2] at b
      exact b
    subst u
    change x + t = y + t at A
    have k := k9 A
    subst y
    rfl
  have c : (ů f P) ⊆ Đ L (U + q) := by
    grind
  calc
    q * #S = #P := by simp [P, î]
    _ = #(ů f P) := (Ŝ.2 h).symm
    _ ≤ #(Đ L (U + q)) := Å c
    _ = (U + q) - L := by simp
lemma Ũ {X Y U : Ψ ℕ}
    (a : É X Y) (b : X ⊆ U) (c : Y ⊆ U) :
    #X + #Y ≤ #U := by
  rw [← Ó a]
  exact Å (ĭ b c)
lemma aE {A B H S : Ψ ℕ} {k t : ℕ}
    (o : Γ A)
    (q : ∀ b ∈ B, ∃ a ∈ A, a ≤ t ∧ a ∣ k * b)
    (l : ∀ x ∈ H, x ∈ A ∧ t < x)
    (hS : S ⊆ H + H) :
    É (B.image λ b ↦ k * b) S := by
  rw [Ë]
  intro z e j
  simp [ű] at e
  obtain ⟨b, n, rfl⟩ := e
  obtain ⟨a, r, f, d⟩ := q b n
  have c := hS j
  simp [Ą] at c
  let ⟨x, m, y, p, i⟩ := c
  let g := l x m
  let h := l y p
  apply o.q6 r g.1 h.1 (lt_of_le_of_lt f g.2)
    (lt_of_le_of_lt f h.2)
  rw [i]
  exact d
lemma ŭ {A B H S U : Ψ ℕ} {k t : ℕ} (m : 0 < k)
    (i : Γ A)
    (j : ∀ b ∈ B, ∃ a ∈ A, a ≤ t ∧ a ∣ k * b)
    (l : ∀ x ∈ H, x ∈ A ∧ t < x)
    (d : S ⊆ H + H)
    (g : (ů (λ b ↦ k * b) B) ⊆ U) (h : S ⊆ U) :
    #B + #S ≤ #U := by
  let e : cy (λ b : ℕ ↦ k * b) := by
    intro x y f
    exact ē (by omega) f
  let c : #(B.image λ b ↦ k * b) = #B := eC _ e
  rw [← c]
  exact Ũ
    (aE i j l d) g h
def Ì (U : Ψ ℕ) (i : Á q) : Ψ ℕ :=
  Ů (λ x ↦ (x : Á q) = i) U
@[simp] lemma Ê {U} {i} {x} :
    x ∈ Ì U i ↔ x ∈ U ∧ (x : Á q) = i := by
  simp [Ì]
lemma jo (U : Ψ ℕ) (q : ℕ) [NeZero q] :
    ∑ i : Á q, #(Ì U i) = #U := by
  rw [kb (s := U) (t := aM)
    (f := λ x : ℕ ↦ (x : Á q)) (by simp)]
  rfl
lemma d2 {U : Ψ ℕ} {q D : ℕ} (ε : 0 < q) (a : Á q)
    (l : ∀ i : Á q, q * #(Ì U i) < D)
    (s : D ≤ 2 * #U) :
    2 * #U ≤ q * (#(Ì (U + U) a) + 1) := by
  let _ : NeZero q := ⟨de ε⟩
  let e : Á q ≃ Á q :=
    { toFun := λ i ↦ a - i
      invFun := λ i ↦ a - i
      left_inv := by intro i; simp
      right_inv := by intro i; simp }
  have k : ∑ i : Á q, #(Ì U i) = #U :=
    jo U q
  have h : ∑ i : Á q, #(Ì U (e i)) = #U := by
    calc
      ∑ i : Á q, #(Ì U (e i)) =
          ∑ i : Á q, #(Ì U i) :=
        e.sum_comp (λ i : Á q ↦ #(Ì U i))
      _ = #U := k
  have d :
      ∑ i : Á q, (#(Ì U i) + #(Ì U (e i))) =
        2 * #U := by
    rw [kc, k, h, two_mul]
  have r :
      ∃ i : Á q, 2 * #U ≤
        q * (#(Ì U i) + #(Ì U (e i))) := by
    have f : (ř (aM : Ψ (Á q))) := Finset.univ_nonempty
    have v :
        ∑ _i : Á q, 2 * #U ≤
          ∑ i : Á q,
            q * (#(Ì U i) + #(Ì U (e i))) := by
      have t :
          ∑ _i : Á q, 2 * #U =
            ∑ i : Á q,
              q * (#(Ì U i) + #(Ì U (e i))) := by
        calc
          ∑ _i : Á q, 2 * #U = q * (2 * #U) := by
            simp [aN]
          _ = q * (∑ i : Á q,
              (#(Ì U i) + #(Ì U (e i)))) := by rw [d]
          _ = ∑ i : Á q,
              q * (#(Ì U i) + #(Ì U (e i))) := by
            rw [ō]
      exact t.le
    obtain ⟨i, -, n⟩ := Finset.exists_le_of_sum_le f v
    exact ⟨i, n⟩
  obtain ⟨i, n⟩ := r
  have w : (ř (Ì U i)) := by
    rw [aO]
    intro c
    have j := l (e i)
    simp [c, kd, aY] at n
    omega
  have u : (ř (Ì U (e i))) := by
    rw [aO]
    intro c
    have j := l i
    simp [c, kd, add_zero] at n
    omega
  have b : Ì U i + Ì U (e i) ⊆ Ì (U + U) a := by
    intro z α
    simp only [Ą] at α
    obtain ⟨x, β, y, δ, rfl⟩ := α
    have p := Ê.1 β
    have o := Ê.1 δ
    apply Ê.2
    refine ⟨ç p.1 o.1, ?_⟩
    rw [eG, p.2, o.2]
    change i + (a - i) = a
    abel
  have γ := ĝ w u
  have g :
      #(Ì U i) + #(Ì U (e i)) ≤
        #(Ì (U + U) a) + 1 := by
    have m := Å b
    omega
  exact (ň n (È q g))
lemma dR {U : Ψ ℕ} {k m q : ℕ} (h : 0 < q)
    (f : U ⊆ À (k + 1) (k + m)) (b : m + q ≤ 2 * #U)
    (a : Á q) :
    2 * #U ≤ q * (#(Ì (U + U) a) + 1) := by
  apply d2 h a (D := m + q) ?_ b
  intro i
  let c : Ì U i ⊆ À (k + 1) (k + m) := by
    exact (ň (Ä _ _) f)
  let d : ∀ x ∈ Ì U i, (x : Á q) = i := by simp
  let e := Û i c d
  omega
lemma c8 {b T q a} (f : 0 < q) (g : 0 < a) :
    ∃ j : ℕ, T < q * ((b + 2) ^ j * a) := by
  refine ⟨T, ?_⟩
  let d : 1 < b + 2 := by omega
  let e : T < (b + 2) ^ T := Nat.lt_pow_self d
  let c : 1 ≤ q * a := qM.2 (mul_ne_zero (by omega) (by omega))
  calc
    T < (b + 2) ^ T := e
    _ = (b + 2) ^ T * 1 := by simp
    _ ≤ (b + 2) ^ T * (q * a) := È _ c
    _ = q * ((b + 2) ^ T * a) := by ac_rfl
noncomputable def ù (b T q a : ℕ) : ℕ :=
  if hq : 0 < q then
    if ha : 0 < a then Nat.find (c8 (b := b) (T := T) hq ha) else 0
  else 0
noncomputable def Þ (b T q a : ℕ) : ℕ :=
  (b + 2) ^ ù b T q a * a
lemma ž {b T q a} (d : 0 < q) (c : 0 < a) :
    T < q * Þ b T q a := by
  rw [Þ, ù, dif_pos d, dif_pos c]
  exact k6 (c8 (b := b) (T := T) d c)
lemma dA {b T q a j} (e : 0 < q) (c : 0 < a)
    (d : j < ù b T q a) :
    q * ((b + 2) ^ j * a) ≤ T := by
  rw [ù, dif_pos e, dif_pos c] at d
  simp_all
lemma bd {b T q a} (g : 0 < q) (h : 0 < a)
    (e : q * a ≤ (b + 2) * T) :
    q * Þ b T q a ≤ (b + 2) * T := by
  by_cases f : ù b T q a = 0
  · simpa [Þ, f] using e
  · let ⟨j, c⟩ := cB f
    let d : q * ((b + 2) ^ j * a) ≤ T := by
      apply dA g h
      omega
    rw [Þ, c, pow_succ']
    nlinarith
lemma ź (b T q a) : a ∣ Þ b T q a := by
  exact Į a ((b + 2) ^ ù b T q a)
lemma aI {A} (t : Γ A)
    (j : ∀ a ∈ A, 0 < a) (b T q) :
    ă (Þ b T q) A := by
  intro x r y s k
  let h : 0 < b + 2 := by omega
  have z {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A)
      (huv : Þ b T q u = Þ b T q v)
      (d : ù b T q u ≤ ù b T q v) : u = v := by
    let e := ù b T q u
    let f := ù b T q v
    let c : u = (b + 2) ^ (f - e) * v := by
      let i : (b + 2) ^ f = (b + 2) ^ e * (b + 2) ^ (f - e) := by
        rw [← pow_add, aP d]
      let l : (b + 2) ^ e * u =
          (b + 2) ^ e * ((b + 2) ^ (f - e) * v) := by
        rw [Þ, show ù b T q u = e from rfl,
          Þ, show ù b T q v = f from rfl, i, ĉ] at huv
        exact huv
      exact ē (bC h) l
    by_cases g : e = f
    · simp_all
    · let p:= lt_of_le_of_ne d g
      let n : 2 ≤ (b + 2) ^ (f - e) := by grind
      let o : v < u := by
        let m := j v hv
        nlinarith
      exfalso
      apply t.q5 hv hu o
      refine ⟨(b + 2) ^ (f - e), ?_⟩
      simpa [î] using c
  grind
def ě (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  Ů (λ a ↦ 3 * a ≤ 2 * N) A
def Ç (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  Ů (λ a ↦ 2 * N < 3 * a) A
noncomputable def à (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ů (Þ 0 N 3) (ě A N))
@[simp] lemma bk {A} {N a} :
    a ∈ ě A N ↔ a ∈ A ∧ 3 * a ≤ 2 * N := by
  simp [ě]
@[simp] lemma ü {A} {N a} :
    a ∈ Ç A N ↔ a ∈ A ∧ 2 * N < 3 * a := by
  simp [Ç]
lemma ig (A) (N) :
    ě A N ∪ Ç A N = A := by
  ext a
  simp_all;grind
lemma iE (A) (N) :
    É (ě A N) (Ç A N) := by
  rw [Ë]
  intro a c b
  simp_all;omega
lemma dq (A) (N) :
    #(ě A N) + #(Ç A N) = #A := by
  rw [← Ó (iE A N), ig]
lemma f7 {A} {N} (c : Γ A)
    (b : A ⊆ À 1 N) :
    #(à A N) = #(ě A N) := by
  apply Ŝ.2
  apply aI (c.mono (Ä _ _))
  grind
lemma Ő {A} {N}
    (b : Γ A) (a : A ⊆ À 1 N) :
    #(à A N) + #(Ç A N) = #A := by
  rw [f7 b a, dq]
lemma ŧ {A} {N b} :
    b ∈ à A N ↔
      ∃ a ∈ A, 3 * a ≤ 2 * N ∧ Þ 0 N 3 a = b := by
  simp [à, ű, bk]
  tauto
lemma Ġ {A} {N}
    (k : Γ A) (c : A ⊆ À 1 N) :
    à A N ⊆ ŷ (À 1 N) N 1 3 2 3 := by
  intro b j
  obtain ⟨a, d, e, rfl⟩ := ŧ.1 j
  have h : 0 < a := k.q7 c d
  have f : N < 3 * Þ 0 N 3 a := ž (by omega) h
  have g : 3 * Þ 0 N 3 a ≤ 2 * N := by
    simpa using bd (b := 0) (T := N) (q := 3) (a := a)
      (by omega) h e
  apply Ē.2
  grind
lemma bx {A} {N b}
    (e : b ∈ à A N) :
    ∃ a ∈ A, 3 * a ≤ 2 * N ∧ a ∣ b := by
  obtain ⟨a, d, c, rfl⟩ := ŧ.1 e
  exact ⟨a, d, c, ź 0 N 3 a⟩
def Í (a d len : ℕ) : Ψ ℕ :=
  (ś len).image λ j ↦ a + d * j
@[simp] lemma Ü {a d len x} :
    x ∈ Í a d len ↔ ∃ j < len, a + d * j = x := by
  simp [Í]
lemma aB {a d len} (e : 0 < d) : #(Í a d len) = len := by
  let b : ă (λ j : ℕ ↦ a + d * j) (ś len) := by
    intro i g j f c
    exact ē e (bz c)
  rw [Í, Ŝ.2 b]
  simp
lemma cf {a len x} (g : 0 < x) (h : x ≤ len) :
    ∃ y ∈ Í a 1 len, x ∣ y := by
  by_cases d : x ∣ a
  · exact ⟨a, Ü.2 ⟨0, by omega, by simp⟩, d⟩
  · let r := a % x
    let j := x - r
    let f : r < x := by
      exact á _ g
    let c : 0 < r := by
      omega
    let b : j < len := by
      omega
    refine ⟨a + j, Ü.2 ⟨j, b, by simp⟩, ?_⟩
    refine ⟨a / x + 1, ?_⟩
    let e := dV a x
    rw [Ĥ, qD]
    omega
def ã (U : Ψ ℕ) (d : ℕ) : Prop :=
  ∃ r : Á d, ∀ x ∈ U, (x : Á d) = r
lemma dx {U V : Ψ ℕ} {d}
    (b : ã U d) (a : V ⊆ U) : ã V d := by
  let ⟨r, c⟩ := b
  exact ⟨r, λ x hx ↦ c x (a hx)⟩
lemma Ĩ {S T : Ψ ℕ} {d} (g : ř T)
    (b : ã (S + T) d) : ã S d := by
  let ⟨t, f⟩ := g
  let ⟨r, c⟩ := b
  refine ⟨r - (t : Á d), ?_⟩
  intro x e
  let a := c (x + t) (ç e f)
  push_cast at a
  rw [← a]
  abel
lemma bu {S T : Ψ ℕ} {d} (hS : ř S)
    (a : ã (S + T) d) : ã T d := by
  rw [Ħ] at a
  exact Ĩ hS a
def fw (S T : Ψ ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ Í a d (#S + #T - 1) ⊆ S + T ∧
    ã (S + T) d
def bn (S T : Ψ ℕ) : Prop :=
  #S + #T + min #S #T ≤ #(S + T) + 3 ∨ fw S T
lemma ay {S T}
    (hS : ř S) (g : ř T) : bn S T := by
  rcases a2.f6 hS g with b | hstruct
  · exact ê b
  · right
    let ⟨a, d, f, e, c⟩ := hstruct
    refine ⟨a, d, f, ?_, ?_⟩
    · simpa [Í, a2.Í] using e
    · simpa [ã, a2.ã] using c
lemma cm (S : Ψ ℕ) : bn S S := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · left
    simp
  · exact ay hS hS
def č (A : Ψ ℕ) (s : ℕ) : Ψ ℕ :=
  Ů (λ x ↦ s < x ∧ x ≤ 2 * s) A
@[simp] lemma ş {A} {s x} :
    x ∈ č A s ↔ x ∈ A ∧ s < x ∧ x ≤ 2 * s := by
  simp [č]
lemma jp {A} {s} (_hs : 0 < s) :
    ă (λ x : ℕ ↦ (x : Á s)) (č A s) := by
  intro x g y j e
  let i := (ş.1 g).2
  let h := (ş.1 j).2
  let b : x ≡ y [MOD s] := by
    exact (Ò x y s).1 e
  rcases le_total x y with c | c
  · obtain ⟨t, f⟩ := (ke c).1 b
    have d : s * t < s := by omega
    have a : t = 0 := by simp_all
    simpa [a] using f.symm
  · obtain ⟨t, f⟩ := (ke c).1 b.symm
    have d : s * t < s := by omega
    have a : t = 0 := by simp_all
    simpa [a] using f
lemma dt {A} {s}
    (z : Γ A) (t : s ∈ A) (u : 0 < s) :
    2 * #(č A s) ≤ s := by
  let _ : NeZero s := ⟨de u⟩
  let R:= (č A s).image λ x : ℕ ↦ (x : Á s)
  let a:= R.image λ r ↦ -r
  let d : #R = #(č A s) := by
    apply Ŝ.2
    exact jp u
  let b : #a = #R := by
    apply eC
    intro x y o
    exact neg_injective o
  let g : É R a := by
    rw [Ë]
    intro r k c
    simp only [a, ű] at c
    let ⟨q, h, m⟩ := c
    simp only [R, ű] at k h
    let ⟨x, v, p⟩ := k
    let ⟨y, w, n⟩ := h
    let f : ((x + y : ℕ) : Á s) = 0 := by
      rw [eG, p, n, ← m]
      simp
    let i : s ∣ x + y := by
      exact (â (x + y) s).1 f
    let l := ş.1 v
    let j := ş.1 w
    exact z.q6 t l.1 j.1 l.2.1 j.2.1 i
  let e : #(R ∪ a) ≤ s := by
    calc
      #(R ∪ a) ≤ #(aM : Ψ (Á s)) := by
        exact Å (subset_univ _)
      _ = s := by simp [aN]
  rw [Ó g, b, d] at e
  omega
lemma fX {A : Ψ ℕ} {N s}
    (n : Γ A) (g : A ⊆ À 1 N)
    (e : s ∈ A) (b : ∀ x ∈ A, s ≤ x) :
    2 * #A ≤ 2 + s + 2 * (N - 2 * s) := by
  let T := Ů (λ x ↦ 2 * s < x) A
  let a : A = {s} ∪ č A s ∪ T := by
    ext x
    simp [ĥ, al, ş, T, Ŋ]
    constructor <;> grind
  let k : #A ≤ 1 + #(č A s) + #T := by grind
  let d : 0 < s := by grind
  let i := dt n e d
  let f : T ⊆ À (2 * s + 1) N := by grind
  let j := ī f
  omega
lemma ic {A} {N s : ℕ}
    (j : Γ A) (b : A ⊆ À 1 N)
    (f : s ∈ A) (a : ∀ x ∈ A, s ≤ x)
    (c : 4 * N + 9 < 9 * s) :
    3 * #A ≤ N + 3 := by
  by_cases g : 2 * N < 3 * s
  · let e : A ⊆ À s N := by
      intro x h
      exact Ű.2 ⟨a x h, (Ű.1 (b h)).2⟩
    let k := ī e
    omega
  · let d := fX j b f a
    by_cases i : 2 * s ≤ N <;> omega
lemma jH {H : Ψ ℕ} {N d : ℕ}
    (i : H ⊆ À (2 * N / 3 + 1) N)
    (a : 2 * N + 12 ≤ 9 * #H) (p : 0 < d)
    (h : ã H d) : d = 1 := by
  let ⟨r, o⟩ := h
  let g := Û r i o
  let c : ř H := by
    rw [aO]
    intro e
    simp only [e, kd, mul_zero] at a
    omega
  let ⟨x, l⟩ := c
  let q:= (Ű.1 (i l)).1.trans (Ű.1 (i l)).2
  by_contra hd1
  let j : 2 ≤ d := by omega
  let ⟨k, n⟩ : ∃ k, #H = k + 1 := by intros;simp_all
  rw [n] at g a
  let f : d * k ≤ N - (2 * N / 3 + 1) := by
    grind
  let m : 2 * k ≤ N - (2 * N / 3 + 1) := by
    exact (ň (Õ k j) f)
  omega
lemma jJ {A H : Ψ ℕ} {N a len q : ℕ}
    (p : Γ A)
    (j : ∀ x ∈ H, x ∈ A ∧ 2 * N < 3 * x)
    (n : Í q 1 len ⊆ H + H)
    (r : a ∈ A) (e : 0 < a) (d : a ≤ len) (m : 3 * a ≤ 2 * N) : False := by
  obtain ⟨y, h, g⟩ := cf e d
  have k := n h
  simp [Ą] at k
  obtain ⟨b, o, c, l, rfl⟩ := k
  let f := j b o
  let i := j c l
  apply p.q6 r f.1 i.1
  · omega
  · omega
  · exact g
lemma ċ {A} {N} (a : A ⊆ À 1 N) :
    Ç A N ⊆ À (2 * N / 3 + 1) N := by
  intro x c
  let b := ü.1 c
  grind
lemma fZ {A} {N} (a : A ⊆ À 1 N) :
    3 * #(Ç A N) ≤ N + 2 := by
  let b := ī (ċ a)
  omega
lemma g3 {A} {N} (b : A ⊆ À 1 N) :
    3 * #(Ç A N + Ç A N) ≤ 2 * N + 2 := by
  let a : Ç A N + Ç A N ⊆
      À (4 * N / 3 + 1) (2 * N) := by
    intro z e
    simp only [Ą] at e
    obtain ⟨x, f, y, i, rfl⟩ := e
    have d := ü.1 f
    have c := ü.1 i
    have h := (Ű.1 (b d.1)).2
    let g := (Ű.1 (b c.1)).2
    apply Ű.2
    constructor <;> omega
  let j := ī a
  omega
lemma it {A : Ψ ℕ} {N}
    (β : Γ A) (b : A ⊆ À 1 N)
    (a : 2 * N + 12 ≤ 9 * #(Ç A N))
    (α : bn (Ç A N) (Ç A N)) :
    3 * #A ≤ N + 3 := by
  let H := Ç A N
  let g : ř H := by
    rw [aO]
    intro m
    simp only [H, m, kd, mul_zero] at a
    grind
  let o:= card_pos.2 g
  let h : ∀ x ∈ H, x ∈ A ∧ 2 * N < 3 * x := by
    intro x u
    exact ü.1 u
  rcases α with c | B
  · let v := g3 b
    simp [min_self] at c
    grind
  · let ⟨q, d, ε, δ, i⟩ := B
    have γ:= jH (ċ b) a ε (Ĩ g i)
    subst d
    have l : ř A := by grind
    let s := A.min' l
    let t:= A.min'_mem l
    let k : ∀ x ∈ A, s ≤ x := by
      intro x u
      exact A.min'_le x u
    let f := fZ b
    let ζ : 6 ≤ N := by grind
    let j : 4 * N + 9 < 9 * s := by
      by_contra hnot
      let w : 9 * s ≤ 4 * N + 9 := by omega
      let e : 3 * s ≤ 2 * N := by
        by_contra hnotcentral
        grind
      let y : s ≤ #H + #H - 1 := by
        let p : 4 * N + 9 < 9 * (#H + #H - 1) := by
          grind
        grind
      exact jJ β h δ t ((Ű.1 (b t)).1) y e
    exact ic β b t k j
lemma eY {A} {N}
    (c : Γ A) (b : A ⊆ À 1 N)
    (a : 2 * N + 12 ≤ 9 * #(Ç A N)) :
    3 * #A ≤ N + 3 :=
  it c b a (cm _)
lemma js {A C : Ψ ℕ} {N k : ℕ} {r : Á 12}
    (ξ : Γ A) (e : A ⊆ À 1 N)
    (f : N + 144 ≤ 6 * #(Ç A N))
    (ο : 0 < k) (D : C ⊆ à A N)
    (i : ∀ b ∈ C, k * b ∈ À (4 * N / 3 + 1) (2 * N))
    (s : ∀ b ∈ C, ((k * b : ℕ) : Á 12) = r) :
    3 * #(Ç A N) + 18 * #C ≤ N + 36 := by
  let H := Ç A N
  let L := 4 * N / 3 + 1
  let S := Ì (H + H) r
  let U := Ì (À L (2 * N)) r
  let α:= ċ e
  let c : H ⊆ À (2 * N / 3 + 1) (2 * N / 3 + (N - 2 * N / 3)) := by grind
  let d : (N - 2 * N / 3) + 12 ≤ 2 * #H := by grind
  let g := dR (q := 12) (by omega) c d r
  let β : ∀ b ∈ C, ∃ a ∈ A, a ≤ 2 * N / 3 ∧ a ∣ k * b := by
    intro b w
    let ⟨a, γ, ν, δ⟩ := bx (D w)
    exact ⟨a, γ, by omega, δ.mul_left k⟩
  let j : ∀ x ∈ H, x ∈ A ∧ 2 * N / 3 < x := by
    intro x t
    let l := ü.1 t
    exact ⟨l.1, by omega⟩
  let p : S ⊆ H + H := by
    exact Ä _ _
  let θ : C.image (λ b ↦ k * b) ⊆ U := by
    intro z n
    simp [ű] at n
    obtain ⟨b, w, rfl⟩ := n
    apply Ê.2
    exact ⟨i b w, s b w⟩
  have m : H + H ⊆ À L (2 * N) := by
    intro z n
    simp [Ą] at n
    obtain ⟨x, t, y, κ, rfl⟩ := n
    have l := ü.1 t
    have ζ := ü.1 κ
    have ι := (Ű.1 (e l.1)).2
    let μ := (Ű.1 (e ζ.1)).2
    apply Ű.2
    constructor <;> omega
  let η : S ⊆ U := by
    intro z n
    let u := Ê.1 n
    exact Ê.2 ⟨m u.1, u.2⟩
  let h := ŭ ο ξ β j p θ η
  let ε : U ⊆ À L (2 * N) := Ä _ _
  let o : ∀ x ∈ U, (x : Á 12) = r := by
    intro x t
    exact (Ê.1 t).2
  let v := Û r ε o
  grind
noncomputable def ú (A : Ψ ℕ) (N i : ℕ) : Ψ ℕ :=
  Ů (λ b ↦ 2 * b ≤ N ∧ b % 3 = i % 3) (à A N)
noncomputable def õ (A : Ψ ℕ) (N i : ℕ) : Ψ ℕ :=
  Ů (λ b ↦ N < 2 * b ∧ b % 4 = i % 4) (à A N)
@[simp] lemma bq {A} {N i b} :
    b ∈ ú A N i ↔
      b ∈ à A N ∧ 2 * b ≤ N ∧ b % 3 = i % 3 := by
  simp [ú]
@[simp] lemma bv {A} {N i b} :
    b ∈ õ A N i ↔
      b ∈ à A N ∧ N < 2 * b ∧ b % 4 = i % 4 := by
  simp [õ]
lemma jV {A} {N i}
    (h : Γ A) (c : A ⊆ À 1 N)
    (a : N + 144 ≤ 6 * #(Ç A N)) :
    3 * #(Ç A N) + 18 * #(õ A N i) ≤ N + 36 := by
  apply js h c a (k := 3) (r := (3 * i : Á 12))
  · omega
  · exact Ä _ _
  · intro b f
    let e := bv.1 f
    let j := Ē.1 (Ġ h c e.1)
    exact Ű.2 ⟨by omega, by omega⟩
  · intro b f
    let d := (bv.1 f).2.2
    let l : 3 * b ≡ 3 * i [MOD 12] := by
      let g : b ≡ i [MOD 4] := d
      simpa using g.mul_left' 3
    simpa [Nat.cast_mul] using (Ò (3 * b) (3 * i) 12).2 l
lemma Ÿ (S : Ψ ℕ) (q) (b : 0 < q) :
    (∑ i ∈ ś q, #(S.filter λ x ↦ x % q = i)) = #S := by
  let a : (S : Set ℕ).MapsTo (λ x ↦ x % q) (ś q) :=
    λ x _ ↦ Ō.2 (á x b)
  exact (card_eq_sum_card_fiberwise a).symm
lemma gY (A) (N) :
    #(à A N) =
      #(ú A N 0) + #(ú A N 1) +
      #(ú A N 2) + #(õ A N 0) +
      #(õ A N 1) + #(õ A N 2) +
      #(õ A N 3) := by
  let B := à A N
  let j := Ů (λ b ↦ 2 * b ≤ N) B
  let h := Ů (λ b ↦ N < 2 * b) B
  let q : #j + #h = #(à A N) := by
    simpa [j, h, B, not_le] using B.card_filter_add_card_filter_not (λ b ↦ 2*b ≤ N)
  let k : #(ú A N 0) + #(ú A N 1) +
      #(ú A N 2) = #j := by
    simpa [ú, j, B, qx, filter_filter, and_comm] using
      Ÿ j 3 (by decide)
  let w : #(õ A N 0) + #(õ A N 1) +
      #(õ A N 2) + #(õ A N 3) = #h := by
    simpa [õ, h, B, qx, filter_filter, and_comm] using
      Ÿ h 4 (by decide)
  omega
lemma c1 {A} {N i : ℕ}
    (e : Γ A) (b : A ⊆ À 1 N)
    (a : N + 144 ≤ 6 * #(Ç A N))
    (c : #(à A N) + 12 ≤ 6 * #(õ A N i)) :
    3 * #A ≤ N := by
  let f := jV (i := i) e b a
  let d := Ő e b
  omega
def ä (H : Ψ ℕ) (r : ℕ) : Ψ ℕ :=
  Ů (λ x ↦ x % 2 = r % 2) H
@[simp] lemma Ā {H} {r x} :
    x ∈ ä H r ↔ x ∈ H ∧ x % 2 = r % 2 := by
  simp [ä]
lemma ŏ (H) :
    #(ä H 0) + #(ä H 1) = #H := by
  simpa [qx, sum_range_zero, aY, ä] using
    Ÿ H 2 (by decide)
lemma fE (H) :
    ∃ r < 2, #H ≤ 2 * #(ä H r) := by
  let a := ŏ H
  grind
lemma fm {H : Ψ ℕ} {r z : ℕ}
    (c : z ∈ ä H r + ä H r) : 2 ∣ z := by
  simp only [Ą] at c
  obtain ⟨x, d, y, e, rfl⟩ := c
  simp_all;omega
lemma gX {O : Ψ ℕ} {N q d : ℕ}
    (i : O ⊆ À (2 * N / 3 + 1) N)
    (a : N + 144 ≤ 12 * #O)
    (ζ : 0 < d) (n : ã (O + O) d)
    (w : Í q d (#O + #O - 1) ⊆ O + O)
    (c : ∀ z ∈ O + O, 2 ∣ z) : d = 2 := by
  have m : ã O d := by
    have g : ř O := by
      rw [aO]
      intro β
      simp only [β, kd, mul_zero] at a
      omega
    exact Ĩ g n
  obtain ⟨r, δ⟩ := m
  have f := Û r i δ
  have b : 0 < #O := by omega
  have ε : 2 * N / 3 + 1 ≤ N := by
    obtain ⟨x, u⟩ := card_pos.1 b
    exact (Ű.1 (i u)).1.trans (Ű.1 (i u)).2
  have v : d ≤ 3 := by
    by_contra hnot
    have t : 4 ≤ d := by omega
    obtain ⟨k, γ⟩ : ∃ k, #O = k + 1 :=
      cB (de b)
    rw [γ] at f a
    have o : (N + d) - (2 * N / 3 + 1) =
        (N - (2 * N / 3 + 1)) + d := by omega
    rw [o, Ĥ, qD] at f
    have h : d * k ≤ N - (2 * N / 3 + 1) := by omega
    have s : 4 * k ≤ N - (2 * N / 3 + 1) :=
      (ň (Õ k t) h)
    omega
  have j : 1 < #O + #O - 1 := by omega
  have α : q ∈ O + O := w (Ü.2 ⟨0, by omega, by simp⟩)
  have p : q + d ∈ O + O := w (Ü.2 ⟨1, j, by simp⟩)
  grind
def Ě (k : ℕ) (S : Ψ ℕ) : Ψ ℕ :=
  S.image λ x ↦ k * x
@[simp] lemma Ź {k x} {S} :
    x ∈ Ě k S ↔ ∃ y ∈ S, k * y = x := by
  simp [Ě]
lemma hG {k} (b : 0 < k) (S) :
    #(Ě k S) = #S := by
  apply eC
  intro x y a
  exact ē b a
lemma ab {X Y : Ψ ℕ} {q : ℕ} {r s : Á q}
    (a : r ≠ s) (d : ∀ x ∈ X, (x : Á q) = r)
    (e : ∀ y ∈ Y, (y : Á q) = s) : É X Y := by
  rw [Ë]
  intro z b c
  exact a ((d z b).symm.trans (e z c))
noncomputable def œ (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  Ě 4 (ú A N 0) ∪
  Ě 4 (ú A N 1) ∪
  Ě 4 (ú A N 2) ∪
  Ě 3 (õ A N 2)
lemma gu (A : Ψ ℕ) (N : ℕ) :
    #(œ A N) =
      #(ú A N 0) + #(ú A N 1) +
      #(ú A N 2) + #(õ A N 2) := by
  let C := Ě 4 (ú A N 0)
  let k := Ě 4 (ú A N 1)
  let B := Ě 4 (ú A N 2)
  let E := Ě 3 (õ A N 2)
  have c (i : ℕ) (z : ℕ) (a : z ∈ Ě 4 (ú A N i)) :
      (z : Á 12) = (4 * i : ℕ) := by
    obtain ⟨b, m, rfl⟩ := Ź.1 a
    have e := (bq.1 m).2.2
    have p : 4 * b ≡ 4 * i [MOD 12] := by
      have h : b ≡ i [MOD 3] := e
      simpa using h.mul_left' 4
    exact (Ò (4 * b) (4 * i) 12).2 p
  have d (z : ℕ) (a : z ∈ Ě 3 (õ A N 2)) :
      (z : Á 12) = (6 : ℕ) := by
    obtain ⟨b, m, rfl⟩ := Ź.1 a
    have e := (bv.1 m).2.2
    have p : 3 * b ≡ 3 * 2 [MOD 12] := by
      have h : b ≡ 2 [MOD 4] := e
      simpa using h.mul_left' 3
    exact (Ò (3 * b) 6 12).2 (by simpa using p)
  let n : É C k := by
    apply ab (q := 12) (r := (0 : Á 12)) (s := (4 : Á 12))
    · decide
    · intro z a; simpa [C] using c 0 z a
    · intro z a; simpa [k] using c 1 z a
  let t : É C B := by
    apply ab (q := 12) (r := (0 : Á 12)) (s := (8 : Á 12))
    · decide
    · intro z a; simpa [C] using c 0 z a
    · intro z a; simpa [B] using c 2 z a
  let u : É k B := by
    apply ab (q := 12) (r := (4 : Á 12)) (s := (8 : Á 12))
    · decide
    · intro z a; simpa [k] using c 1 z a
    · intro z a; simpa [B] using c 2 z a
  let l : É C E := by
    apply ab (q := 12) (r := (0 : Á 12)) (s := (6 : Á 12))
    · decide
    · intro z a; simpa [C] using c 0 z a
    · omega
  let o : É k E := by
    apply ab (q := 12) (r := (4 : Á 12)) (s := (6 : Á 12))
    · decide
    · intro z a; simpa [k] using c 1 z a
    · omega
  let v : É B E := by
    apply ab (q := 12) (r := (8 : Á 12)) (s := (6 : Á 12))
    · decide
    · intro z a; simpa [B] using c 2 z a
    · omega
  let j : É (C ∪ k) B := by intros;simp_all
  let f : É (C ∪ k ∪ B) E := by intros;simp_all
  change #(C ∪ k ∪ B ∪ E) = _
  rw [Ó f, Ó j,
    Ó n]
  simp [C, k, B, E, hG]
lemma f9 {A} {N}
    (g : Γ A) (c : A ⊆ À 1 N) :
    œ A N ⊆ Ì (À (4 * N / 3 + 1) (2 * N)) (0 : Á 2) := by
  intro z d
  simp only [œ, ĥ] at d
  rcases d with ((d | d) | d) | d
  · obtain ⟨b, e, rfl⟩ := Ź.1 d
    have a := bq.1 e
    have f := Ē.1 (Ġ g c a.1)
    apply Ê.2
    constructor
    · exact Ű.2 ⟨by omega, by omega⟩
    · rw [â]
      exact ⟨2 * b, by omega⟩
  · obtain ⟨b, e, rfl⟩ := Ź.1 d
    have a := bq.1 e
    have f := Ē.1 (Ġ g c a.1)
    apply Ê.2
    constructor
    · exact Ű.2 ⟨by omega, by omega⟩
    · rw [â]
      exact ⟨2 * b, by omega⟩
  · obtain ⟨b, e, rfl⟩ := Ź.1 d
    have a := bq.1 e
    have f := Ē.1 (Ġ g c a.1)
    apply Ê.2
    constructor
    · exact Ű.2 ⟨by omega, by omega⟩
    · rw [â]
      exact ⟨2 * b, by omega⟩
  · obtain ⟨b, e, rfl⟩ := Ź.1 d
    have a := bv.1 e
    have f := Ē.1 (Ġ g c a.1)
    apply Ê.2
    constructor
    · exact Ű.2 ⟨by omega, by omega⟩
    · rw [â]
      rw [Ð]
      let h : b % 4 = 2 := by simpa using a.2.2
      omega
lemma gQ {A O} {N}
    (h : Γ A) (_hsub : A ⊆ À 1 N)
    (q : O ⊆ Ç A N) : É (œ A N) (O + O) := by
  let c : ∀ x ∈ Ç A N, x ∈ A ∧ 2 * N / 3 < x := by
    intro x r
    let p := ü.1 r
    exact ⟨p.1, by omega⟩
  let d : O + O ⊆ Ç A N + Ç A N := by
    exact Ś q q
  let g (k : ℕ) (C : Ψ ℕ) (v : C ⊆ à A N) :
      ∀ b ∈ C, ∃ a ∈ A, a ≤ 2 * N / 3 ∧ a ∣ k * b := by
    intro b t
    let ⟨a, j, s, m⟩ := bx (v t)
    exact ⟨a, j, by omega, m.mul_left k⟩
  let i := aE h
    (g 4 (ú A N 0) (Ä _ _)) c d
  let o := aE h
    (g 4 (ú A N 1) (Ä _ _)) c d
  let n := aE h
    (g 4 (ú A N 2) (Ä _ _)) c d
  let l := aE h
    (g 3 (õ A N 2) (Ä _ _)) c d
  rw [Ë]
  intro z e f
  simp only [œ, ĥ] at e
  rcases e with ((e | e) | e) | e
  · exact (Ë.1 i) e f
  · exact (Ë.1 o) e f
  · exact (Ë.1 n) e f
  · exact (Ë.1 l) e f
lemma f1 {A O : Ψ ℕ} {N}
    (a : A ⊆ À 1 N) (h : O ⊆ Ç A N)
    (b : ∀ z ∈ O + O, 2 ∣ z) :
    O + O ⊆ Ì (À (4 * N / 3 + 1) (2 * N)) (0 : Á 2) := by
  intro z f
  simp [Ą] at f
  obtain ⟨x, e, y, g, rfl⟩ := f
  have d := ü.1 (h e)
  have c := ü.1 (h g)
  have j := (Ű.1 (a d.1)).2
  let i := (Ű.1 (a c.1)).2
  apply Ê.2
  refine ⟨Ű.2 ⟨by omega, by omega⟩, ?_⟩
  rw [â]
  exact b (x + y) (ç e g)
lemma ib {A O : Ψ ℕ} {N : ℕ}
    (s : Γ A) (b : A ⊆ À 1 N)
    (m : N + 144 ≤ 6 * #(Ç A N))
    (t : O ⊆ Ç A N)
    (i : #(Ç A N) ≤ 2 * #O)
    (e : ∀ z ∈ O + O, 2 ∣ z)
    (j : 3 * #O ≤ #(O + O) + 3)
    (l : 6 * #(õ A N 0) < #(à A N) + 12)
    (h : 6 * #(õ A N 1) < #(à A N) + 12)
    (k : 6 * #(õ A N 3) < #(à A N) + 12) :
    3 * #A ≤ N := by
  let U := Ì (À (4 * N / 3 + 1) (2 * N)) (0 : Á 2)
  let d : É (œ A N) (O + O) :=
    gQ s b t
  let a := Ũ d (f9 s b) (f1 b t e)
  let q : U ⊆ À (4 * N / 3 + 1) (2 * N) := Ä _ _
  let f : ∀ z ∈ U, (z : Á 2) = (0 : Á 2) := by
    intro z u
    exact (Ê.1 u).2
  let g := Û (0 : Á 2) q f
  let n := gu A N
  let c := gY A N
  let o := Ő s b
  grind
def Ī (S : Ψ ℕ) (k : ℕ) : Ψ ℕ :=
  (S.filter λ z ↦ k ∣ z).image λ z ↦ z / k
@[simp] lemma Ľ {S} {k x} :
    x ∈ Ī S k ↔ ∃ z ∈ S, k ∣ z ∧ z / k = x := by
  simp [Ī, ű, Ŋ]
  constructor <;> tauto
lemma bh {S : Ψ ℕ} {k} (_hk : 0 < k) :
    #(Ī S k) = #(S.filter λ z ↦ k ∣ z) := by
  apply Ŝ.2
  intro x d y e c
  simp_all
lemma Ċ {S} {k x} (d : x ∈ Ī S k) :
    k * x ∈ S := by
  obtain ⟨z, c, b, rfl⟩ := Ľ.1 d
  rwa [Ŵ b]
lemma dT {q len k p e : ℕ} (w : 0 < p) (r : e < p)
    (d : k ∣ q + 2 * e) (c : k ∣ 2 * p) :
    len / p ≤ #((Í q 2 len).filter λ z ↦ k ∣ z) := by
  let I := ś (len / p)
  let f : ℕ → ℕ := λ t ↦ q + 2 * (e + p * t)
  let m : ă f I := by
    intro x γ y δ l
    dsimp [f] at l
    have j : e + p * x = e + p * y := ē (by omega) <|
      bz l
    have A : p * x = p * y := bz j
    exact ē w A
  let a : (ů f I) ⊆ (Í q 2 len).filter λ z ↦ k ∣ z := by
    intro z n
    simp [ű] at n
    obtain ⟨t, β, rfl⟩ := n
    have s : t < len / p := by simpa [I] using β
    have b : e + p * t < len := by
      have g : t + 1 ≤ len / p := by omega
      calc
        e + p * t < p + p * t := Nat.add_lt_add_right r (p * t)
        _ = p * (t + 1) := by ring
        _ ≤ len := (ň (È p g) (cC len p))
    apply Ŋ.2
    constructor
    · exact Ü.2 ⟨e + p * t, b, rfl⟩
    · let ⟨u, α⟩ := d
      let ⟨v, o⟩ := c
      refine ⟨u + v * t, ?_⟩
      calc
        q + 2 * (e + p * t) = (q + 2 * e) + (2 * p) * t := by ring
        _ = k * u + (k * v) * t := by rw [α, o]
        _ = k * (u + v * t) := by ring
  calc
    len / p = #I := by simp [I]
    _ = #(ů f I) := (Ŝ.2 m).symm
    _ ≤ _ := Å a
lemma f5 {q} (c : 2 ∣ q) :
    ∃ e < 2, 4 ∣ q + 2 * e := by
  rw [Ð] at c
  have b : q % 4 < 4 := á _ (by omega)
  have a : q % 2 = (q % 4) % 2 := by simp
  interval_cases h : q % 4 <;> simp at a
  · exact ⟨0, by omega, by rw [Ð, ý]; simp [h]⟩
  · omega
  · exact ⟨1, by omega, by rw [Ð, ý]; simp [h]⟩
  · omega
lemma gz (q) : ∃ e < 3, 3 ∣ q + 2 * e := by
  have a : q % 3 < 3 := á _ (by omega)
  interval_cases h : q % 3
  · exact ⟨0, by omega, by rw [Ð, ý]; simp [h]⟩
  · exact ⟨1, by omega, by rw [Ð, ý]; simp [h]⟩
  · exact ⟨2, by omega, by rw [Ð, ý]; simp [h]⟩
lemma ga {q len} (c : 2 ∣ q) :
    len / 2 ≤ #((Í q 2 len).filter λ z ↦ 4 ∣ z) := by
  let ⟨e, b, a⟩ := f5 c
  exact dT (by omega) b a (by norm_num)
lemma fy (q len) :
    len / 3 ≤ #((Í q 2 len).filter λ z ↦ 3 ∣ z) := by
  let ⟨e, b, a⟩ := gz q
  exact dT (by omega) b a (by norm_num)
lemma c9 {A H S : Ψ ℕ} {N k}
    (r : Γ A)
    (n : ∀ x ∈ H, x ∈ A ∧ 2 * N / 3 < x) (hS : S ⊆ H + H) :
    É (à A N) (Ī S k) := by
  rw [Ë]
  intro x l g
  let ⟨a, e, p, i⟩ := bx l
  let h:= Ċ g
  let d := hS h
  simp [Ą] at d
  let ⟨b, q, c, o, j⟩ := d
  let f := n b q
  let m := n c o
  apply r.q6 e f.1 m.1 (by omega) (by omega)
  grind
lemma i4 {A O : Ψ ℕ} {N q : ℕ}
    (Ε : Γ A) (ζ : A ⊆ À 1 N)
    (n : N + 144 ≤ 6 * #(Ç A N))
    (υ : 9 * #(Ç A N) < 2 * N + 12)
    (Η : O ⊆ Ç A N)
    (μ : #(Ç A N) ≤ 2 * #O)
    (κ : ∀ z ∈ O + O, 2 ∣ z)
    (σ : Í q 2 (#O + #O - 1) ⊆ O + O) :
    3 * #A ≤ N + 6 := by
  let H := Ç A N
  let Q := Í q 2 (#H - 1)
  let Α := Ī Q 3
  let Β := Ī Q 4
  let Δ := Α ∪ Β
  let R := Ì (H + H) (3 : Á 6)
  let D := Ī R 3
  let C := Δ ∪ D
  change N + 144 ≤ 6 * #H at n
  change 9 * #H < 2 * N + 12 at υ
  change O ⊆ H at Η
  change #H ≤ 2 * #O at μ
  let Ô : 24 ≤ #H := by
    omega
  have s : Q ⊆ O + O := by
    intro z Ζ
    obtain ⟨j, Υ, rfl⟩ := Ü.1 Ζ
    apply σ
    apply Ü.2
    exact ⟨j, by change j < #H - 1 at Υ; omega, rfl⟩
  let t:= ċ ζ
  let ν:= (ň s (Ś Η Η))
  let ψ : Q ⊆ À (4 * N / 3 + 1) (2 * N) := by
    intro z Ζ
    have B := ν Ζ
    simp [Ą] at B
    obtain ⟨x, δ, y, Ã, rfl⟩ := B
    have Ö := Ű.1 (t δ)
    have Î := Ű.1 (t Ã)
    exact Ű.2 ⟨by omega, by omega⟩
  let W : q ∈ Q := by
    apply Ü.2
    exact ⟨0, by omega, by simp⟩
  let τ:= κ q (s W)
  let Ñ : #Q = #H - 1 := by
    simpa [Q] using aB (a := q) (d := 2) (len := #H - 1) (by omega)
  let X : #H ≤ 2 * #Β + 2 := by
    let h := ga (q := q) (len := #H - 1) τ
    rw [← bh (S := Q) (k := 4) (by omega)] at h
    change (#H - 1) / 2 ≤ #Β at h
    omega
  let U : #H ≤ 3 * #Α + 3 := by
    let h := fy q (#H - 1)
    rw [← bh (S := Q) (k := 3) (by omega)] at h
    change (#H - 1) / 3 ≤ #Α at h
    omega
  let α : É Α Β := by
    rw [Ë]
    intro x l i
    let Τ:= Ċ l
    let Ξ:= Ċ i
    let ⟨j3, hj3, T⟩ := Ü.1 Τ
    let ⟨j4, hj4, P⟩ := Ü.1 Ξ
    let Ï := Ű.1 (ψ W)
    change j3 < #H - 1 at hj3
    change j4 < #H - 1 at hj4
    change q + 2 * j3 = 3 * x at T
    change q + 2 * j4 = 4 * x at P
    omega
  let Z : #Δ = #Α + #Β := by
    exact Ó α
  let m : H ⊆ À (2 * N / 3 + 1)
      (2 * N / 3 + (N - 2 * N / 3)) := by
    simpa [H, aP (by omega : 2 * N / 3 ≤ N)] using t
  let o : (N - 2 * N / 3) + 6 ≤ 2 * #H := by omega
  let θ := dR (q := 6) (by omega) m o
    (3 : Á 6)
  let Õ : #D = #R := by
    rw [bh (S := R) (k := 3) (by omega)]
    apply Ø cD
    ext z
    simp only [Ŋ]
    constructor
    · exact λ h ↦ h.1
    · intro V
      refine ⟨V, ?_⟩
      let f := (Ê.1 V).2
      let E : z % 6 = 3 :=
        (Ò z 3 6).1 f
      rw [Ð]
      let Æ : z % 3 = (z % 6) % 3 :=
        (e1 z (by omega : 3 ∣ 6)).symm
      omega
  let Y : É D Α := by
    rw [Ë]
    intro x w l
    let Ν:= Ċ w
    let Â:= Ċ l
    let f := (Ê.1 Ν).2
    let E : (3 * x) % 6 = 3 := by
      let Λ := (Ò (3 * x) 3 6).1 f
      exact Λ
    let Χ:= κ (3 * x) (s Â)
    rw [Ð] at Χ
    omega
  let K := Δ ∩ D
  let ε : K ⊆ Β := by
    intro x δ
    let ρ := b1.1 δ
    let c:= ρ.1
    change x ∈ Α ∪ Β at c
    simp [ĥ] at c
    rcases c with l | i
    · exact False.elim ((Ë.1 Y) ρ.2 l)
    · exact i
  let ο : K ⊆ D := by
    exact λ _ δ ↦ (b1.1 δ).2
  let Θ : K ⊆ Ì (À (4 * N / 9 + 1) (N / 2)) (1 : Á 2) := by
    intro x δ
    let i := ε δ
    let w := ο δ
    let Ι:= Ċ i
    let ω:= Ċ w
    let Κ := Ű.1 (ψ Ι)
    let g := (Ê.1 ω).1
    simp [Ą] at g
    let ⟨u, hu, v, hv, huv⟩ := g
    let Ο := Ű.1 (t hu)
    let Ρ := Ű.1 (t hv)
    let f := (Ê.1 ω).2
    let E : (3 * x) % 6 = 3 :=
      (Ò (3 * x) 3 6).1 f
    apply Ê.2
    constructor
    · apply Ű.2
      constructor <;> omega
    · let J : x % 2 = 1 := by omega
      exact (Ò x 1 2).2 J
  let G := Û (1 : Á 2)
    (hS := (ň Θ (Ä _ _))) (λ x δ ↦ (Ê.1 (Θ δ)).2)
  let M : #C + #K = #Δ + #D := by
    simpa [C, K] using Finset.card_union_add_card_inter Δ D
  let F : R ⊆ H + H := Ä _ _
  let p : ∀ x ∈ H, x ∈ A ∧ 2 * N / 3 < x := by
    intro x δ
    let ρ := ü.1 δ
    exact ⟨ρ.1, by omega⟩
  let γ := c9 (k := 3) Ε p ν
  let β := c9 (k := 4) Ε p ν
  let η := c9 (k := 3) Ε p F
  let ι : É (à A N) C := by
    rw [Ë]
    intro x L r
    change x ∈ Δ ∪ D at r
    simp [ĥ] at r
    rcases r with c | w
    · change x ∈ Α ∪ Β at c
      simp [ĥ] at c
      rcases c with l | i
      · exact (Ë.1 γ) L l
      · exact (Ë.1 β) L i
    · exact (Ë.1 η) L w
  let Μ : C ⊆ À (N / 3 + 1) (2 * N / 3) := by
    intro x r
    change x ∈ Δ ∪ D at r
    simp [ĥ] at r
    rcases r with c | w
    · change x ∈ Α ∪ Β at c
      simp [ĥ] at c
      rcases c with l | i
      · let Ù := Ű.1 (ψ (Ċ l))
        exact Ű.2 ⟨by omega, by omega⟩
      · let Κ := Ű.1 (ψ (Ċ i))
        exact Ű.2 ⟨by omega, by omega⟩
    · let ω := Ċ w
      let g := (Ê.1 ω).1
      simp [Ą] at g
      let ⟨u, hu, v, hv, huv⟩ := g
      let Ο := Ű.1 (t hu)
      let Ρ := Ű.1 (t hv)
      exact Ű.2 ⟨by omega, by omega⟩
  let Å : à A N ⊆ À (N / 3 + 1) (2 * N / 3) := by
    intro b Φ
    let È := Ē.1 (Ġ Ε ζ Φ)
    exact Ű.2 ⟨by omega, by omega⟩
  let e := Ũ ι Å Μ
  let ξ := ī (S := À (N / 3 + 1) (2 * N / 3))
    (subset_rfl)
  let χ := Ő Ε ζ
  change #(à A N) + #H = #A at χ
  change 2 * #H ≤ 6 * (#R + 1) at θ
  change 2 * #K ≤ (N / 2 + 2) - (4 * N / 9 + 1) at G
  change #(à A N) + #C ≤
    #(À (N / 3 + 1) (2 * N / 3)) at e
  omega
lemma gT {A} {N}
    (o : Γ A) (b : A ⊆ À 1 N)
    (a : N + 144 ≤ 6 * #(Ç A N))
    (l : 9 * #(Ç A N) < 2 * N + 12)
    (s : ∀ r < 2,
      bn (ä (Ç A N) r) (ä (Ç A N) r)) :
    3 * #A ≤ N + 6 := by
  let ⟨r, y, h⟩ := fE (Ç A N)
  let O := ä (Ç A N) r
  let p : O ⊆ Ç A N := Ä _ _
  let c : #(Ç A N) ≤ 2 * #O := h
  let e : ∀ z ∈ O + O, 2 ∣ z := by
    intro z x
    exact fm x
  rcases s r y with m | B
  · let f : 3 * #O ≤ #(O + O) + 3 := by
      grind
    by_cases i : #(à A N) + 12 ≤
        6 * #(õ A N 0)
    · exact (c1 o b a i).trans
        (aR N 6)
    by_cases j : #(à A N) + 12 ≤
        6 * #(õ A N 1)
    · exact (c1 o b a j).trans
        (aR N 6)
    by_cases k : #(à A N) + 12 ≤
        6 * #(õ A N 3)
    · exact (c1 o b a k).trans
        (aR N 6)
    exact (ib o b a p c e f
      (by omega) (by omega) (by omega)).trans (aR N 6)
  · let ⟨q, d, w, u, n⟩ := B
    let t : O ⊆ À (2 * N / 3 + 1) N :=
      (ň p (ċ b))
    have g : N + 144 ≤ 12 * #O := by omega
    have v := gX t g w n u e
    subst d
    exact i4 o b a l p c e u
lemma gO {A} {N}
    (d : Γ A) (c : A ⊆ À 1 N)
    (a : N + 144 ≤ 6 * #(Ç A N))
    (b : 9 * #(Ç A N) < 2 * N + 12) :
    3 * #A ≤ N + 6 :=
  gT d c a b λ _ _ ↦ cm _
def ą (C N : ℕ) (A : Ψ ℕ) : Prop :=
  3 * #A ≤ N + C
def Ń (A : Ψ ℕ) (N a : ℕ) : Ψ ℕ :=
  Ů (λ x ↦ x ≤ N - a) A
def ũ (A : Ψ ℕ) (N a : ℕ) : Ψ ℕ :=
  Ů (λ x ↦ N - a < x) A
@[simp] lemma bP {A} {N a x} :
    x ∈ Ń A N a ↔ x ∈ A ∧ x ≤ N - a := by
  simp [Ń]
@[simp] lemma c3 {A} {N a x} :
    x ∈ ũ A N a ↔ x ∈ A ∧ N - a < x := by
  simp [ũ]
lemma iP (A) (N a) :
    #(Ń A N a) + #(ũ A N a) = #A := by
  let P := Ń A N a
  let T := ũ A N a
  let c : É P T := by
    rw [Ë]
    intro x d e
    let g := bP.1 d
    let i := c3.1 e
    omega
  let b : P ∪ T = A := by
    ext x
    simp [P, T, ĥ, bP, c3]
    constructor
    · tauto
    · grind
  rw [← Ó c, b]
lemma f0 {A} {N a}
    (b : A ⊆ À 1 N) : Ń A N a ⊆ À 1 (N - a) := by
  intro x d
  let c := bP.1 d
  grind
lemma jU {A} {N a}
    (b : Γ A) : Γ (Ń A N a) :=
  b.mono (Ä _ _)
lemma gj {A} {N a C : ℕ}
    (_ha : 0 < a) (f : a ≤ N)
    (b : ¬ ą C N A)
    (c : ą C (N - a) (Ń A N a)) :
    a < 3 * #(ũ A N a) := by
  by_contra hnot
  let e := iP A N a
  apply b
  change 3 * #A ≤ N + C
  change 3 * #(Ń A N a) ≤ N - a + C at c
  omega
def ô (A : Ψ ℕ) (N k ell : ℕ) : Ψ ℕ :=
  Ů (λ x ↦ k ∣ x ∧ ell * x ≤ N) A
@[simp] lemma į {A} {N k ell x} :
    x ∈ ô A N k ell ↔ x ∈ A ∧ k ∣ x ∧ ell * x ≤ N := by
  simp [ô]
lemma jk {A} {N k ell} (_hk : 0 < k) :
    #((ô A N k ell).image λ x ↦ x / k) =
      #(ô A N k ell) := by
  apply Ŝ.2
  intro x d y e c
  simp_all
lemma dn {A} {N k ell}
    (h : 0 < k) (e : 0 < ell) (d : A ⊆ À 1 N) :
    (ů (λ x ↦ x / k) (ô A N k ell)) ⊆
      À 1 (N / (k * ell)) := by
  intro y f
  simp only [ű] at f
  obtain ⟨x, g, rfl⟩ := f
  have a := į.1 g
  have b:= Ŵ a.2.1
  apply Ű.2
  constructor
  · grind
  · apply (aQ (by positivity : 0 < k * ell)).2
    calc
      x / k * (k * ell) = ell * (k * (x / k)) := by ring
      _ = ell * x := by rw [b]
      _ ≤ N := a.2.2
lemma dk {A} {N k ell}
    (b : 0 < k) (c : Γ A) :
    Γ
      ((ô A N k ell).image λ x ↦ x / k) := by
  apply (c.mono (Ä _ _)).q8 b
  grind
lemma bi {A} {N k ell C}
    (c : 0 < k) (_hell : 0 < ell) (_hP : Γ A)
    (_hsub : A ⊆ À 1 N)
    (b : ą C (N / (k * ell))
      ((ô A N k ell).image λ x ↦ x / k)) :
    3 * #(ô A N k ell) ≤ N / (k * ell) + C := by
  let D := ô A N k ell
  let a : #(D.image λ x ↦ x / k) = #D := jk c
  rw [← a]
  exact b
def Æ (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  ŷ A N 1 2 1 1
def ï (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  ŷ A N 1 2 2 3
def Â (A : Ψ ℕ) (N r : ℕ) : Ψ ℕ :=
  Ů (λ x ↦ x % 3 = r % 3) (Æ A N)
@[simp] lemma ñ {A} {N x} :
    x ∈ Æ A N ↔ x ∈ A ∧ N < 2 * x ∧ x ≤ N := by
  simp [Æ]
@[simp] lemma ħ {A} {N x} :
    x ∈ ï A N ↔ x ∈ A ∧ N < 2 * x ∧ 3 * x ≤ 2 * N := by
  simp [ï]
@[simp] lemma æ {A} {N r x} :
    x ∈ Â A N r ↔
      x ∈ Æ A N ∧ x % 3 = r % 3 := by
  simp [Â]
lemma Ď {A} {N} (a : A ⊆ À 1 N) :
    Æ A N ⊆ À (N / 2 + 1) N := by
  intro x c
  simp_all;omega
lemma jZ {A} {N}
    (a : A ⊆ À 1 N) :
    ũ A N ((N + 1) / 2) = Æ A N := by
  ext x
  simp [c3, ñ]
  grind
lemma š {A} {N}
    (b : A ⊆ À 1 N) :
    #(ï A N) + #(Ç A N) = #(Æ A N) := by
  let c : É (ï A N) (Ç A N) := by
    rw [Ë]
    intro x d e
    let g := ħ.1 d
    let i := ü.1 e
    omega
  let a : ï A N ∪ Ç A N = Æ A N := by
    ext x
    simp [ĥ, ħ, ü, ñ]
    constructor <;> grind
  rw [← Ó c, a]
lemma ŝ (A) (N) :
    #(Â A N 0) + #(Â A N 1) +
      #(Â A N 2) = #(Æ A N) := by
  simpa [qx, sum_range_zero, aY, Â] using
    Ÿ (Æ A N) 3 (by decide)
def é (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  Ī (Ì (Æ A N + Æ A N) (0 : Á 3)) 3
lemma b8 (A) (N) :
    #(é A N) =
      #(Ì (Æ A N + Æ A N) (0 : Á 3)) := by
  let R := Ì (Æ A N + Æ A N) (0 : Á 3)
  change #(Ī R 3) = #R
  rw [bh (S := R) (k := 3) (by omega)]
  apply Ø cD
  ext z
  simp only [Ŋ]
  constructor
  · exact λ h ↦ h.1
  · intro b
    refine ⟨b, ?_⟩
    let a := (Ê.1 b).2
    rw [â] at a
    exact a
lemma Ţ {A} {N}
    (a : A ⊆ À 1 N) :
    é A N ⊆ À (N / 3 + 1) (2 * N / 3) := by
  intro x e
  let b := (Ê.1 (Ċ e)).1
  simp only [Ą] at b
  let ⟨u, h, v, f, i⟩ := b
  let d := ñ.1 h
  let c := ñ.1 f
  exact Ű.2 ⟨by omega, by omega⟩
lemma ae {A} {N}
    (q : Γ A) (c : A ⊆ À 1 N) :
    É (à A N) (é A N) := by
  rw [Ë]
  intro b h o
  let ⟨a, f, z, g⟩ := bx h
  let v := Ē.1 (Ġ q c h)
  let e : 0 < b := by omega
  let m:= q.q7 c f
  let k:= qc e g
  let d := (Ê.1 (Ċ o)).1
  simp only [Ą] at d
  let ⟨x, r, y, u, p⟩ := d
  let j := ñ.1 r
  let i := ñ.1 u
  let s := (Ű.1 (c j.1)).2
  let w := (Ű.1 (c i.1)).2
  by_cases n : a < x
  · by_cases l : a < y
    · apply q.q6 f j.1 i.1 n l
      rw [p]
      exact g.mul_left 3
    · have : x > N := by omega
      omega
  · omega
lemma bw {A : Ψ ℕ} {N : ℕ}
    (c : Γ A) (a : A ⊆ À 1 N) :
    #(à A N) + #(é A N) ≤
      #(À (N / 3 + 1) (2 * N / 3)) := by
  apply Ũ
    (ae c a)
  · intro b e
    let d := Ē.1 (Ġ c a e)
    exact Ű.2 ⟨by omega, by omega⟩
  · exact Ţ a
lemma jX {A} {N}
    (f : (ř (Â A N 1)))
    (j : (ř (Â A N 2))) :
    2 * #(Æ A N) ≤
      3 * (#(Ì (Æ A N + Æ A N) (0 : Á 3)) + 1) := by
  let V := Æ A N
  let B := Â A N 0
  let D := Â A N 1
  let C := Â A N 2
  let R := Ì (V + V) (0 : Á 3)
  change 2 * #V ≤ 3 * (#R + 1)
  change (ř D) at f
  change (ř C) at j
  have b := ŝ A N
  change #B + #D + #C = #V at b
  have h : D + C ⊆ R := by
    intro z q
    simp [Ą] at q
    obtain ⟨x, t, y, u, rfl⟩ := q
    have d := æ.1 t
    have c := æ.1 u
    apply Ê.2
    constructor
    · exact ç d.1 c.1
    · have n : (x : Á 3) = 1 := by
        apply (Ò x 1 3).2
        change x % 3 = 1 % 3
        simpa using d.2
      have k : (y : Á 3) = 2 := by
        apply (Ò y 2 3).2
        change y % 3 = 2 % 3
        simpa using c.2
      push_cast
      rw [n, k]
      decide
  have m := ĝ f j
  have v : #D + #C ≤ #R + 1 := by
    change #D + #C - 1 ≤ #(D + C) at m
    have a:= Å h
    have i:= card_pos.2 f
    have s:= card_pos.2 j
    omega
  by_cases l : 3 * #B < #V
  · omega
  · have o : ř B := by
      rw [aO]
      intro g
      have i:= card_pos.2 f
      simp only [g, kd, mul_zero] at l b
      omega
    have e : B + B ⊆ R := by
      intro z q
      simp [Ą] at q
      obtain ⟨x, t, y, u, rfl⟩ := q
      have d := æ.1 t
      have c := æ.1 u
      apply Ê.2
      constructor
      · exact ç d.1 c.1
      · have n : (x : Á 3) = 0 := by
          apply (Ò x 0 3).2
          change x % 3 = 0 % 3
          simpa using d.2
        have k : (y : Á 3) = 0 := by
          apply (Ò y 0 3).2
          change y % 3 = 0 % 3
          simpa using c.2
        push_cast
        rw [n, k]
        rfl
    have p := ĝ o o
    have w : 2 * #B ≤ #R + 1 := by
      change #B + #B - 1 ≤ #(B + B) at p
      have a:= Å e
      have r:= card_pos.2 o
      omega
    omega
lemma fY {A} {N}
    (a : (ř (Â A N 1)))
    (b : (ř (Â A N 2))) :
    2 * #(Æ A N) ≤ 3 * (#(é A N) + 1) := by
  rw [b8]
  exact jX a b
lemma iI {A} {N}
    (h : Γ A) (a : A ⊆ À 1 N)
    (f : (ř (Â A N 1)))
    (d : (ř (Â A N 2)))
    (i : #(Ç A N) + 3 ≤ 2 * #(ï A N)) :
    3 * #A ≤ N + 2 := by
  let b := š a
  let k := fY f d
  let j : #(Ç A N) ≤ #(é A N) := by
    omega
  let e := bw h a
  let g : 3 * #(À (N / 3 + 1) (2 * N / 3)) ≤ N + 2 := by
    simp
    omega
  let c := Ő h a
  omega
def Ô (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  Ů (λ a ↦ 2 * a ≤ N) A
noncomputable def ac (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ů (Þ 0 N 4) (Ô A N))
@[simp] lemma Ö {A} {N a} :
    a ∈ Ô A N ↔ a ∈ A ∧ 2 * a ≤ N := by
  simp [Ô]
lemma ds {A} {N b} :
    b ∈ ac A N ↔
      ∃ a ∈ A, 2 * a ≤ N ∧ Þ 0 N 4 a = b := by
  simp [ac, ű, Ö]
  tauto
lemma gp {A} {N}
    (i : Γ A) (d : A ⊆ À 1 N) :
    ac A N ⊆ À (N / 4 + 1) (N / 2) := by
  intro b g
  obtain ⟨a, e, f, rfl⟩ := ds.1 g
  have c := i.q7 d e
  have h := ž (b := 0) (T := N) (q := 4) (by omega) c
  have j := bd (b := 0) (T := N) (q := 4) (by omega) c (by omega)
  grind
lemma bp {A} {N b} (e : b ∈ ac A N) :
    ∃ a ∈ A, 2 * a ≤ N ∧ a ∣ b := by
  obtain ⟨a, c, d, rfl⟩ := ds.1 e
  exact ⟨a, c, d, ź 0 N 4 a⟩
lemma eo {T q a} (f : Þ 0 T q a % 2 = 1) :
    Þ 0 T q a = a := by
  by_cases e : ù 0 T q a = 0
  · simp [Þ, e]
  · let b:= ag e
    let c : 2 ∣ 2 ^ ù 0 T q a := by grind
    let d : 2 ∣ Þ 0 T q a := by
      rw [Þ]
      exact dvd_mul_of_dvd_left c a
    rw [Ð] at d
    omega
def Î (H : Ψ ℕ) (r : ℕ) : Ψ ℕ :=
  Ů (λ x ↦ x % 4 = r % 4) H
@[simp] lemma ó {H} {r x} :
    x ∈ Î H r ↔ x ∈ H ∧ x % 4 = r % 4 := by
  simp [Î]
lemma aC (H) :
    #(Î H 1) + #(Î H 3) =
      #(ä H 1) := by
  let b : É (Î H 1) (Î H 3) := by
    rw [Ë]
    intro x d c
    let g := (ó.1 d).2
    let h := (ó.1 c).2
    omega
  let a : Î H 1 ∪ Î H 3 = ä H 1 := by
    ext x
    simp [ĥ, ó, Ā]
    constructor
    · rintro (f | f)
      · exact ⟨f.1, by omega⟩
      · exact ⟨f.1, by omega⟩
    · grind
  rw [← Ó b, a]
def ā (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  Ì (Ç A N + Ç A N) (0 : Á 4)
lemma Ŗ {A} {N}
    (c : A ⊆ À 1 N) :
    #(Ô A N) + #(Æ A N) = #A := by
  let b : É (Ô A N) (Æ A N) := by
    rw [Ë]
    intro x f e
    let i := Ö.1 f
    let h := ñ.1 e
    omega
  let a : Ô A N ∪ Æ A N = A := by
    ext x
    simp [ĥ, Ö, ñ]
    constructor
    · tauto
    · grind
  rw [← Ó b, a]
lemma k0 {A} {N}
    (o : Γ A) (a : A ⊆ À 1 N)
    (f : #(Æ A N) ≤
      3 * #(Â A N 0))
    (b : 3 * #(Â A N 0) ≤
      #(Â A N 0 + Â A N 0) + 3) :
    3 * #A ≤ N + 11 := by
  let V := Æ A N
  let q := Â A N 0
  let R := Ì (V + V) (0 : Á 3)
  let Q := é A N
  let B := à A N
  let H := Ç A N
  have l : q + q ⊆ R := by
    intro z s
    obtain ⟨x, p, y, r, rfl⟩ := Ą.1 s
    have g := æ.1 p
    have e := æ.1 r
    apply Ê.2
    constructor
    · exact ç g.1 e.1
    · have j : (x : Á 3) = 0 := by
        apply (â x 3).2
        rw [Ð]
        simpa using g.2
      have i : (y : Á 3) = 0 := by
        apply (â y 3).2
        rw [Ð]
        simpa using e.2
      push_cast
      rw [j, i]
      rfl
  have h : 3 * #q ≤ #R + 3 := by
    have t := Å l
    grind
  have c := b8 A N
  have d := bw o a
  have n : 3 * #(À (N / 3 + 1) (2 * N / 3)) ≤ N + 2 := by
    simp
    grind
  have m := Ő o a
  have k := š a
  grind
lemma g4 {A} {N}
    (n : Γ A) (d : A ⊆ À 1 N)
    (a :
      #(Â A N 1) + #(Â A N 2) +
        min #(Â A N 1) #(Â A N 2) ≤
          #(Â A N 1 + Â A N 2) + 3)
    (c : #(Ç A N) + 3 ≤
      #(Â A N 1) + #(Â A N 2) +
        min #(Â A N 1) #(Â A N 2)) :
    3 * #A ≤ N + 2 := by
  let C := Â A N 1
  let D := Â A N 2
  let R := Ì (Æ A N + Æ A N) (0 : Á 3)
  let Q := é A N
  let B := à A N
  let H := Ç A N
  have l : C + D ⊆ R := by
    intro z q
    obtain ⟨x, o, y, r, rfl⟩ := Ą.1 q
    have g := æ.1 o
    have f := æ.1 r
    apply Ê.2
    constructor
    · exact ç g.1 f.1
    · have j : (x : Á 3) = 1 := by
        apply (Ò x 1 3).2
        change x % 3 = 1 % 3
        simpa using g.2
      have i : (y : Á 3) = 2 := by
        apply (Ò y 2 3).2
        change y % 3 = 2 % 3
        simpa using f.2
      push_cast
      rw [j, i]
      decide
  have h:= Å l
  have b := b8 A N
  change #Q = #R at b
  change #C + #D + min #C #D ≤
    #(C + D) + 3 at a
  change #H + 3 ≤
    #C + #D + min #C #D at c
  have e := bw n d
  change #B + #Q ≤ #(À (N / 3 + 1) (2 * N / 3)) at e
  have k := Ő n d
  change #B + #H = #A at k
  have m : 3 * #(À (N / 3 + 1) (2 * N / 3)) ≤ N + 2 := by
    simp
    omega
  omega
lemma cX {U : Ψ ℕ} {N q r : ℕ}
    (w : 0 < q) (h : Ĝ 3 q)
    (u : U ⊆ À (N / 2 + 1) N)
    (b : ∀ x ∈ U, x % 3 = r % 3)
    (d : N / 6 + q + 1 ≤ 2 * #U) (a : Á q) :
    2 * #U ≤ q * (#(Ì (U + U) a) + 1) := by
  apply d2 w a (D := N / 6 + q + 1) ?_ d
  intro i
  let F := Ì U i
  by_cases t : ř F
  · let ⟨x, m⟩ := t
    let o := Ê.1 m
    let l : F ⊆ À (N / 2 + 1) N := (ň (Ä _ _) u)
    let g : ∀ y ∈ F, (y : Á (3 * q)) = (x : Á (3 * q)) := by
      intro y n
      let s := Ê.1 n
      apply (Ò y x (3 * q)).2
      apply (qf h).1
      constructor
      · change y % 3 = x % 3
        rw [b y s.1, b x o.1]
      · exact (Ò y x q).1 (s.2.trans o.2.symm)
    let f := Û (x : Á (3 * q)) l g
    change 3 * q * #F ≤ (N + 3 * q) - (N / 2 + 1) at f
    change q * #F < N / 6 + q + 1
    by_contra hn
    let e : N / 6 + q + 1 ≤ q * #F := by omega
    let c := È 3 e
    let j : 3 * (q * #F) = 3 * q * #F := by ring
    rw [j] at c
    omega
  · let k:= Ķ.1 t
    simp [F, k]
noncomputable def ë (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ů (Þ 0 N 4) ((Ô A N).filter λ x ↦ x % 3 ≠ 0))
noncomputable def Č (A : Ψ ℕ) (N r : ℕ) : Ψ ℕ :=
  Ů (λ x ↦ x % 3 = r % 3) (ë A N)
@[simp] lemma ė {A} {N r x} :
    x ∈ Č A N r ↔
      x ∈ ë A N ∧ x % 3 = r % 3 := by
  simp [Č]
lemma ba {A} {N}
    (b : Γ A) (a : A ⊆ À 1 N) :
    #(ë A N) =
      #((Ô A N).filter λ x ↦ x % 3 ≠ 0) := by
  apply Ŝ.2
  apply aI (b.mono (ň (Ä _ _) (Ä _ _)))
  grind
lemma aG (A) (N) :
    ë A N ⊆ ac A N := by
  intro z a
  simp [ë, ac, ű] at a ⊢
  grind
lemma bU {A : Ψ ℕ} {N z : ℕ}
    (b : z ∈ ë A N) : ¬ 3 ∣ z := by
  simp [ë, ű] at b
  obtain ⟨x, d, rfl⟩ := b
  have a : ¬ 3 ∣ x := by grind
  intro c
  rw [Þ] at c
  rcases (show qJ 3 by norm_num).dvd_mul.1 c with e | j
  · have : 3 ∣ 2 := (show qJ 3 by norm_num).dvd_of_dvd_pow e
    norm_num at this
  · exact a j
lemma es {A} {N} :
    #(Č A N 1) +
      #(Č A N 2) = #(ë A N) := by
  let C := ë A N
  let k := Č A N 1
  let q := Č A N 2
  have b : É k q := by
    rw [Ë]
    intro z c d
    have i := (ė.1 c).2
    have j := (ė.1 d).2
    omega
  have a : k ∪ q = C := by
    ext z
    simp [k, q, C, ĥ, ė]
    constructor
    · tauto
    · intro f
      have e := á z (by omega : 0 < 3)
      have g := bU f
      rw [Ð] at g
      interval_cases z % 3 <;> simp_all
  rw [← Ó b, a]
lemma aA {A} {N}
    (b : Γ A) (a : A ⊆ À 1 N) :
    ë A N ⊆ À (N / 4 + 1) (N / 2) :=
  (ň (aG A N) (gp b a))
lemma bX {A U B : Ψ ℕ} {N r : ℕ}
    (η : Γ A) (g : A ⊆ À 1 N)
    (δ : U ⊆ Æ A N) (c : ∀ x ∈ U, x % 3 = r % 3)
    (ε : B ⊆ ë A N)
    (d : ∀ b ∈ B, b % 3 = (2 * r) % 3)
    (f : N / 6 + 5 ≤ 2 * #U) :
    12 * #B + 6 * #U ≤ N + 24 := by
  let S := Ì (U + U) (0 : Á 4)
  let e := 4 * ((2 * r) % 3)
  let W := Ì (À (N + 1) (2 * N)) (e : Á 12)
  have i : U ⊆ À (N / 2 + 1) N := (ň δ (Ď g))
  have ο := cX (q := 4) (r := r)
    (by omega) (by norm_num) i c f (0 : Á 4)
  have l : ∀ b ∈ B, ∃ a ∈ A, a ≤ N / 2 ∧ a ∣ 4 * b := by
    intro b s
    obtain ⟨a, υ, ρ, w⟩ := bp
      (aG A N (ε s))
    exact ⟨a, υ, by omega, w.mul_left 4⟩
  have β : ∀ x ∈ U, x ∈ A ∧ N / 2 < x := by
    intro x p
    have α := ñ.1 (δ p)
    exact ⟨α.1, by omega⟩
  have j : S ⊆ U + U := Ä _ _
  have v : (ů (λ b ↦ 4 * b) B) ⊆ W := by
    intro z o
    obtain ⟨b, s, rfl⟩ := ű.1 o
    have κ := Ű.1 (aA η g
      (ε s))
    have σ := d b s
    apply Ê.2
    constructor
    · exact Ű.2 ⟨by omega, by omega⟩
    · apply (Ų (4 * b) e 12).2
      apply (qf (by norm_num : Ĝ 3 4)).1
      constructor <;> change _ % _ = _ % _ <;> omega
  have u : S ⊆ W := by
    intro z o
    have m := Ê.1 o
    obtain ⟨x, p, y, ζ, rfl⟩ := Ą.1 m.1
    have θ := Ű.1 (i p)
    have μ := Ű.1 (i ζ)
    have ι := c x p
    have ξ := c y ζ
    apply Ê.2
    constructor
    · exact Ű.2 ⟨by omega, by omega⟩
    · apply (Ų (x + y) e 12).2
      have τ := (â (x + y) 4).1 m.2
      rw [Ð] at τ
      apply (qf (by norm_num : Ĝ 3 4)).1
      constructor <;> change _ % _ = _ % _ <;> omega
  have ν := ŭ (k := 4) (t := N / 2) (by omega) η l β j v u
  have γ : W ⊆ À (N + 1) (2 * N) := Ä _ _
  have h : ∀ z ∈ W, (z : Á 12) = (e : Á 12) := by
    intro z o
    exact (Ê.1 o).2
  have n := Û (e : Á 12) γ h
  change 2 * #U ≤ 4 * (#S + 1) at ο
  omega
lemma el {A U B : Ψ ℕ} {N r M : ℕ} (τ : 2 * N ≤ M)
    (ε : Γ A) (g : A ⊆ À 1 N)
    (β : U ⊆ Æ A N) (c : ∀ x ∈ U, x % 3 = r % 3)
    (γ : B ⊆ ë A N)
    (d : ∀ b ∈ B, b % 3 = r % 3)
    (h : ∀ b ∈ B, 5 * b ≤ M)
    (f : N / 6 + 6 ≤ 2 * #U) :
    15 * #B + 6 * #U + N ≤ M + 30 := by
  let S := Ì (U + U) (0 : Á 5)
  let e := 5 * (r % 3)
  let W := Ì (À (N + 1) M) (e : Á 15)
  have i:= (ň β (Ď g))
  have ν := cX (q := 5) (r := r)
    (by omega) (by norm_num) i c f (0 : Á 5)
  have j : ∀ b ∈ B, ∃ a ∈ A, a ≤ N / 2 ∧ a ∣ 5 * b := by
    intro b n
    obtain ⟨a, σ, ξ, v⟩ := bp
      (aG A N (γ n))
    exact ⟨a, σ, by omega, v.mul_left 5⟩
  have α : ∀ x ∈ U, x ∈ A ∧ N / 2 < x := by
    intro x p
    have w := ñ.1 (β p)
    exact ⟨w.1, by omega⟩
  have u : (ů (λ b ↦ 5 * b) B) ⊆ W := by
    intro z o
    obtain ⟨b, n, rfl⟩ := ű.1 o
    have θ := Ű.1 (aA ε g (γ n))
    have ο := d b n
    apply Ê.2
    constructor
    · exact Ű.2 ⟨by omega, h b n⟩
    · apply (Ų (5 * b) e 15).2
      apply (qf (by norm_num : Ĝ 3 5)).1
      constructor <;> change _ % _ = _ % _ <;> omega
  have s : S ⊆ W := by
    intro z o
    have l := Ê.1 o
    obtain ⟨x, p, y, δ, rfl⟩ := Ą.1 l.1
    have ζ := Ű.1 (i p)
    have ι := Ű.1 (i δ)
    have η := c x p
    have μ := c y δ
    apply Ê.2
    constructor
    · exact Ű.2 ⟨by omega, by omega⟩
    · apply (Ų (x + y) e 15).2
      have ρ := (â (x + y) 5).1 l.2
      rw [Ð] at ρ
      apply (qf (by norm_num : Ĝ 3 5)).1
      constructor <;> change _ % _ = _ % _ <;> omega
  have κ := ŭ (k := 5) (t := N / 2) (by omega) ε j α
    (Ä _ _) u s
  have m := Û (S := W) (L := N + 1) (U := M)
    (e : Á 15) (Ä _ _)
    (λ z o ↦ (Ê.1 o).2)
  change 2 * #U ≤ 5 * (#S + 1) at ν
  change #B + #S ≤ #W at κ
  omega
lemma bS {A U B : Ψ ℕ} {N r : ℕ}
    (g : Γ A) (e : A ⊆ À 1 N)
    (j : U ⊆ Æ A N) (c : ∀ x ∈ U, x % 3 = r % 3)
    (i : B ⊆ ë A N)
    (a : ∀ b ∈ B, b % 3 = r % 3)
    (d : N / 6 + 6 ≤ 2 * #U) :
    10 * #B + 4 * #U ≤ N + 30 := by
  let f : ∀ b ∈ B, 5 * b ≤ 5 * N / 2 := by
    intro b l
    let k := (Ű.1 (aA g e (i l))).2
    omega
  let h := el (M := 5 * N / 2) (by omega)
    g e j c i a f d
  omega
lemma du {r s : ℕ} {A} {N C}
    (b : (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1))
    (γ : Γ A) (a : A ⊆ À 1 N)
    (ι : 1000 ≤ N)
    (q : (N + 1) / 2 < 3 * #(Æ A N))
    (ε : 2 * #(Æ A N) ≤
      3 * (#(Â A N 1) + #(Â A N 2)))
    (j : ¬ (ř (Â A N s)))
    (u : ą C (N / 3)
      ((ô A N 3 1).image λ x ↦ x / 3)) :
    ą C N A := by
  let V := Æ A N
  let H := Â A N 0
  let U := Â A N r
  let L := Ô A N
  let G := Ů (λ x ↦ x % 3 = 0) L
  let O := Ů (λ x ↦ x % 3 ≠ 0) L
  let D := ô A N 3 1
  let M := Č A N r
  let K := Č A N s
  let n := qp.2 (Ķ.1 j)
  let g : #H + #U = #V ∧ 2 * #V ≤ 3 * #U := by
    let p := ŝ A N
    rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [U, V, H] <;> omega
  let θ : s % 3 = (2 * r) % 3 := by rcases b with h | h <;> omega
  let β : (N + 1) / 2 < 3 * #V := q
  let d : U ⊆ V := Ä _ _
  let c : ∀ x ∈ U, x % 3 = r % 3 :=
    λ _ o ↦ (æ.1 o).2
  let η := bX (r := r) γ a d c
    (B := K) (λ _ hb ↦ (ė.1 hb).1)
    (λ _ hb ↦ (ė.1 hb).2.trans θ) (by omega)
  let ζ := bS (r := r) γ a d c
    (B := M) (λ _ hb ↦ (ė.1 hb).1)
    (λ _ hb ↦ (ė.1 hb).2) (by omega)
  let t := Û (r : Á 3)
    (ň d (Ď a))
    (λ x o ↦ (Ų x r 3).2 (c x o))
  let v : #M + #K = #(ë A N) := by
    let p := es (A := A) (N := N)
    rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [M, K] <;> omega
  let l := ba γ a
  let y : #(ë A N) = #O := by omega
  let α : #G + #O = #L := by
    simpa [G, O, not_le] using L.card_filter_add_card_filter_not (λ x ↦ x % 3 = 0)
  have F : G ⊆ D := by
    intro x o
    let f := Ŋ.1 o
    let i := Ö.1 f.1
    apply į.2
    refine ⟨i.1, ?_, by have := (Ű.1 (a i.1)).2; omega⟩
    rw [Ð]
    exact f.2
  have J : H ⊆ D := by
    intro x o
    let f := æ.1 o
    let m := ñ.1 f.1
    apply į.2
    refine ⟨m.1, ?_, by have := (Ű.1 (a m.1)).2; omega⟩
    rw [Ð]
    simpa using f.2
  have E : É G H := by
    rw [Ë]
    intro x i m
    let μ := Ö.1 (Ŋ.1 i).1
    let κ := ñ.1 (æ.1 m).1
    omega
  let z : #G + #H ≤ #D := by
    rw [← Ó E]
    exact Å (ĭ F J)
  let δ := Ŗ a
  change #L + #V = #A at δ
  let w : #A ≤ #D + #M + #K + #U := by
    omega
  let e := bi (k := 3) (ell := 1)
    (C := C) (by omega) (by omega) γ a u
  change 3 * #D ≤ N / 3 + C at e
  change 3 * #A ≤ N + C
  omega
lemma gw {A : Ψ ℕ} {N a d : ℕ}
    (q : (ř (Â A N 1)))
    (v : (ř (Â A N 2)))
    (e : Í a d (#(Â A N 1) +
      #(Â A N 2) - 1) ⊆
        Â A N 1 + Â A N 2) :
    3 ∣ a := by
  let b : 0 < #(Â A N 1) +
      #(Â A N 2) - 1 := by
    let k := card_pos.2 q
    let l := card_pos.2 v
    omega
  let j : a ∈ Â A N 1 + Â A N 2 :=
    e (Ü.2 ⟨0, b, by simp⟩)
  let ⟨x, c, y, i, f⟩ := Ą.1 j
  subst a
  rw [Ð, ý]
  intros;simp_all
lemma g5 {A : Ψ ℕ} {N a d : ℕ}
    (f : A ⊆ À 1 N) (μ : 1000 ≤ N)
    (O : (ř (Â A N 1)))
    (M : (ř (Â A N 2)))
    (l : (N + 1) / 2 < 3 * #(Æ A N))
    (o : 2 * #(Æ A N) ≤
      3 * (#(Â A N 1) + #(Â A N 2)))
    (ξ : 0 < d)
    (γ : Í a d (#(Â A N 1) +
      #(Â A N 2) - 1) ⊆
        Â A N 1 + Â A N 2)
    (c : ã
      (Â A N 1 + Â A N 2) d) :
    d = 3 ∨ d = 6 ∨ d = 9 := by
  let V := Æ A N
  let E := Â A N 1
  let F := Â A N 2
  have G : E ⊆ V := Ä _ _
  have H : F ⊆ V := Ä _ _
  have Q : E ⊆ À (N / 2 + 1) N :=
    G.trans (Ď f)
  have L : F ⊆ À (N / 2 + 1) N :=
    H.trans (Ď f)
  have J : ã E d := Ĩ M c
  have K : ã F d := bu O c
  obtain ⟨θ, Z⟩ := J
  obtain ⟨δ, Y⟩ := K
  have C := Û θ Q Z
  have D := Û δ L Y
  change d * #E ≤ (N + d) - (N / 2 + 1) at C
  change d * #F ≤ (N + d) - (N / 2 + 1) at D
  change (N + 1) / 2 < 3 * #V at l
  change 2 * #V ≤ 3 * (#E + #F) at o
  have e : N / 9 + 1 ≤ #E + #F := by omega
  have v : 2 ≤ #E + #F - 1 := by
    omega
  have j : 0 < #(Â A N 1) +
      #(Â A N 2) - 1 := by
    change 0 < #E + #F - 1
    omega
  have i : 1 < #(Â A N 1) +
      #(Â A N 2) - 1 := by
    change 1 < #E + #F - 1
    omega
  have q : a ∈ E + F := γ (Ü.2 ⟨0, j, by simp⟩)
  have p : a + d ∈ E + F := by
    apply γ
    exact Ü.2 ⟨1, i, by simp⟩
  have b : ∀ z ∈ E + F, 3 ∣ z := by
    intro z κ
    obtain ⟨x, ε, y, η, rfl⟩ := Ą.1 κ
    have ζ := (æ.1 ε).2
    have ι := (æ.1 η).2
    rw [Ð, ý]
    omega
  have s := b a q
  have n := b (a + d) p
  have u : 3 ∣ d := by omega
  have α : d < 12 := by
    by_contra hnot
    have g : 12 ≤ d := by omega
    obtain ⟨S, R⟩ : ∃ k, #E = k + 1 :=
      cB (card_ne_zero.2 O)
    obtain ⟨W, P⟩ : ∃ k, #F = k + 1 :=
      cB (card_ne_zero.2 M)
    have ν : N / 2 + 1 ≤ N := by omega
    have T : d * S ≤ N - (N / 2 + 1) := by
      rw [R, Ĥ, qD] at C
      have h : (N + d) - (N / 2 + 1) = N - (N / 2 + 1) + d := by omega
      rw [h] at C
      omega
    have U : d * W ≤ N - (N / 2 + 1) := by
      rw [P, Ĥ, qD] at D
      have h : (N + d) - (N / 2 + 1) = N - (N / 2 + 1) + d := by omega
      rw [h] at D
      omega
    have X : 12 * S ≤ d * S := Õ S g
    have β : 12 * W ≤ d * W := Õ W g
    rw [R, P] at e
    omega
  obtain ⟨k, m⟩ := u
  omega
noncomputable def Ĳ (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ů (Þ 0 N 2) ((Ô A N).filter λ x ↦ x % 3 ≠ 0))
lemma j8 {A} {N}
    (b : Γ A) (a : A ⊆ À 1 N) :
    #(Ĳ A N) =
      #((Ô A N).filter λ x ↦ x % 3 ≠ 0) := by
  apply Ŝ.2
  apply aI (b.mono (ň (Ä _ _) (Ä _ _)))
  grind
lemma fO {A} {N}
    (i : Γ A) (c : A ⊆ À 1 N) :
    Ĳ A N ⊆ À (N / 2 + 1) N := by
  intro z e
  simp only [Ĳ, ű] at e
  obtain ⟨x, f, rfl⟩ := e
  have d := Ö.1 (Ŋ.1 f).1
  have a := i.q7 c d.1
  have g := ž (b := 0) (T := N) (q := 2) (by omega) a
  have h := bd (b := 0) (T := N) (q := 2) (by omega) a (by omega)
  exact Ű.2 ⟨by omega, by omega⟩
lemma jd {A : Ψ ℕ} {N z : ℕ}
    (k : Γ A) (c : A ⊆ À 1 N)
    (h : z ∈ Ĳ A N) : z % 2 = 0 := by
  simp only [Ĳ, ű] at h
  obtain ⟨x, j, rfl⟩ := h
  have f := Ö.1 (Ŋ.1 j).1
  have a := k.q7 c f.1
  have d := ž (b := 0) (T := N) (q := 2) (by omega) a
  have e : 0 < ù 0 N 2 x := by
    by_contra he
    have g : ù 0 N 2 x = 0 := by omega
    rw [Þ, g] at d
    simp [pow_zero, cO] at d
    omega
  rw [Þ, Nat.mul_mod]
  have i:= dvd_pow_self 2 (de e)
  rw [Ð] at i
  simp [i]
lemma ie {A : Ψ ℕ} {N z : ℕ}
    (c : z ∈ Ĳ A N) : z % 3 ≠ 0 := by
  simp only [Ĳ, ű] at c
  obtain ⟨x, e, rfl⟩ := c
  have b := (Ŋ.1 e).2
  intro a
  have d : 3 ∣ Þ 0 N 2 x := by
    rw [Ð]
    exact a
  rw [Þ] at d
  rcases (show qJ 3 by norm_num).dvd_mul.1 d with f | j
  · have : 3 ∣ 2 := (show qJ 3 by norm_num).dvd_of_dvd_pow f
    norm_num at this
  · omega
lemma iB {A} {N}
    (h : Γ A) (c : A ⊆ À 1 N) :
    É (Ĳ A N) (Æ A N) := by
  rw [Ë]
  intro z f g
  simp only [Ĳ, ű] at f
  obtain ⟨x, i, rfl⟩ := f
  have e := Ö.1 (Ŋ.1 i).1
  have d := ñ.1 g
  have a := h.q7 c e.1
  exact h.q5 e.1 d.1 (by omega) (ź 0 N 2 x)
lemma i2 {S : Ψ ℕ} {N}
    (f : S ⊆ À (N / 2 + 1) N)
    (d : ∀ x ∈ S, x % 2 = 0) (c : ∀ x ∈ S, x % 3 ≠ 0) :
    6 * #S ≤ N + 12 := by
  let j := Ů (λ x ↦ x % 6 = 2) S
  let z := Ů (λ x ↦ x % 6 = 4) S
  let b : É j z := by
    rw [Ë]
    intro x q B
    have C := (Ŋ.1 q).2
    have D := (Ŋ.1 B).2
    omega
  let a : j ∪ z = S := by
    grind
  let e : #j + #z = #S := by
    rw [← Ó b, a]
  have A := Û (2 : Á 6)
    (ň (Ä _ _) f) (λ x hx ↦ by
      apply (Ų x 2 6).2
      simpa using (Ŋ.1 hx).2)
  have k := Û (4 : Á 6)
    (ň (Ä _ _) f) (λ x hx ↦ by
      apply (Ų x 4 6).2
      simpa using (Ŋ.1 hx).2)
  grind
lemma dX {S} {N}
    (i : S ⊆ À (N / 2 + 1) N) (a : ∀ x ∈ S, x % 2 = 1)
    (d : ã S 9) : 36 * #S ≤ N + 36 := by
  by_cases hS : ř S
  · let ⟨x, e⟩ := hS
    let ⟨r, g⟩ := d
    let c : ∀ y ∈ S, (y : Á 18) = (x : Á 18) := by
      intro y f
      apply (Ò y x 18).2
      apply (qf (by norm_num : Ĝ 2 9)).1
      constructor
      · change y % 2 = x % 2
        rw [a y f, a x e]
      · exact (Ò y x 9).1
          ((g y f).trans (g x e).symm)
    let b := Û (x : Á 18) i c
    omega
  · simp_all
lemma ja {A} {N a : ℕ}
    (p : Γ A) (c : A ⊆ À 1 N)
    (i : (N + 1) / 2 < 3 * #(Æ A N))
    (m : 2 * #(Æ A N) ≤
      3 * (#(Â A N 1) + #(Â A N 2)))
    (γ : a % 9 = 0)
    (d : Í a 9 (#(Â A N 1) +
      #(Â A N 2) - 1) ⊆
        Â A N 1 + Â A N 2) :
    3 * (#((Ô A N).filter λ x ↦ x % 3 = 0)) ≤ 9 := by
  let V := Æ A N
  let X := Â A N 1
  let Y := Â A N 2
  let len := #X + #Y - 1
  let G := Í (a / 3) 3 len
  let F := Ì (à A N) (0 : Á 3)
  let U := Ů (λ x ↦ x % 3 = 0) (Ô A N)
  let T := U.image (Þ 0 N 3)
  change (N + 1) / 2 < 3 * #V at i
  change 2 * #V ≤ 3 * (#X + #Y) at m
  have f : 9 ∣ a := Ð.2 γ
  have C : G ⊆ é A N := by
    intro z b
    obtain ⟨j, α, b⟩ := Ü.1 b
    apply Ľ.2
    refine ⟨a + 9 * j, ?_, ?_, ?_⟩
    · apply Ê.2
      constructor
      · apply Ś
          (show Â A N 1 ⊆ Æ A N from Ä _ _)
          (show Â A N 2 ⊆ Æ A N from Ä _ _)
        apply d
        apply Ü.2
        exact ⟨j, α, rfl⟩
      · rw [â]
        exact ⟨a / 3 + 3 * j, by
          have e : 3 * (a / 3) = a := Ŵ (dvd_trans (by norm_num) f)
          omega⟩
    · omega
    · omega
  have O : G ⊆ À (N / 3 + 1) (2 * N / 3) :=
    C.trans (Ţ c)
  have D : ∀ z ∈ G, (z : Á 3) = 0 := by
    intro z b
    obtain ⟨j, α, rfl⟩ := Ü.1 b
    rw [â]
    have e : 3 ∣ a / 3 := by
      obtain ⟨k, δ⟩ := f
      subst a
      exact ⟨k, by omega⟩
    exact dvd_add e (b0 3 j)
  have P : F ⊆ À (N / 3 + 1) (2 * N / 3) := by
    intro z b
    have t := (Ê.1 b).1
    have β := Ē.1 (Ġ p c t)
    exact Ű.2 ⟨by omega, by omega⟩
  have E : ∀ z ∈ F, (z : Á 3) = 0 := by
    intro z b
    exact (Ê.1 b).2
  have l : É F G := by
    apply (ae p c).mono
    · exact Ä _ _
    · exact C
  let W := F ∪ G
  have v : W ⊆ À (N / 3 + 1) (2 * N / 3) := ĭ P O
  have h : ∀ z ∈ W, (z : Á 3) = 0 := by
    intro z b
    rcases ĥ.1 b with b | b
    · exact E z b
    · exact D z b
  have g := Û (0 : Á 3) v h
  have o : #W = #F + #G := Ó l
  have K : #G = len := by
    exact aB (by omega)
  have J : #F ≤ 3 := by omega
  have R : #T = #U := by
    apply Ŝ.2
    apply aI (p.mono (ň (Ä _ _) (Ä _ _)))
    intro x q
    exact p.q7 c ((Ö.1 (Ŋ.1 q).1).1)
  have H : T ⊆ F := by
    intro z b
    obtain ⟨x, q, rfl⟩ := ű.1 b
    have n := Ŋ.1 q
    have r := Ö.1 n.1
    apply Ê.2
    constructor
    · apply ŧ.2
      exact ⟨x, r.1, by omega, rfl⟩
    · rw [â]
      have u : 3 ∣ x := Ð.2 n.2
      exact dvd_trans u (ź 0 N 3 x)
  have S : #T ≤ #F := Å H
  change 3 * #U ≤ 9
  omega
lemma f4 {A} {N a : ℕ}
    (o : Γ A) (b : A ⊆ À 1 N)
    (υ : (ř (Â A N 1)))
    (σ : (ř (Â A N 2)))
    (g : (N + 1) / 2 < 3 * #(Æ A N))
    (l : 2 * #(Æ A N) ≤
      3 * (#(Â A N 1) + #(Â A N 2)))
    (α : a % 9 = 0)
    (z : Í a 9 (#(Â A N 1) +
      #(Â A N 2) - 1) ⊆
        Â A N 1 + Â A N 2)
    (d : ã
      (Â A N 1 + Â A N 2) 9) :
    3 * #A ≤ N + 30 := by
  let V := Æ A N
  let Α := Â A N 0
  let F := Â A N 1
  let G := Â A N 2
  let L := Ô A N
  let ρ := Ů (λ x ↦ x % 3 = 0) L
  let ω := Ů (λ x ↦ x % 3 ≠ 0) L
  let C := Ĳ A N
  let γ := ä F 0
  let τ := ä F 1
  let ε := ä G 0
  let χ := ä G 1
  let E := C ∪ γ ∪ ε
  let k := ŝ A N
  change #Α + #F + #G = #V at k
  change (N + 1) / 2 < 3 * #V at g
  change 2 * #V ≤ 3 * (#F + #G) at l
  have U : ã F 9 := Ĩ σ d
  have Y : ã G 9 := bu υ d
  have R : F ⊆ À (N / 2 + 1) N :=
    (ň (Ä _ _) (Ď b))
  have Q : G ⊆ À (N / 2 + 1) N :=
    (ň (Ä _ _) (Ď b))
  let ⟨Δ, μ⟩ := U
  let ⟨Β, κ⟩ := Y
  have S := Û Δ R μ
  have Z := Û Β Q κ
  change 9 * #F ≤ (N + 9) - (N / 2 + 1) at S
  change 9 * #G ≤ (N + 9) - (N / 2 + 1) at Z
  have δ : 2 * #Α ≤ #F + #G := by omega
  let m : 9 * (#F + #G) ≤ N + 18 := by omega
  have ο : 18 * #Α ≤ N + 18 := by nlinarith
  let j := j8 o b
  change #C = #ω at j
  let p := fO o b
  change C ⊆ À (N / 2 + 1) N at p
  let n:= iB o b
  have ι : É C γ := n.mono_right <|
    (ň (Ä _ _) (Ä _ _))
  have η : É C ε := n.mono_right <|
    (ň (Ä _ _) (Ä _ _))
  have W : É γ ε := by
    rw [Ë]
    intro x ψ P
    let w := (æ.1 (Ā.1 ψ).1).2
    let y := (æ.1 (Ā.1 P).1).2
    omega
  have M : É (C ∪ γ) ε := by
    rw [Ë]
    intro x c P
    rcases ĥ.1 c with f | H
    · exact (Ë.1 η) f P
    · exact (Ë.1 W) H P
  let s : #E = #C + #γ + #ε := by
    rw [Ó M, Ó ι]
  let v : E ⊆ À (N / 2 + 1) N := by
    exact ĭ (ĭ p
      ((ň (Ä _ _) (Ä _ _)).trans
        (Ď b)))
      ((ň (Ä _ _) (Ä _ _)).trans
        (Ď b))
  let i : ∀ x ∈ E, x % 2 = 0 := by
    intro x c
    rcases ĥ.1 c with c | c
    · rcases ĥ.1 c with f | H
      · exact jd o b f
      · simpa using (Ā.1 H).2
    · simpa using (Ā.1 c).2
  let e : ∀ x ∈ E, x % 3 ≠ 0 := by
    intro x c
    rcases ĥ.1 c with c | c
    · rcases ĥ.1 c with f | H
      · exact ie f
      · let w := (æ.1 (Ā.1 H).1).2
        omega
    · let y := (æ.1 (Ā.1 c).1).2
      omega
  let u := i2 v i e
  have ζ : τ ⊆ À (N / 2 + 1) N :=
    ((Ä _ _).trans R)
  have θ : χ ⊆ À (N / 2 + 1) N :=
    ((Ä _ _).trans Q)
  have K : ∀ x ∈ τ, x % 2 = 1 := by
    intro x c; simpa using (Ā.1 c).2
  have J : ∀ x ∈ χ, x % 2 = 1 := by
    intro x c; simpa using (Ā.1 c).2
  have ν := dX ζ K
    (dx ⟨Δ, μ⟩ (Ä _ _))
  have ξ := dX θ J
    (dx ⟨Β, κ⟩ (Ä _ _))
  have β := ŏ F
  have T := ŏ G
  change #γ + #τ = #F at β
  change #ε + #χ = #G at T
  let h : 36 * (#C + #F + #G) ≤ 8 * N + 216 := by
    omega
  have D := ja o b g l α z
  change 3 * #ρ ≤ 9 at D
  let q : #ρ + #ω = #L := by
    simpa [ρ, ω, not_le] using L.card_filter_add_card_filter_not (λ x ↦ x % 3 = 0)
  let t := Ŗ b
  change #L + #V = #A at t
  omega
def ĩ (N z : ℕ) : ℕ := if 3 * z ≤ N then 2 * z else z
lemma ia (N) :
    ă (ĩ N) (À (N / 4 + 1) (N / 2)) := by
  intro x b y e a
  simp [ĩ] at a
  grind
lemma i8 {S} {N}
    (hS : S ⊆ À (N / 4 + 1) (N / 2)) :
    (ů (ĩ N) S) ⊆ À (N / 3 + 1) (2 * N / 3) := by
  intro z a
  obtain ⟨x, b, rfl⟩ := ű.1 a
  simp [ĩ]
  split
  · grind
  · grind
lemma j7 {S} {N}
    (hS : S ⊆ À (N / 4 + 1) (N / 2)) :
    #(ů (ĩ N) S) = #S := by
  exact Ŝ.2 ((ia N).mono hS)
lemma g1 {A} {N z}
    (g : z ∈ (ů (ĩ N) (ë A N))) :
    ∃ a ∈ A, 2 * a ≤ N ∧ a ∣ z := by
  obtain ⟨b, f, rfl⟩ := ű.1 g
  obtain ⟨a, h, d, c⟩ := bp (aG A N f)
  refine ⟨a, h, d, ?_⟩
  simp [ĩ]
  split
  · grind
  · exact c
lemma iO {A} {N}
    (l : Γ A) (_hsub : A ⊆ À 1 N) :
    É (ů (ĩ N) (ë A N))
      (é A N) := by
  rw [Ë]
  intro z f e
  let ⟨a, n, j, h⟩ := g1 f
  let i := Ċ e
  let b := (Ê.1 i).1
  let ⟨x, k, y, m, d⟩ := Ą.1 b
  let g := ñ.1 k
  let c := ñ.1 m
  apply l.q6 n g.1 c.1 (by omega) (by omega)
  rw [d]
  exact h.mul_left 3
lemma di
    {A} {N q len : ℕ}
    (τ : Γ A) (e : A ⊆ À 1 N)
    (ο : N / 9 ≤ len) (υ : q % 3 ≠ 0)
    (β : Í q 3 len ⊆ é A N) :
    36 * #(ë A N) ≤ 3 * N + 300 := by
  let C := ë A N
  let f := ĩ N
  let t := q % 3
  let E := Ů (λ z ↦ f z % 3 = t) C
  let M := Ů (λ z ↦ f z % 3 ≠ t ∧ 3 * z ≤ N) C
  let K := Ů (λ z ↦ f z % 3 ≠ t ∧ N < 3 * z) C
  let G := ů f E
  let R := Í q 3 len
  have ε := aA τ e
  have J : R ⊆ é A N := by simpa [R] using β
  have T : R ⊆ À (N / 3 + 1) (2 * N / 3) :=
    J.trans (Ţ e)
  have P : ∀ z ∈ R, (z : Á 3) = (t : Á 3) := by
    intro z a
    obtain ⟨j, ω, rfl⟩ := Ü.1 a
    apply (Ų _ t 3).2
    omega
  have l : G ⊆ À (N / 3 + 1) (2 * N / 3) := by
    exact i8 (ň (Ä _ _) ε)
  have b : ∀ z ∈ G, (z : Á 3) = (t : Á 3) := by
    grind
  have ν : É G R := by
    apply (iO τ e).mono
    · exact image_subset_image (Ä _ _)
    · exact J
  let W := G ∪ R
  have ξ : W ⊆ À (N / 3 + 1) (2 * N / 3) := ĭ l T
  have w : ∀ z ∈ W, (z : Á 3) = (t : Á 3) := by
    intro z a
    rcases ĥ.1 a with a | a
    · exact b z a
    · exact P z a
  have u := Û (t : Á 3) ξ w
  have ι : #W = #G + #R := Ó ν
  have γ : #G = #E :=
    j7 (ň (Ä _ _) ε)
  have S : #R = len := aB (by omega)
  have ρ : t < 3 := á _ (by omega)
  have σ : t ≠ 0 := by simpa [t] using υ
  have θ : M ⊆ À (N / 4 + 1) (N / 3) := by
    grind
  have ζ : K ⊆ À (N / 3 + 1) (N / 2) := by
    grind
  have r : ∀ z ∈ M, (z : Á 3) = (t : Á 3) := by
    intro z a
    have c := Ŋ.1 a
    have y := bU c.1
    rw [Ð] at y
    have s := á z (by omega : 0 < 3)
    have g := c.2.1
    have μ : f z = 2 * z := by simp [f, ĩ, c.2.2]
    rw [μ, Nat.mul_mod] at g
    apply (Ų z t 3).2
    interval_cases t <;> interval_cases z % 3 <;> simp_all
  have m : ∀ z ∈ K, (z : Á 3) = ((3 - t : ℕ) : Á 3) := by
    intro z a
    have c := Ŋ.1 a
    have y := bU c.1
    rw [Ð] at y
    have s := á z (by omega : 0 < 3)
    have g := c.2.1
    have η : ¬ 3 * z ≤ N := by omega
    have μ : f z = z := by simp [f, ĩ, η]
    rw [μ] at g
    apply (Ų z (3 - t) 3).2
    interval_cases t <;> interval_cases z % 3 <;> simp_all
  have n := Û (t : Á 3) θ r
  have p := Û ((3 - t : ℕ) : Á 3) ζ m
  have κ : #E + #M + #K = #C := by
    have i : É E M := by
      rw [Ë]
      intro z v x
      exact (Ŋ.1 x).2.1 (Ŋ.1 v).2
    have h : É E K := by
      rw [Ë]
      intro z v d
      exact (Ŋ.1 d).2.1 (Ŋ.1 v).2
    have k : É M K := by
      rw [Ë]
      intro z x d
      have ψ := (Ŋ.1 x).2.2
      have χ := (Ŋ.1 d).2.2
      omega
    have δ : É (E ∪ M) K := by
      rw [Ë]
      intro z a d
      rcases ĥ.1 a with a | a
      · exact (Ë.1 h) a d
      · exact (Ë.1 k) a d
    have o : E ∪ M ∪ K = C := by
      grind
    calc
      #E + #M + #K = #(E ∪ M) + #K := by
        rw [Ó i]
      _ = #(E ∪ M ∪ K) := (Ó δ).symm
      _ = #C := Ø cD o
  change 36 * #C ≤ 3 * N + 300
  omega
lemma iG {A} {N a : ℕ}
    (n : Γ A) (e : A ⊆ À 1 N)
    (c : (N + 1) / 2 < 3 * #(Æ A N))
    (f : 2 * #(Æ A N) ≤
      3 * (#(Â A N 1) + #(Â A N 2)))
    (b : 3 ∣ a) (i : (a / 3) % 3 ≠ 0)
    (m : Í a 9 (#(Â A N 1) +
      #(Â A N 2) - 1) ⊆
        Â A N 1 + Â A N 2) :
    36 * #(ë A N) ≤ 3 * N + 300 := by
  let V := Æ A N
  let k := Â A N 1
  let q := Â A N 2
  let len := #k + #q - 1
  change (N + 1) / 2 < 3 * #V at c
  change 2 * #V ≤ 3 * (#k + #q) at f
  let g : N / 9 ≤ len := by omega
  let d : Í (a / 3) 3 len ⊆ é A N := by
    intro z h
    let ⟨j, l, h⟩ := Ü.1 h
    apply Ľ.2
    refine ⟨a + 9 * j, ?_, ?_, ?_⟩
    · apply Ê.2
      constructor
      · apply Ś
          (show k ⊆ Æ A N from Ä _ _)
          (show q ⊆ Æ A N from Ä _ _)
        apply m
        exact Ü.2 ⟨j, l, rfl⟩
      · rw [â]
        exact ⟨a / 3 + 3 * j, by
          have := Ŵ b
          omega⟩
    · omega
    · omega
  exact di n e g i d
lemma i1 {A} {N C}
    (l : Γ A) (a : A ⊆ À 1 N)
    (n : 1000 ≤ N)
    (e : 6 * #(Æ A N) ≤ N + 18)
    (d : 36 * #(ë A N) ≤ 3 * N + 300)
    (h : ą C (N / 6)
      ((ô A N 3 2).image λ x ↦ x / 3)) :
    ą C N A := by
  let V := Æ A N
  let L := Ô A N
  let w := Ů (λ x ↦ x % 3 = 0) L
  let B := Ů (λ x ↦ x % 3 ≠ 0) L
  let D := ô A N 3 2
  let Z := ë A N
  change 6 * #V ≤ N + 18 at e
  change 36 * #Z ≤ 3 * N + 300 at d
  let c := ba l a
  change #Z = #B at c
  let i : #w + #B = #L := by
    simpa [w, B, not_le] using L.card_filter_add_card_filter_not (λ x ↦ x % 3 = 0)
  have q : w ⊆ D := by
    intro x m
    let g := Ŋ.1 m
    let f := Ö.1 g.1
    apply į.2
    exact ⟨f.1, Ð.2 g.2, f.2⟩
  have z : #w ≤ #D := Å q
  let b := bi (k := 3) (ell := 2)
    (C := C) (by omega) (by omega) l a h
  change 3 * #D ≤ N / 6 + C at b
  let j := Ŗ a
  change #L + #V = #A at j
  change 3 * #A ≤ N + C
  omega
lemma ft {A} {N C a : ℕ}
    (t : Γ A) (b : A ⊆ À 1 N) (w : 1000 ≤ N)
    (S : (ř (Â A N 1)))
    (R : (ř (Â A N 2)))
    (i : (N + 1) / 2 < 3 * #(Æ A N))
    (g : 2 * #(Æ A N) ≤
      3 * (#(Â A N 1) + #(Â A N 2)))
    (s : 3 ∣ a) (o : (a / 3) % 3 ≠ 0)
    (v : Í a 9 (#(Â A N 1) +
      #(Â A N 2) - 1) ⊆
        Â A N 1 + Â A N 2)
    (c : ã
      (Â A N 1 + Â A N 2) 9)
    (l : ą C (N / 6)
      ((ô A N 3 2).image λ x ↦ x / 3)) :
    ą C N A := by
  let V := Æ A N
  let α := Â A N 0
  let H := Â A N 1
  let J := Â A N 2
  let L := Ô A N
  let P := Ů (λ x ↦ x % 3 = 0) L
  let W := Ů (λ x ↦ x % 3 ≠ 0) L
  let D := ô A N 3 2
  let Z := ë A N
  let e := ŝ A N
  change #α + #H + #J = #V at e
  change 2 * #V ≤ 3 * (#H + #J) at g
  have B : ã H 9 := Ĩ R c
  have E : ã J 9 := bu S c
  let ⟨Y, U⟩ := B
  let ⟨X, Q⟩ := E
  have O : H ⊆ À (N / 2 + 1) N :=
    (ň (Ä _ _) (Ď b))
  have K : J ⊆ À (N / 2 + 1) N :=
    (ň (Ä _ _) (Ď b))
  have z := Û Y O U
  have F := Û X K Q
  change 9 * #H ≤ (N + 9) - (N / 2 + 1) at z
  change 9 * #J ≤ (N + 9) - (N / 2 + 1) at F
  let h := iG t b i g
    s o v
  change 36 * #Z ≤ 3 * N + 300 at h
  let f := ba t b
  change #Z = #W at f
  let n : #P + #W = #L := by
    simpa [P, W, not_le] using L.card_filter_add_card_filter_not (λ x ↦ x % 3 = 0)
  have M : P ⊆ D := by
    intro x u
    let m := Ŋ.1 u
    let j := Ö.1 m.1
    apply į.2
    exact ⟨j.1, Ð.2 m.2, j.2⟩
  have T : #P ≤ #D := Å M
  let d := bi (k := 3) (ell := 2)
    (C := C) (by omega) (by omega) t b l
  change 3 * #D ≤ N / 6 + C at d
  let q := Ŗ b
  change #L + #V = #A at q
  change 3 * #A ≤ N + C
  omega
lemma e0 {A} {N q len : ℕ}
    (ι : Γ A) (c : A ⊆ À 1 N)
    (s : 4 * #(Æ A N) ≤ N + 12)
    (l : 2 * #(Æ A N) ≤ 3 * len + 3)
    (e : #(Æ A N) ≤
      len + #(Â A N 0) + 1)
    (w : Í q 2 len ⊆ é A N) :
    3 * #A ≤ N + 18 := by
  let V := Æ A N
  let Υ := Â A N 0
  let Y := ï A N
  let H := Ç A N
  let B := à A N
  let E := ä B 0
  let O := ä B 1
  let Η := Ů (λ z ↦ 2 * z ≤ N) O
  let Ο := Ů (λ z ↦ N < 2 * z) O
  let P := Í q 2 len
  change 4 * #V ≤ N + 12 at s
  change 2 * #V ≤ 3 * len + 3 at l
  change #V ≤ len + #Υ + 1 at e
  have K : P ⊆ é A N := by simpa [P] using w
  have Α : P ⊆ À (N / 3 + 1) (2 * N / 3) :=
    K.trans (Ţ c)
  have Λ : #P = len := aB (by omega)
  have r : B ⊆ À (N / 3 + 1) (2 * N / 3) := by
    intro z b
    have k := Ē.1 (Ġ ι c b)
    exact Ű.2 ⟨by omega, by omega⟩
  have n := ŏ B
  change #E + #O = #B at n
  have ν : #Η + #Ο = #O := by
    simpa [Η, Ο, not_le] using O.card_filter_add_card_filter_not (λ z ↦ 2 * z ≤ N)
  have Ι : Η ⊆ À (N / 3 + 1) (N / 2) := by
    intro z b
    have k := Ŋ.1 b
    exact Ű.2 ⟨(Ű.1 (r ((Ä _ _) k.1))).1, by omega⟩
  have U : ∀ z ∈ Η, (z : Á 2) = 1 := by
    intro z b
    apply (Ų z 1 2).2
    simpa using (Ā.1 (Ŋ.1 b).1).2
  have σ := Û (1 : Á 2) Ι U
  change 2 * #Η ≤ (N / 2 + 2) - (N / 3 + 1) at σ
  have Ζ : Ο ⊆ Y := by
    intro z b
    have k := Ŋ.1 b
    have θ := Ā.1 k.1
    obtain ⟨x, ξ, ο, χ⟩ := ŧ.1
      θ.1
    have η : z % 2 = 1 := by simpa using θ.2
    have m : z = x := by
      have := eo (T := N) (q := 3) (a := x) (by rwa [χ])
      omega
    have f : N < 2 * x := by simpa [m] using k.2
    rw [m]
    apply ħ.2
    exact ⟨ξ, f, ο⟩
  have Τ : #Ο ≤ #Y := Å Ζ
  have ψ := š c
  change #Y + #H = #V at ψ
  have ρ := Ő ι c
  change #B + #H = #A at ρ
  by_cases D : q % 2 = 0
  · have p : ∀ z ∈ P, (z : Á 2) = 0 := by
      intro z b
      obtain ⟨j, L, rfl⟩ := Ü.1 b
      rw [â, Ð]
      omega
    have β : E ⊆ À (N / 3 + 1) (2 * N / 3) := (Ä _ _).trans r
    have d : ∀ z ∈ E, (z : Á 2) = 0 := by
      intro z b
      apply (Ų z 0 2).2
      simpa using (Ā.1 b).2
    have ε : É E P := by
      apply (ae ι c).mono
      · exact Ä _ _
      · exact K
    let W := E ∪ P
    have F : W ⊆ À (N / 3 + 1) (2 * N / 3) := ĭ β Α
    have v : ∀ z ∈ W, (z : Á 2) = 0 := by
      intro z b
      rcases ĥ.1 b with b | b
      · exact d z b
      · exact p z b
    have t := Û (0 : Á 2) F v
    have κ : #W = #E + #P := Ó ε
    change 2 * #W ≤ (2 * N / 3 + 2) - (N / 3 + 1) at t
    omega
  · have η : q % 2 = 1 := by
      have := á q (by omega : 0 < 2)
      omega
    have δ : ∀ z ∈ P, (z : Á 2) = 1 := by
      intro z b
      obtain ⟨j, L, rfl⟩ := Ü.1 b
      apply (Ų _ 1 2).2
      omega
    have G : O ⊆ À (N / 3 + 1) (2 * N / 3) := (Ä _ _).trans r
    have α : ∀ z ∈ O, (z : Á 2) = 1 := by
      intro z b
      apply (Ų z 1 2).2
      simpa using (Ā.1 b).2
    have τ : É O P := by
      apply (ae ι c).mono
      · exact Ä _ _
      · exact K
    let Ξ := O ∪ P
    have Κ : Ξ ⊆ À (N / 3 + 1) (2 * N / 3) := ĭ G Α
    have X : ∀ z ∈ Ξ, (z : Á 2) = 1 := by
      intro z b
      rcases ĥ.1 b with b | b
      · exact α z b
      · exact δ z b
    have Z := Û (1 : Á 2) Κ X
    have Μ : #Ξ = #O + #P := Ó τ
    let Β := Υ.image λ x ↦ 2 * (x / 3)
    have Ε : #Β = #Υ := by
      apply Ŝ.2
      intro x μ y J ω
      have i : 3 ∣ x := by
        rw [Ð]
        simpa using (æ.1 μ).2
      have C : 3 ∣ y := by
        rw [Ð]
        simpa using (æ.1 J).2
      have ζ : x / 3 = y / 3 := ē (by omega) ω
      calc
        x = 3 * (x / 3) := (Ŵ i).symm
        _ = 3 * (y / 3) := by rw [ζ]
        _ = y := Ŵ C
    have M : Β ⊆ é A N := by
      intro z b
      obtain ⟨x, μ, rfl⟩ := ű.1 b
      have o := æ.1 μ
      have i : 3 ∣ x := by
        rw [Ð]
        simpa using o.2
      apply Ľ.2
      refine ⟨2 * x, ?_, ?_, ?_⟩
      · apply Ê.2
        constructor
        · simpa [two_mul] using ç o.1 o.1
        · rw [â]
          exact i.mul_left 2
      · exact i.mul_left 2
      · have m : 2 * x = 3 * (2 * (x / 3)) := by
          have := Ŵ i
          omega
        rw [m]
        simp
    have Δ : Β ⊆ À (N / 3 + 1) (2 * N / 3) :=
      M.trans (Ţ c)
    have R : ∀ z ∈ Β, (z : Á 2) = 0 := by
      intro z b
      obtain ⟨x, μ, rfl⟩ := ű.1 b
      rw [â]
      exact b0 2 (x / 3)
    have β : E ⊆ À (N / 3 + 1) (2 * N / 3) := (Ä _ _).trans r
    have d : ∀ z ∈ E, (z : Á 2) = 0 := by
      intro z b
      apply (Ų z 0 2).2
      simpa using (Ā.1 b).2
    have υ : É E Β := by
      apply (ae ι c).mono
      · exact Ä _ _
      · exact M
    let Ρ := E ∪ Β
    have Θ : Ρ ⊆ À (N / 3 + 1) (2 * N / 3) := ĭ β Δ
    have γ : ∀ z ∈ Ρ, (z : Á 2) = 0 := by
      intro z b
      rcases ĥ.1 b with b | b
      · exact d z b
      · exact R z b
    have S := Û (0 : Á 2) Θ γ
    have Ν : #Ρ = #E + #Β := Ó υ
    change 2 * #Ξ ≤ (2 * N / 3 + 2) - (N / 3 + 1) at Z
    change 2 * #Ρ ≤ (2 * N / 3 + 2) - (N / 3 + 1) at S
    omega
lemma g7 {A} {N a : ℕ}
    (p : Γ A) (d : A ⊆ À 1 N)
    (K : (ř (Â A N 1)))
    (M : (ř (Â A N 2)))
    (k : 2 * #(Æ A N) ≤
      3 * (#(Â A N 1) + #(Â A N 2)))
    (g : 3 ∣ a)
    (o : Í a 6 (#(Â A N 1) +
      #(Â A N 2) - 1) ⊆
        Â A N 1 + Â A N 2)
    (b : ã
      (Â A N 1 + Â A N 2) 6) :
    3 * #A ≤ N + 18 := by
  let V := Æ A N
  let O := Â A N 0
  let B := Â A N 1
  let C := Â A N 2
  let len := #B + #C - 1
  let f := ŝ A N
  change #O + #B + #C = #V at f
  change 2 * #V ≤ 3 * (#B + #C) at k
  have D : ã B 6 := Ĩ M b
  have F : ã C 6 := bu K b
  let ⟨Q, J⟩ := D
  let ⟨P, L⟩ := F
  have G : B ⊆ À (N / 2 + 1) N :=
    (ň (Ä _ _) (Ď d))
  have H : C ⊆ À (N / 2 + 1) N :=
    (ň (Ä _ _) (Ď d))
  have q := Û Q G J
  have E := Û P H L
  change 6 * #B ≤ (N + 6) - (N / 2 + 1) at q
  change 6 * #C ≤ (N + 6) - (N / 2 + 1) at E
  let i : 4 * #V ≤ N + 12 := by omega
  let e : 2 * #V ≤ 3 * len + 3 := by omega
  let c : #V ≤ len + #O + 1 := by omega
  let h : Í (a / 3) 2 len ⊆ é A N := by
    intro z l
    let ⟨j, n, l⟩ := Ü.1 l
    apply Ľ.2
    refine ⟨a + 6 * j, ?_, ?_, ?_⟩
    · apply Ê.2
      constructor
      · apply Ś
          (show B ⊆ Æ A N from Ä _ _)
          (show C ⊆ Æ A N from Ä _ _)
        apply o
        exact Ü.2 ⟨j, n, rfl⟩
      · rw [â]
        exact ⟨a / 3 + 2 * j, by
          have := Ŵ g
          omega⟩
    · omega
    · omega
  exact e0 p d i e c h
lemma iJ {A : Ψ ℕ} {N q len x : ℕ}
    (r : Γ A) (f : A ⊆ À 1 N)
    (u : Í q 1 len ⊆ é A N)
    (g : x ∈ A) (a : x ≤ len) (h : 2 * x ≤ N) : False := by
  have e:= r.q7 f g
  obtain ⟨y, j, l⟩ := cf e a
  have m := Ċ (u j)
  have d := (Ê.1 m).1
  obtain ⟨b, t, c, s, o⟩ := Ą.1 d
  have i := ñ.1 t
  have p := ñ.1 s
  have k : x < b := by
    omega
  have n : x < c := by
    omega
  apply r.q6 g i.1 p.1 k n
  rw [o]
  exact l.mul_left 3
lemma cS {A : Ψ ℕ} {N q len x : ℕ}
    (w : Γ A) (j : A ⊆ À 1 N)
    (β : Í q 1 len ⊆ é A N)
    (i : x ∈ A) (e : 3 ∣ x) (m : x ≤ 3 * len)
    (l : 2 * x ≤ N) : False := by
  have h:= w.q7 j i
  have f:= ah (qc h e) (by omega)
  have g : x / 3 ≤ len := by omega
  obtain ⟨y, o, u⟩ := cf f g
  have t := Ċ (β o)
  have d := (Ê.1 t).1
  obtain ⟨b, α, c, z, r⟩ := Ą.1 d
  have s := ñ.1 α
  have v := ñ.1 z
  have p : x < b := by
    omega
  have n : x < c := by
    omega
  apply w.q6 i s.1 v.1 p n
  rw [r]
  obtain ⟨k, γ⟩ := u
  refine ⟨k, ?_⟩
  have a:= Ŵ e
  calc
    3 * y = 3 * ((x / 3) * k) := by rw [γ]
    _ = (3 * (x / 3)) * k := by ring
    _ = x * k := by rw [a]
def ę (N x : ℕ) : ℕ :=
  if 6 * x ≤ N then 3 * x
  else if 4 * x ≤ N then 2 * x
  else if 3 * x ≤ N then if x % 2 = 0 then 3 * (x / 2) else x
  else x
lemma iA (N x) : x ∣ 2 * ę N x := by
  simp [ę]
  split_ifs with e d f a
  · exact ⟨6, by ring⟩
  · exact ⟨4, by ring⟩
  · let b:= qe a
    exact ⟨3, by omega⟩
  · simp
  · simp
lemma fG {N x} (b : N / 9 < x)
    (c : 2 * x ≤ N) : ę N x ∈ À (N / 4 + 1) (N / 2) := by
  simp [ę]
  split_ifs with g f h a
  · grind
  · grind
  · grind
  · grind
  · grind
lemma gy (N x) : x ∣ 4 * ę N x := by
  simp [ę]
  split_ifs with e d f a
  · exact ⟨12, by ring⟩
  · exact ⟨8, by ring⟩
  · let b:= qe a
    exact ⟨6, by omega⟩
  · simp
  · simp
lemma j2 {N x} (f : N / 9 < x)
    (d : ę N x ≤ N / 3) :
    ę N x = x ∧ x % 2 = 1 ∧ N < 4 * x ∧ 3 * x ≤ N := by
  simp [ę] at d ⊢
  split_ifs at d ⊢ with h g i a
  · omega
  · omega
  · omega
  · omega
  · omega
lemma fI {A D : Ψ ℕ} {N}
    (s : Γ A)
    (i : ∀ x ∈ D, x ∈ A ∧ 2 * x ≤ N)
    (e : ∀ x ∈ D, 3 ∣ x → x ≤ N / 3 → False) :
    ă (ę N) D := by
  intro x h y j d
  let b := i x h
  let c := i y j
  let a (u v : ℕ) (hu : u ∈ A) (hv : v ∈ A)
      (huv : u < v) (hd : u ∣ 2 * v) : False :=
    s.q4 hu hv huv hd
  simp [ę] at d
  split_ifs at d with q l n k r o p m
  all_goals try let f : 2 * (x / 2) = x :=
    Nat.mul_div_cancel' (qe (by assumption))
  all_goals try let g : 2 * (y / 2) = y :=
    Nat.mul_div_cancel' (qe (by assumption))
  all_goals try omega
  all_goals
    first
    | exact False.elim (e x h
        ((by norm_num : Ĝ 3 2).dvd_of_dvd_mul_left ⟨y / 2, d⟩)
        (by omega))
    | exact False.elim (e y j
        ((by norm_num : Ĝ 3 2).dvd_of_dvd_mul_left ⟨x / 2, d.symm⟩)
        (by omega))
    | exact False.elim (a x y b.1 c.1 (by omega) ⟨3, by omega⟩)
    | exact False.elim (a y x c.1 b.1 (by omega) ⟨3, by omega⟩)
    | exact False.elim (a x y b.1 c.1 (by omega) ⟨2, by omega⟩)
    | exact False.elim (a y x c.1 b.1 (by omega) ⟨2, by omega⟩)
    | exact False.elim (a x y b.1 c.1 (by omega) ⟨4, by omega⟩)
    | exact False.elim (a y x c.1 b.1 (by omega) ⟨4, by omega⟩)
    | exact False.elim (a x y b.1 c.1 (by omega) ⟨6, by omega⟩)
    | exact False.elim (a y x c.1 b.1 (by omega) ⟨6, by omega⟩)
def Ė (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ů (ę N) (Ô A N))
def ġ (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  Ů (λ z ↦ z ≤ N / 3) (Ė A N)
def Ģ (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  Ů (λ z ↦ N / 3 < z) (Ė A N)
@[simp] lemma dW {A} {N z} :
    z ∈ Ė A N ↔
      ∃ x ∈ A, 2 * x ≤ N ∧ ę N x = z := by
  simp [Ė, ű, Ö]
  constructor <;> tauto
@[simp] lemma c2 {A} {N z} :
    z ∈ ġ A N ↔ z ∈ Ė A N ∧ z ≤ N / 3 := by
  simp [ġ]
@[simp] lemma ad {A} {N z} :
    z ∈ Ģ A N ↔ z ∈ Ė A N ∧ N / 3 < z := by
  simp [Ģ]
lemma gW {A} {N}
    (c : Γ A)
    (a : ∀ x ∈ Ô A N, 3 ∣ x → x ≤ N / 3 → False) :
    #(Ė A N) = #(Ô A N) := by
  apply Ŝ.2
  apply fI c
  · simp
  · exact a
lemma eh {A} {N}
    (a : ∀ x ∈ Ô A N, N / 9 < x) :
    Ė A N ⊆ À (N / 4 + 1) (N / 2) := by
  intro z c
  obtain ⟨x, b, rfl⟩ := ű.1 c
  exact fG (a x b) (Ö.1 b).2
lemma dS (A) (N) :
    #(ġ A N) + #(Ģ A N) =
      #(Ė A N) := by
  let e : É (ġ A N) (Ģ A N) := by
    rw [Ë]
    intro z b a
    let g := c2.1 b
    let f := ad.1 a
    omega
  let d : ġ A N ∪ Ģ A N =
      Ė A N := by
    ext z
    simp [ĥ, c2, ad]
    constructor
    · tauto
    · grind
  rw [← Ó e, d]
lemma ci {A} {N z}
    (a : ∀ x ∈ Ô A N, N / 9 < x)
    (h : z ∈ ġ A N) :
    z ∈ A ∧ z % 2 = 1 ∧ N < 4 * z ∧ 3 * z ≤ N := by
  let d := c2.1 h
  let ⟨x, f, c⟩ := ű.1 d.1
  let g := j2 (a x f) (by simpa [c] using d.2)
  rw [(c.symm.trans g.1)]
  exact ⟨((Ö.1 f).1), g.2⟩
lemma iV {A} {N z}
    (c : z ∈ Ģ A N) :
    ∃ x ∈ A, x ≤ N / 2 ∧ x ∣ 4 * z := by
  let ⟨x, a, d, b⟩ := dW.1
    (ad.1 c).1
  refine ⟨x, a, by omega, ?_⟩
  rw [← b]
  exact gy N x
lemma ik {A} {N z}
    (c : z ∈ Ģ A N) :
    ∃ x ∈ A, x ≤ N / 2 ∧ x ∣ 2 * z := by
  let ⟨x, a, d, b⟩ := dW.1
    (ad.1 c).1
  refine ⟨x, a, by omega, ?_⟩
  rw [← b]
  exact iA N x
lemma gg (S) :
    #(ì S 0 3) + #(ì S 1 3) +
      #(ì S 2 3) = #S := by
  simpa [qx, sum_range_zero, aY, ì] using
    Ÿ S 3 (by decide)
lemma e4 {A B} {N i}
    (O : Γ A) (g : A ⊆ À 1 N)
    (ν : B ⊆ À (2 * N / 9 + 1) (N / 3))
    (h : ∀ z ∈ B, z % 2 = 1)
    (n : ∀ z ∈ B, ∃ a ∈ A, a ≤ N / 2 ∧ a ∣ 6 * z)
    (γ : i = 1 ∨ i = 3) :
    #B + #(Î (Ç A N) i) ≤ N / 12 + 10 := by
  let H := Ç A N
  let K := Î H i
  let Q := ì K 0 3
  let W := ì K 1 3
  let V := ì K 2 3
  let S := Ì (H + H) (6 : Á 12)
  let U := Ì (À (4 * N / 3 + 1) (2 * N)) (6 : Á 12)
  have m := gg K
  change #Q + #W + #V = #K at m
  have ξ : K ⊆ À (2 * N / 3 + 1) N :=
    (ň (Ä _ _) (ċ g))
  have o : ∀ x ∈ H, x ∈ A ∧ N / 2 < x := by
    intro x c
    have υ := ü.1 c
    exact ⟨υ.1, by omega⟩
  have ψ : (ů (λ z ↦ 6 * z) B) ⊆ U := by
    intro w τ
    obtain ⟨z, e, rfl⟩ := ű.1 τ
    have G := Ű.1 (ν e)
    apply Ê.2
    constructor
    · exact Ű.2 ⟨by omega, by omega⟩
    · apply (Ų (6 * z) 6 12).2
      have ο := á z (by omega : 0 < 2)
      have χ := h z e
      omega
  have θ : S ⊆ U := by
    intro w τ
    have ζ := Ê.1 τ
    obtain ⟨x, c, y, p, rfl⟩ := Ą.1 ζ.1
    have E := Ű.1 (ċ g c)
    have M := Ű.1 (ċ g p)
    exact Ê.2 ⟨Ű.2 ⟨by omega, by omega⟩, ζ.2⟩
  have q := ŭ (k := 6) (t := N / 2) (by omega) O n o
    (Ä _ _) ψ θ
  have ε : U ⊆ À (4 * N / 3 + 1) (2 * N) := Ä _ _
  have α : ∀ z ∈ U, (z : Á 12) = 6 := by
    intro z e
    exact (Ê.1 e).2
  have μ := Û (6 : Á 12) ε α
  have C : S ⊆ À (4 * N / 3 + 1) (2 * N) := ň θ ε
  have v : ∀ z ∈ S, (z : Á 12) = 6 := by
    intro z e
    exact (Ê.1 e).2
  have β := Û (6 : Á 12) C v
  change #B + #S ≤ #U at q
  change 12 * #U ≤ (2 * N + 12) - (4 * N / 3 + 1) at μ
  change 12 * #S ≤ (2 * N + 12) - (4 * N / 3 + 1) at β
  have j : ∀ z ∈ B, (z : Á 2) = 1 := by
    intro z e
    apply (Ų z 1 2).2
    exact h z e
  have s := Û (1 : Á 2) ν j
  change 2 * #B ≤ (N / 3 + 2) - (2 * N / 9 + 1) at s
  have R {X Y : Ψ ℕ} (hX : X ⊆ K) (hY : Y ⊆ K)
      (hX3 : ∀ x ∈ X, x % 3 = 1) (hY3 : ∀ y ∈ Y, y % 3 = 2) :
      X + Y ⊆ S := by
    intro z e
    obtain ⟨x, c, y, p, rfl⟩ := Ą.1 e
    have d := ó.1 (hX c)
    have f := ó.1 (hY p)
    apply Ê.2
    constructor
    · exact ç d.1 f.1
    · apply (Ų (x + y) 6 12).2
      apply (qf (by norm_num : Ĝ 3 4)).1
      constructor <;> change _ % _ = _ % _
      · rw [ý, hX3 x c, hY3 y p]
      · rcases γ with rfl | rfl <;> omega
  have b : Q + Q ⊆ S := by
    intro z e
    obtain ⟨x, c, y, p, rfl⟩ := Ą.1 e
    have d := ÿ.1 c
    have f := ÿ.1 p
    have F := (ó.1 d.1).2
    have L := (ó.1 f.1).2
    apply Ê.2
    constructor
    · exact ç (ó.1 d.1).1
        (ó.1 f.1).1
    · apply (Ų (x + y) 6 12).2
      apply (qf (by norm_num : Ĝ 3 4)).1
      constructor <;> change _ % _ = _ % _
      · have ρ : x % 3 = 0 := by simpa using d.2
        have σ : y % 3 = 0 := by simpa using f.2
        rw [ý, ρ, σ]
      · rcases γ with rfl | rfl <;> omega
  have l : W + V ⊆ S := R (Ä _ _) (Ä _ _)
    (λ x c ↦ by simpa using (ÿ.1 c).2)
    (λ y p ↦ by simpa using (ÿ.1 p).2)
  by_cases Z : W.Nonempty
  · by_cases Δ : V.Nonempty
    · have u := ĝ Z Δ
      have κ := Å l
      have η : 2 * #Q ≤ #S + 1 := by
        obtain J | J := Q.eq_empty_or_nonempty
        · rw [J]
          simp
        · have ι := ĝ J J
          have D := Å b
          omega
      change #B + #K ≤ N / 12 + 10
      omega
    · have δ : #V = 0 := qp.2 (Ķ.1 Δ)
      have Ε : W ⊆ À (2 * N / 3 + 1) N := (ň (Ä _ _) ξ)
      obtain ⟨r, ω⟩ : ∃ r : Á 12, ∀ x ∈ W, (x : Á 12) = r := by
        refine ⟨((3 * i - 2) : ℕ), ?_⟩
        intro x c
        have d := ó.1 (ÿ.1 c).1
        apply (Ų x (3 * i - 2) 12).2
        apply (qf (by norm_num : Ĝ 3 4)).1
        constructor <;> change _ % _ = _ % _
        · rcases γ with rfl | rfl <;> simpa using (ÿ.1 c).2
        · rcases γ with rfl | rfl <;> omega
      have T := Û r Ε ω
      have η : 2 * #Q ≤ #S + 1 := by
        obtain J | J := Q.eq_empty_or_nonempty
        · rw [J]
          simp
        · have ι := ĝ J J
          have D := Å b
          omega
      change 12 * #W ≤ (N + 12) - (2 * N / 3 + 1) at T
      change #B + #K ≤ N / 12 + 10
      omega
  · have Β : #W = 0 := qp.2 (Ķ.1 Z)
    have Α : V ⊆ À (2 * N / 3 + 1) N := (ň (Ä _ _) ξ)
    obtain ⟨r, ω⟩ : ∃ r : Á 12, ∀ x ∈ V, (x : Á 12) = r := by
      refine ⟨((3 * i + 2) : ℕ), ?_⟩
      intro x c
      have d := ó.1 (ÿ.1 c).1
      apply (Ų x (3 * i + 2) 12).2
      apply (qf (by norm_num : Ĝ 3 4)).1
      constructor <;> change _ % _ = _ % _
      · rcases γ with rfl | rfl <;> simpa using (ÿ.1 c).2
      · rcases γ with rfl | rfl <;> omega
    have P := Û r Α ω
    have η : 2 * #Q ≤ #S + 1 := by
      obtain J | J := Q.eq_empty_or_nonempty
      · rw [J]
        simp
      · have ι := ĝ J J
        have D := Å b
        omega
    change 12 * #V ≤ (N + 12) - (2 * N / 3 + 1) at P
    change #B + #K ≤ N / 12 + 10
    omega
lemma e8 {A} {N i}
    (g : Γ A) (d : A ⊆ À 1 N)
    (b : ∀ x ∈ Ô A N, N / 9 < x)
    (f : i = 1 ∨ i = 3) :
    #(ġ A N) +
      #(Î (Ç A N) i) ≤ N / 12 + 10 := by
  let a : ∀ z ∈ (ġ A N), z ∈ A ∧ z % 2 = 1 ∧ N < 4 * z ∧ 3 * z ≤ N := by
    intro z c
    exact ci b c
  apply e4 g d
  · intro z c
    let e := a z c
    exact Ű.2 ⟨by omega, by omega⟩
  · intro z c
    exact (a z c).2.1
  · intro z c
    let e := a z c
    exact ⟨z, e.1, by omega, Į z 6⟩
  · exact f
lemma dU {A} {N}
    (β : Γ A) (g : A ⊆ À 1 N)
    (c : ∀ x ∈ Ô A N, N / 9 < x) :
    #(Ģ A N) +
      #(ä (Ç A N) 0) ≤ N / 6 + 4 := by
  let B := Ģ A N
  let E := ä (Ç A N) 0
  let T := B.image λ z ↦ 2 * z
  have j : #T = #B := by
    apply Ŝ.2
    intro x γ y δ s
    grind
  have t : T ⊆ À (2 * N / 3 + 1) N := by
    intro w e
    obtain ⟨z, k, rfl⟩ := ű.1 e
    have m := ad.1 k
    have v := Ű.1 (eh c m.1)
    exact Ű.2 ⟨by omega, by omega⟩
  have r : E ⊆ À (2 * N / 3 + 1) N :=
    (ň (Ä _ _) (ċ g))
  have f : É T E := by
    rw [Ë]
    intro w n q
    obtain ⟨z, k, o⟩ := ű.1 n
    obtain ⟨a, p, α, d⟩ := ik k
    have l := ü.1 (Ā.1 q).1
    apply β.q5 p l.1 (by omega)
    simpa [o] using d
  let W := T ∪ E
  have u : W ⊆ À (2 * N / 3 + 1) N := ĭ t r
  have b : ∀ w ∈ W, (w : Á 2) = 0 := by
    intro w e
    rcases ĥ.1 e with e | e
    · obtain ⟨z, k, rfl⟩ := ű.1 e
      rw [â]
      exact b0 2 z
    · apply (Ų w 0 2).2
      simpa using (Ā.1 e).2
  have h := Û (0 : Á 2) u b
  have i : #W = #T + #E := Ó f
  grind
lemma jx {A} {N}
    (a : ∀ x ∈ Ô A N, N / 9 < x)
    (i : ∀ x ∈ Ô A N, 3 ∣ x → x ≤ N / 3 → False) :
    36 * #(ġ A N) ≤ N + 72 := by
  let B := ġ A N
  let C := ì B 1 6
  let D := ì B 5 6
  have p : B ⊆ À (N / 4 + 1) (N / 3) := by
    intro z g
    have d := ci a g
    exact Ű.2 ⟨by omega, by omega⟩
  have k : #C + #D = #B := by
    have v : É C D := by
      rw [Ë]
      intro z m l
      have q := (ÿ.1 m).2
      have s := (ÿ.1 l).2
      omega
    have t : C ∪ D = B := by
      change ì B 1 6 ∪ ì B 5 6 = B
      ext z
      simp [ĥ, ÿ]
      constructor
      · tauto
      · intro g
        have d := ci a g
        have c : z ∈ Ô A N := Ö.2 ⟨d.1, by omega⟩
        have n : z % 3 ≠ 0 := by
          intro j
          exact i z c (qe j) (by omega)
        have u := á z (by omega : 0 < 6)
        have o : z % 6 % 2 = 1 := by
          rw [e1 z (by omega : 2 ∣ 6)]
          exact d.2.1
        have e : z % 6 % 3 ≠ 0 := by
          rw [e1 z (by omega : 3 ∣ 6)]
          exact n
        interval_cases z % 6 <;> simp_all
    rw [← Ó v, t]
  have b (r : ℕ) (hr : r = 1 ∨ r = 5) :
      6 * #(ì B r 6) ≤ (N / 3 + 6) - (N / 4 + 1) := by
    have w : ì B r 6 ⊆ À (N / 4 + 1) (N / 3) :=
      (ň (Ä _ _) p)
    have f : ∀ z ∈ ì B r 6, (z : Á 6) = (r : Á 6) := by
      intro z g
      apply (Ų z r 6).2
      exact (ÿ.1 g).2
    exact Û (r : Á 6) w f
  grind
lemma jf {A} {N}
    (κ : Γ A) (d : A ⊆ À 1 N)
    (b : ∀ x ∈ Ô A N, N / 9 < x) :
    2 * #(Ģ A N) + #(Ç A N) ≤ N / 3 + 12 ∨
      #(Ė A N) + #(Ç A N) ≤ N / 4 + 24 := by
  let B := Ė A N
  let η := ġ A N
  let W := Ģ A N
  let H := Ç A N
  let X := Î H 0
  let R := Î H 1
  let Y := Î H 2
  let P := Î H 3
  let E := ä H 0
  let O := ä H 1
  have m := dS A N
  change #η + #W = #B at m
  have ν : #X + #R + #Y + #P = #H := by
    let f : ℕ → ℕ := λ x ↦ x % 4
    have μ : (H : Set ℕ).MapsTo f (ś 4) := by
      intro x j
      exact Ō.2 (á _ (by omega))
    have h := kb μ
    simp only [qx, sum_range_zero] at h
    have l (r : ℕ) (hr : r < 4) : (Ů (λ x ↦ f x = r) H) = Î H r := by
      ext x
      simp [f, Î, eJ hr]
    rw [l 0 (by omega), l 1 (by omega), l 2 (by omega),
      l 3 (by omega)] at h
    change #H = 0 + #X + #R + #Y + #P at h
    omega
  have ξ := ŏ H
  change #E + #O = #H at ξ
  by_cases F : R.Nonempty
  · by_cases D : P.Nonempty
    · left
      let S := Ì (H + H) (0 : Á 4)
      let U := Ì (À (4 * N / 3 + 1) (2 * N)) (0 : Á 4)
      have ψ : R + P ⊆ S := by
        intro z g
        obtain ⟨x, j, y, o, rfl⟩ := Ą.1 g
        have c := ó.1 j
        have e := ó.1 o
        apply Ê.2
        constructor
        · exact ç c.1 e.1
        · rw [â, Ð,
            ý, c.2, e.2]
      have τ : X + X ⊆ S := by
        intro z g
        obtain ⟨x, j, y, o, rfl⟩ := Ą.1 g
        have c := ó.1 j
        have e := ó.1 o
        apply Ê.2
        exact ⟨ç c.1 e.1, by
          rw [â, Ð,
            ý, c.2, e.2]⟩
      have χ : Y + Y ⊆ S := by
        intro z g
        obtain ⟨x, j, y, o, rfl⟩ := Ą.1 g
        have c := ó.1 j
        have e := ó.1 o
        apply Ê.2
        exact ⟨ç c.1 e.1, by
          rw [â, Ð,
            ý, c.2, e.2]⟩
      have ρ := ĝ F D
      have C := Å ψ
      have v : 2 * #X ≤ #S + 1 := by
        obtain Q | Q := X.eq_empty_or_nonempty
        · rw [Q]
          simp
        · have G := ĝ Q Q
          have M := Å τ
          omega
      have β : 2 * #Y ≤ #S + 1 := by
        obtain Q | Q := Y.eq_empty_or_nonempty
        · rw [Q]
          simp
        · have G := ĝ Q Q
          have M := Å χ
          omega
      have u : ∀ z ∈ W, ∃ a ∈ A, a ≤ N / 2 ∧ a ∣ 4 * z := by
        intro z g
        exact iV g
      have n : ∀ x ∈ H, x ∈ A ∧ N / 2 < x := by
        intro x j
        have c := ü.1 j
        exact ⟨c.1, by omega⟩
      have ω : W.image (λ z ↦ 4 * z) ⊆ U := by
        intro w σ
        obtain ⟨z, g, rfl⟩ := ű.1 σ
        have γ := ad.1 g
        have K := Ű.1 (eh b γ.1)
        have θ := γ.2
        apply Ê.2
        exact ⟨Ű.2 ⟨by omega, by omega⟩, by
          rw [â]
          exact b0 4 z⟩
      have υ : S ⊆ U := by
        intro w σ
        have ε := Ê.1 σ
        obtain ⟨x, j, y, o, rfl⟩ := Ą.1 ε.1
        have J := Ű.1 (ċ d j)
        have L := Ű.1 (ċ d o)
        exact Ê.2 ⟨Ű.2 ⟨by omega, by omega⟩, ε.2⟩
      have ζ := ŭ (k := 4) (t := N / 2) (by omega) κ u n
        (Ä _ _) ω υ
      have ο : U ⊆ À (4 * N / 3 + 1) (2 * N) := Ä _ _
      have q : ∀ z ∈ U, (z : Á 4) = 0 := by
        intro z g
        exact (Ê.1 g).2
      have ι := Û (0 : Á 4) ο q
      change #W + #S ≤ #U at ζ
      change 4 * #U ≤ (2 * N + 4) - (4 * N / 3 + 1) at ι
      change 2 * #W + #H ≤ N / 3 + 12
      omega
    · right
      have p := e8 κ d b (i := 1) (ê rfl)
      have Z : #P = 0 := qp.2 (Ķ.1 D)
      have δ : #O = #R := by
        have ζ := aC H
        change #R + #P = #O at ζ
        omega
      have s := dU κ d b
      change #η + #R ≤ N / 12 + 10 at p
      change #W + #E ≤ N / 6 + 4 at s
      change #B + #H ≤ N / 4 + 24
      omega
  · right
    have p := e8 κ d b (i := 3) (ð rfl)
    have α : #R = 0 := qp.2 (Ķ.1 F)
    have δ : #O = #P := by
      have ζ := aC H
      change #R + #P = #O at ζ
      omega
    have s := dU κ d b
    change #η + #P ≤ N / 12 + 10 at p
    change #W + #E ≤ N / 6 + 4 at s
    change #B + #H ≤ N / 4 + 24
    omega
lemma jz {A} {N a len}
    (b : 3 ∣ a)
    (f : Í a 3 len ⊆
      Â A N 1 + Â A N 2) :
    Í (a / 3) 1 len ⊆ é A N := by
  intro z c
  let ⟨j, e, c⟩ := Ü.1 c
  apply Ľ.2
  refine ⟨a + 3 * j, ?_, ?_, ?_⟩
  · apply Ê.2
    constructor
    · apply Ś
        (show Â A N 1 ⊆ Æ A N from Ä _ _)
        (show Â A N 2 ⊆ Æ A N from Ä _ _)
      apply f
      exact Ü.2 ⟨j, e, rfl⟩
    · rw [â]
      exact ⟨a / 3 + j, by
        have := Ŵ b
        omega⟩
  · omega
  · omega
lemma c5 {S} {L U}
    (j : S ⊆ À L U) (m : ∀ z ∈ S, z % 3 ≠ 0) :
    3 * #S ≤ 2 * ((U + 3) - L) := by
  let q := ì S 1 3
  let A := ì S 2 3
  have o : #q + #A = #S := by
    have k : É q A := by
      rw [Ë]
      intro z b d
      have f := (ÿ.1 b).2
      have g := (ÿ.1 d).2
      omega
    have i : q ∪ A = S := by
      change ì S 1 3 ∪ ì S 2 3 = S
      ext z
      simp [ĥ, ÿ]
      constructor
      · tauto
      · intro c
        have p := á z (by omega : 0 < 3)
        have n := m z c
        interval_cases z % 3 <;> simp_all
    rw [← Ó k, i]
  have a (r : ℕ) :
      3 * #(ì S r 3) ≤ (U + 3) - L := by
    have e : ì S r 3 ⊆ À L U := (ň (Ä _ _) j)
    have l : ∀ z ∈ ì S r 3, (z : Á 3) = (r : Á 3) := by
      intro z c
      apply (Ų z r 3).2
      exact (ÿ.1 c).2
    exact Û (r : Á 3) e l
  have f := a 1
  have g := a 2
  grind
lemma ef {S} {L U}
    (m : S ⊆ À L U) (b : ∀ z ∈ S, z % 2 = 0)
    (n : ∀ z ∈ S, z % 3 ≠ 0) :
    6 * #S ≤ 2 * ((U + 6) - L) := by
  let A := ì S 2 6
  let B := ì S 4 6
  have p : #A + #B = #S := by
    have l : É A B := by
      rw [Ë]
      intro z f e
      have g := (ÿ.1 f).2
      have j := (ÿ.1 e).2
      omega
    have k : A ∪ B = S := by
      change ì S 2 6 ∪ ì S 4 6 = S
      ext z
      simp [ĥ, ÿ]
      constructor
      · tauto
      · intro c
        have q := á z (by omega : 0 < 6)
        have g : z % 6 % 2 = 0 := by
          rw [e1 z (by omega : 2 ∣ 6)]
          exact b z c
        have d : z % 6 % 3 ≠ 0 := by
          rw [e1 z (by omega : 3 ∣ 6)]
          exact n z c
        interval_cases z % 6 <;> simp_all
    rw [← Ó l, k]
  have a (r : ℕ) :
      6 * #(ì S r 6) ≤ (U + 6) - L := by
    have i : ì S r 6 ⊆ À L U := (ň (Ä _ _) m)
    have o : ∀ z ∈ ì S r 6, (z : Á 6) = (r : Á 6) := by
      intro z c
      apply (Ų z r 6).2
      exact (ÿ.1 c).2
    exact Û (r : Á 6) i o
  have g := a 2
  have j := a 4
  grind
lemma gl {N x} (g : N < 3 * x) :
    Þ 0 N 3 x = x := by
  let c : 0 < x := by omega
  let d : ù 0 N 3 x = 0 := by
    by_contra hn
    let e : 0 < ù 0 N 3 x := by omega
    let f := dA (b := 0) (T := N) (q := 3) (a := x)
      (by omega) c (j := 0) e
    simp at f
    omega
  simp [Þ, d]
noncomputable def a9 (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  Ů (λ z ↦ z ∉ ï A N) (à A N)
lemma fV {A} {N} :
    ï A N ⊆ à A N := by
  intro x b
  let a := ħ.1 b
  apply ŧ.2
  exact ⟨x, a.1, a.2.2, gl (by omega)⟩
lemma j1 (A) (N) :
    #(a9 A N) + #(ï A N) =
      #(à A N) := by
  let f : É (a9 A N) (ï A N) := by
    rw [Ë]
    intro z a b
    exact (Ŋ.1 a).2 b
  let e : a9 A N ∪ ï A N = à A N := by
    ext z
    simp only [a9, ĥ, Ŋ]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact fV h
    · tauto
  rw [← Ó f, e]
lemma bQ {A : Ψ ℕ} {N q len z : ℕ}
    (n : Γ A) (a : A ⊆ À 1 N)
    (p : Í q 1 len ⊆ é A N)
    (h : z ∈ à A N) (e : 3 ∣ z)
    (j : z ≤ 3 * len) (g : 2 * z ≤ N) : False := by
  let ⟨x, f, o, d⟩ := ŧ.1 h
  let l := n.q7 a f
  let c : 0 < z := by
    rw [← d, Þ]
    positivity
  let b : x ∣ z := by rw [← d]; exact ź 0 N 3 x
  let m:= qc c b
  let k : 3 ∣ x := by
    rw [← d, Þ] at e
    rcases (show qJ 3 by norm_num).dvd_mul.1 e with i | i
    · have : 3 ∣ 2 := (show qJ 3 by norm_num).dvd_of_dvd_pow i
      norm_num at this
    · exact i
  exact cS n a p f k
    (by omega) (by omega)
lemma jj {A : Ψ ℕ} {N z : ℕ}
    (δ : Γ A) (g : A ⊆ À 1 N)
    (r : ∀ x ∈ Ô A N, 3 ∣ x → x ≤ N / 3 → False)
    (w : z ∈ a9 A N) (b : N < 2 * z) :
    z % 2 = 0 ∧ z % 3 ≠ 0 := by
  have d := Ŋ.1 w
  have s := Ē.1 (Ġ δ g d.1)
  obtain ⟨x, i, ε, m⟩ := ŧ.1 d.1
  have α := δ.q7 g i
  have l : 0 < z := by omega
  have c : x ∣ z := by rw [← m]; exact ź 0 N 3 x
  have p:= qc l c
  have h : x ≠ z := by
    intro e
    apply d.2
    apply ħ.2
    exact ⟨by simpa [e] using i, b, s.2.2⟩
  have β:= lt_of_le_of_ne p h
  have v : 2 * x ≤ z := by
    obtain ⟨k, ζ⟩ := c
    have u : 2 ≤ k := by
      by_contra hn
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp_all
    calc
      2 * x = x * 2 := by omega
      _ ≤ x * k := È x u
      _ = z := ζ.symm
  constructor
  · by_contra hodd
    have γ := á z (by omega : 0 < 2)
    have n : z % 2 = 1 := by omega
    have e := eo (T := N) (q := 3) (a := x)
    apply h
    rw [m] at e
    exact (e n).symm
  · intro f
    have o:= qe f
    have t : 3 ∣ x := by
      rw [← m, Þ] at o
      rcases (show qJ 3 by norm_num).dvd_mul.1 o with y | y
      · have : 3 ∣ 2 := (show qJ 3 by norm_num).dvd_of_dvd_pow y
        norm_num at this
      · exact y
    have j : x ∈ Ô A N := Ö.2 ⟨i, by omega⟩
    exact r x j t (by omega)
lemma dB {q len z} :
    z ∈ Í q 1 len ↔ q ≤ z ∧ z < q + len := by
  constructor
  · intros;simp_all;omega
  · rintro ⟨j, f⟩
    apply Ü.2
    exact ⟨z - q, by omega, by omega⟩
lemma fx (S : Ψ ℕ) (t) :
    #(S.filter λ z ↦ z < t) + #(S.filter λ z ↦ t ≤ z) = #S := by
  simpa [not_lt] using S.card_filter_add_card_filter_not (λ z ↦ z < t)
lemma bj (S : Ψ ℕ) (t) :
    #(S.filter λ z ↦ z ≤ t) + #(S.filter λ z ↦ t < z) = #S := by
  simpa [Nat.lt_add_one_iff] using fx S (t + 1)
lemma dg {A : Ψ ℕ} {N q len : ℕ}
    (u : Γ A) (b : A ⊆ À 1 N)
    (F : (N + 1) / 2 < 3 * #(Æ A N))
    (μ : 6 * #(Ç A N) < N + 144)
    (β : 0 < len)
    (ω : 2 * #(Æ A N) ≤ 3 * (len + 1))
    (o : Í q 1 len ⊆ é A N) :
    3 * #A ≤ N + 100000 := by
  let V := Æ A N
  let Y := ï A N
  let H := Ç A N
  let B := à A N
  let D := a9 A N
  let I := Í q 1 len
  let ψ : I ⊆ é A N := by simpa [I] using o
  let υ : #I = len := aB (by omega)
  let Ο : I ⊆ À (N / 3 + 1) (2 * N / 3) :=
    (ň ψ (Ţ b))
  let Υ : q ∈ I := Ü.2 ⟨0, β, by simp⟩
  let L := Ű.1 (Ο Υ)
  let Ν : B ⊆ À (N / 3 + 1) (2 * N / 3) := by
    intro z c
    let a := Ē.1 (Ġ u b c)
    exact Ű.2 ⟨by omega, by omega⟩
  let s : D ⊆ À (N / 3 + 1) (2 * N / 3) :=
    (ň (Ä _ _) Ν)
  let l : É B I :=
    (ae u b).mono subset_rfl ψ
  let ß : É D I := l.mono (Ä _ _) subset_rfl
  let Τ := Ő u b
  change #B + #H = #A at Τ
  let È := j1 A N
  change #D + #Y = #B at È
  let X := š b
  change #Y + #H = #V at X
  let r : #V = #Y + #H := X.symm
  let â : #D + #V = #A := by omega
  change 2 * #V ≤ 3 * (len + 1) at ω
  let Ú := ω
  by_cases v7 : #H + 3 ≤ 2 * #Y
  · let Ð : #H ≤ len := by omega
    let ã : #I ≤ #(é A N) := Å ψ
    let Ø : #H ≤ #(é A N) := by omega
    let G := bw u b
    change #B + #(é A N) ≤
      #(À (N / 3 + 1) (2 * N / 3)) at G
    let á : 3 * #(À (N / 3 + 1) (2 * N / 3)) ≤ N + 2 := by
      simp
      omega
    omega
  let Ù : 2 * #Y < #H + 3 := by omega
  change 6 * #H < N + 144 at μ
  let Õ : N / 9 ≤ len := by grind
  let p : ∀ x ∈ Ô A N, N / 9 < x := by
    intro x O
    by_contra Ξ
    exact iJ u b ψ (Ö.1 O).1
      (by omega) (Ö.1 O).2
  let ε : ∀ x ∈ Ô A N, 3 ∣ x → x ≤ N / 3 → False := by
    intro x O Λ Á
    exact cS u b ψ
      (Ö.1 O).1 Λ (by omega) (Ö.1 O).2
  let C := Ė A N
  let Ρ := ġ A N
  let Î := Ģ A N
  let χ := gW u ε
  change #C = #(Ô A N) at χ
  let θ := dS A N
  change #Ρ + #Î = #C at θ
  let κ := jx p ε
  change 36 * #Ρ ≤ N + 72 at κ
  let Â := Ŗ b
  change #(Ô A N) + #V = #A at Â
  by_cases δ : 3 * #A ≤ N + 300
  · omega
  let Ò : 5 * N ≤ 24 * #V + 20000 := by
    rcases jf u b p with τ | Ζ <;> grind
  let Þ : 4 * #V ≤ N + 200 := by omega
  let Ï : 5 * N / 12 ≤ 3 * len + 2000 := by omega
  let e : ∀ z ∈ D, N < 2 * z → z % 2 = 0 ∧ z % 3 ≠ 0 := by
    intro z c Θ
    exact jj u b ε c Θ
  have Α {z : ℕ} (J : z ∈ B) : ¬(q ≤ z ∧ z < q + len) := by
    intro m
    exact (Ë.1 l) J (dB.2 m)
  by_cases w5 : 5 * N / 12 < q
  · let Ε := Ů (λ z ↦ z ≤ 5 * N / 12) B
    let Ι := Ů (λ z ↦ 5 * N / 12 < z) B
    let P := Ů (λ z ↦ z ≤ 3 * len) Ε
    let E := Ů (λ z ↦ 3 * len < z) Ε
    let ρ := bj B (5 * N / 12)
    change #Ε + #Ι = #B at ρ
    let f := bj Ε (3 * len)
    change #P + #E = #Ε at f
    let w : P ⊆ À (N / 3 + 1) (5 * N / 12) := by
      intro z c
      let a := Ŋ.1 c
      let y := Ŋ.1 a.1
      let g := Ű.1 (Ν y.1)
      exact Ű.2 ⟨g.1, y.2⟩
    let v : ∀ z ∈ P, z % 3 ≠ 0 := by
      intro z c α
      let a := Ŋ.1 c
      let J := (Ŋ.1 a.1).1
      exact bQ u b ψ J
        (qe α) a.2 (by
          let y := Ŋ.1 a.1
          omega)
    let j := c5 w v
    change 3 * #P ≤ 2 * ((5 * N / 12 + 3) - (N / 3 + 1)) at j
    let γ : E ⊆ À (3 * len + 1) (5 * N / 12) := by
      grind
    let i := ī γ
    change #E ≤ (5 * N / 12 + 1) - (3 * len + 1) at i
    let n : #E ≤ 2000 := by omega
    let Q : Ι ⊆ À (5 * N / 12 + 1) (2 * N / 3) := by
      grind
    let ξ : I ⊆ À (5 * N / 12 + 1) (2 * N / 3) := by
      intro z c
      let m := dB.1 c
      let g := Ű.1 (Ο c)
      exact Ű.2 ⟨by omega, g.2⟩
    let k := Ũ
      (l.mono (Ä _ _) subset_rfl) Q ξ
    let t := ī
      (S := À (5 * N / 12 + 1) (2 * N / 3)) (subset_rfl)
    change #Ι + #I ≤ #(À (5 * N / 12 + 1) (2 * N / 3)) at k
    change #(À (5 * N / 12 + 1) (2 * N / 3)) ≤
      (2 * N / 3 + 1) - (5 * N / 12 + 1) at t
    rw [υ] at k
    omega
  · let Ý : q ≤ 5 * N / 12 := by omega
    let Ñ : q ≤ 3 * len + 2000 := by omega
    by_cases v9 : N < 2 * (q + len)
    · let T := Ů (λ z ↦ z < q) D
      let Β := Ů (λ z ↦ q + len ≤ z) D
      let P := Ů (λ z ↦ z ≤ 3 * len) T
      let E := Ů (λ z ↦ 3 * len < z) T
      let ο : #T + #Β = #D := by
        let Μ : É T Β := by
          rw [Ë]
          intro z d M
          let W := (Ŋ.1 d).2
          let Ì := (Ŋ.1 M).2
          omega
        let Κ : T ∪ Β = D := by
          ext z
          simp [T, Β, ĥ, Ŋ]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro c
            let Ξ := Α ((Ä _ _) c)
            by_cases W : z < q
            · exact ê ⟨c, W⟩
            · exact ð ⟨c, by omega⟩
        rw [← Ó Μ, Κ]
      let f := bj T (3 * len)
      change #P + #E = #T at f
      let w : P ⊆ À (N / 3 + 1) (q - 1) := by
        intro z c
        let a := Ŋ.1 c
        let d := Ŋ.1 a.1
        let g := Ű.1 (s d.1)
        exact Ű.2 ⟨g.1, by omega⟩
      let v : ∀ z ∈ P, z % 3 ≠ 0 := by
        intro z c α
        let a := Ŋ.1 c
        let d := Ŋ.1 a.1
        exact bQ u b ψ
          ((Ä _ _) d.1) (qe α)
          a.2 (by let g := Ű.1 (s d.1); omega)
      let j := c5 w v
      change 3 * #P ≤ 2 * ((q - 1 + 3) - (N / 3 + 1)) at j
      let γ : E ⊆ À (3 * len + 1) (q - 1) := by
        intro z c
        let a := Ŋ.1 c
        let d := Ŋ.1 a.1
        exact Ű.2 ⟨by omega, by omega⟩
      let i := ī γ
      change #E ≤ (q - 1 + 1) - (3 * len + 1) at i
      let n : #E ≤ 2000 := by omega
      let Ã : Β ⊆ À (q + len) (2 * N / 3) := by
        intro z c
        let a := Ŋ.1 c
        let g := Ű.1 (s a.1)
        exact Ű.2 ⟨a.2, g.2⟩
      let η : ∀ z ∈ Β, z % 2 = 0 := by
        intro z c
        let a := Ŋ.1 c
        exact (e z a.1 (by omega)).1
      let Φ : ∀ z ∈ Β, z % 3 ≠ 0 := by
        intro z c
        let a := Ŋ.1 c
        exact (e z a.1 (by omega)).2
      let ι := ef Ã η Φ
      change 6 * #Β ≤ 2 * ((2 * N / 3 + 6) - (q + len)) at ι
      omega
    · let K : 2 * (q + len) ≤ N := by omega
      let T := Ů (λ z ↦ z < q) D
      let R := Ů (λ z ↦ q + len ≤ z) D
      let P := Ů (λ z ↦ z ≤ 3 * len) T
      let E := Ů (λ z ↦ 3 * len < z) T
      let Η := Ů (λ z ↦ 2 * z ≤ N) R
      let Δ := Ů (λ z ↦ N < 2 * z) R
      let ο : #T + #R = #D := by
        let Μ : É T R := by
          rw [Ë]
          intro z d M
          let W := (Ŋ.1 d).2
          let Ì := (Ŋ.1 M).2
          omega
        let Κ : T ∪ R = D := by
          ext z
          simp [T, R, ĥ, Ŋ]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro c
            let Ξ := Α ((Ä _ _) c)
            by_cases W : z < q
            · exact ê ⟨c, W⟩
            · exact ð ⟨c, by omega⟩
        rw [← Ó Μ, Κ]
      let Û : #Η + #Δ = #R := by
        simpa [Η, Δ, not_le] using R.card_filter_add_card_filter_not (λ z ↦ 2 * z ≤ N)
      let f := bj T (3 * len)
      change #P + #E = #T at f
      let w : P ⊆ À (N / 3 + 1) (q - 1) := by
        intro z c
        let a := Ŋ.1 c
        let d := Ŋ.1 a.1
        let g := Ű.1 (s d.1)
        exact Ű.2 ⟨g.1, by omega⟩
      let v : ∀ z ∈ P, z % 3 ≠ 0 := by
        intro z c α
        let a := Ŋ.1 c
        let d := Ŋ.1 a.1
        exact bQ u b ψ
          ((Ä _ _) d.1) (qe α)
          a.2 (by let g := Ű.1 (s d.1); omega)
      let j := c5 w v
      change 3 * #P ≤ 2 * ((q - 1 + 3) - (N / 3 + 1)) at j
      let γ : E ⊆ À (3 * len + 1) (q - 1) := by
        intro z c
        let a := Ŋ.1 c
        let d := Ŋ.1 a.1
        exact Ű.2 ⟨by omega, by omega⟩
      let i := ī γ
      change #E ≤ (q - 1 + 1) - (3 * len + 1) at i
      let n : #E ≤ 2000 := by omega
      let Χ : Η ⊆ À (q + len) (N / 2) := by
        intro z c
        let a := Ŋ.1 c
        let Ê := Ŋ.1 a.1
        exact Ű.2 ⟨Ê.2, by omega⟩
      let σ := ī Χ
      change #Η ≤ (N / 2 + 1) - (q + len) at σ
      let Z : Δ ⊆ À (N / 2 + 1) (2 * N / 3) := by
        intro z c
        let a := Ŋ.1 c
        let g := Ű.1 (s ((Ä _ _) a.1))
        exact Ű.2 ⟨by omega, g.2⟩
      let ζ : ∀ z ∈ Δ, z % 2 = 0 := by
        intro z c
        let a := Ŋ.1 c
        exact (e z ((Ä _ _) a.1) a.2).1
      let U : ∀ z ∈ Δ, z % 3 ≠ 0 := by
        intro z c
        let a := Ŋ.1 c
        exact (e z ((Ä _ _) a.1) a.2).2
      let ν := ef Z ζ U
      change 6 * #Δ ≤ 2 * ((2 * N / 3 + 6) - (N / 2 + 1)) at ν
      omega
lemma gS {A} {N a : ℕ}
    (j : Γ A) (e : A ⊆ À 1 N)
    (q : (ř (Â A N 1)))
    (w : (ř (Â A N 2)))
    (d : (N + 1) / 2 < 3 * #(Æ A N))
    (h : 2 * #(Æ A N) ≤
      3 * (#(Â A N 1) + #(Â A N 2)))
    (c : 6 * #(Ç A N) < N + 144)
    (g : 3 ∣ a)
    (i : Í a 3 (#(Â A N 1) +
      #(Â A N 2) - 1) ⊆
        Â A N 1 + Â A N 2) :
    3 * #A ≤ N + 100000 := by
  let len := #(Â A N 1) +
    #(Â A N 2) - 1
  have B : 0 < #(Â A N 1) := card_pos.2 q
  have C : 0 < #(Â A N 2) := card_pos.2 w
  let b : 0 < len := by omega
  let f : 2 * #(Æ A N) ≤ 3 * (len + 1) := by omega
  let k : Í (a / 3) 1 len ⊆ é A N := by
    apply jz g
    simpa [len] using i
  exact dg j e d c b f k
lemma iU {A : Ψ ℕ} {N a d : ℕ}
    (k : (ř (Â A N 0)))
    (e : Í a d (2 * #(Â A N 0) - 1) ⊆
      Â A N 0 + Â A N 0) :
    3 ∣ a := by
  let b : 0 < 2 * #(Â A N 0) - 1 := by grind
  let j : a ∈ Â A N 0 + Â A N 0 :=
    e (Ü.2 ⟨0, b, by simp⟩)
  let ⟨x, c, y, i, f⟩ := Ą.1 j
  subst a
  rw [Ð, ý]
  simp_all
lemma fQ {A : Ψ ℕ} {N a d : ℕ}
    (j : A ⊆ À 1 N) (ξ : 1000 ≤ N)
    (F : (ř (Â A N 0)))
    (i : (N + 1) / 2 < 3 * #(Æ A N))
    (n : #(Æ A N) ≤
      3 * #(Â A N 0))
    (τ : 0 < d)
    (ζ : Í a d (2 * #(Â A N 0) - 1) ⊆
      Â A N 0 + Â A N 0)
    (c : ã
      (Â A N 0 + Â A N 0) d) :
    d = 3 ∨ d = 6 ∨ d = 9 := by
  let V := Æ A N
  let C := Â A N 0
  have D : C ⊆ V := Ä _ _
  have G : C ⊆ À (N / 2 + 1) N :=
    D.trans (Ď j)
  have E : ã C d := Ĩ F c
  obtain ⟨r, ν⟩ := E
  have g := Û r G ν
  change (N + 1) / 2 < 3 * #V at i
  change #V ≤ 3 * #C at n
  have h : N / 18 + 1 ≤ #C := by omega
  have σ:= card_pos.2 F
  have γ : 2 ≤ 2 * #C - 1 := by omega
  have e : 0 < 2 * #C - 1 := by omega
  have f : 1 < 2 * #C - 1 := by omega
  have p : a ∈ C + C := ζ (Ü.2 ⟨0, e, by simp⟩)
  have o : a + d ∈ C + C := by
    apply ζ
    exact Ü.2 ⟨1, f, by simp⟩
  have b : ∀ z ∈ C + C, 3 ∣ z := by
    intro z μ
    obtain ⟨x, η, y, ι, rfl⟩ := Ą.1 μ
    have θ := (æ.1 η).2
    have κ := (æ.1 ι).2
    rw [Ð, ý]
    omega
  have s := b a p
  have m := b (a + d) o
  have w : 3 ∣ d := by omega
  have δ : d < 12 := by
    by_contra hn
    have l : 12 ≤ d := by omega
    obtain ⟨k, α⟩ : ∃ k, #C = k + 1 :=
      cB (card_ne_zero.2 F)
    have t : d * k ≤ N - (N / 2 + 1) := by
      rw [α, Ĥ, qD] at g
      have q : (N + d) - (N / 2 + 1) = N - (N / 2 + 1) + d := by omega
      rw [q] at g
      omega
    have β:= Õ k l
    rw [α] at h
    omega
  obtain ⟨k, α⟩ := w
  omega
lemma jG {A : Ψ ℕ} {N a : ℕ}
    (H : Γ A) (p : A ⊆ À 1 N)
    (J : 1000 ≤ N)
    (Q : (ř (Â A N 0)))
    (l : (N + 1) / 2 < 3 * #(Æ A N))
    (t : #(Æ A N) ≤
      3 * #(Â A N 0))
    (E : 3 ∣ a)
    (C : Í a 9 (2 * #(Â A N 0) - 1) ⊆
      Â A N 0 + Â A N 0)
    (e : ã
      (Â A N 0 + Â A N 0) 9) :
    (a / 3) % 3 ≠ 0 := by
  let V := Æ A N
  let O := Â A N 0
  intro ω
  have K : 0 < #O := card_pos.2 Q
  have f : 0 < 2 * #O - 1 := by omega
  have ε : a ∈ O + O := by
    apply C
    exact Ü.2 ⟨0, f, by simp⟩
  obtain ⟨u, θ, v, ψ, ξ⟩ := Ą.1 ε
  have ο : 9 ∣ a := by
    grind
  have i : (u + v) % 9 = 0 := by omega
  have P : ã O 9 := Ĩ Q e
  obtain ⟨r, γ⟩ := P
  have c : ∀ x ∈ O, 9 ∣ x := by
    intro x L
    have B : x % 9 = u % 9 :=
      (Ò x u 9).1 ((γ x L).trans (γ u θ).symm)
    have D : v % 9 = u % 9 :=
      (Ò v u 9).1 ((γ v ψ).trans (γ u θ).symm)
    have ι : x % 3 = 0 := by
      simpa using (æ.1 L).2
    have η : u % 3 = 0 := by
      simpa using (æ.1 θ).2
    have β : x % 9 % 3 = 0 := by
      rw [e1 x (by norm_num : 3 ∣ 9)]
      exact ι
    have δ : u % 9 % 3 = 0 := by
      rw [e1 u (by norm_num : 3 ∣ 9)]
      exact η
    have υ := á x (by omega : 0 < 9)
    have σ := á u (by omega : 0 < 9)
    have τ := á v (by omega : 0 < 9)
    rw [ý] at i
    rw [Ð]
    interval_cases x % 9 <;> interval_cases u % 9 <;>
      interval_cases v % 9 <;> omega
  let W := O.image λ x ↦ x / 9
  have M : O ⊆ A :=
    (ň (Ä _ _) (gk A N 1 2 1 1))
  have ν : Γ W := by
    exact (H.mono M).q8 (by omega) c
  have y : #W = #O := by
    apply Ŝ.2
    exact i3 (r := 0) (q := 9) (by omega) λ x L ↦
      Ð.1 (c x L)
  have h : ř W := Q.image _
  have n : W ⊆ À (N / 18 + 1) (N / 9) := by
    intro z F
    obtain ⟨x, L, rfl⟩ := ű.1 F
    have κ := ñ.1 (æ.1 L).1
    have ζ := Ŵ (c x L)
    apply Ű.2
    constructor <;> omega
  let s := W.min' h
  have k : s ∈ W := W.min'_mem h
  have d : ∀ x ∈ W, s ≤ x := λ x L ↦ W.min'_le x L
  have G := Ű.1 (n k)
  have m : 0 < s := by omega
  have μ : W ⊆ À s (N / 9) := by
    intro x L
    exact Ű.2 ⟨d x L, (Ű.1 (n L)).2⟩
  have b := ī μ
  have o : ∀ x ∈ W, x ≤ 2 * s := by
    intro x L
    have χ := Ű.1 (n L)
    grind
  have w : W = {s} ∪ č W s := by
    ext x
    simp [ĥ, al, ş]
    constructor
    · intro L
      by_cases j : x = s
      · exact ê j
      · exact ð ⟨L, by have := d x L; omega, o x L⟩
    · grind
  have ρ : É ({s} : Ψ ℕ) (č W s) := by simp
  have g : #W = 1 + #(č W s) := by
    grind
  have α := dt ν k m
  grind
lemma f8 {A} {N C a : ℕ}
    (q : Γ A) (b : A ⊆ À 1 N)
    (s : 1000 ≤ N)
    (E : (ř (Â A N 0)))
    (d : (N + 1) / 2 < 3 * #(Æ A N))
    (f : #(Æ A N) ≤
      3 * #(Â A N 0))
    (e : 3 ∣ a)
    (t : Í a 9 (2 * #(Â A N 0) - 1) ⊆
      Â A N 0 + Â A N 0)
    (c : ã
      (Â A N 0 + Â A N 0) 9)
    (l : ą C (N / 6)
      ((ô A N 3 2).image λ x ↦ x / 3)) :
    ą C N A := by
  let V := Æ A N
  let D := Â A N 0
  let len := 2 * #D - 1
  change #V ≤ 3 * #D at f
  change (N + 1) / 2 < 3 * #V at d
  let w:= card_pos.2 E
  have B : ã D 9 := Ĩ E c
  let ⟨r, v⟩ := B
  have F : D ⊆ À (N / 2 + 1) N :=
    (ň (Ä _ _) (Ď b))
  let m := Û r F v
  change 9 * #D ≤ (N + 9) - (N / 2 + 1) at m
  let h : 6 * #V ≤ N + 18 := by omega
  let k : N / 9 ≤ len := by omega
  let i : Í (a / 3) 3 len ⊆ é A N := by
    intro z p
    let ⟨j, u, p⟩ := Ü.1 p
    apply Ľ.2
    refine ⟨a + 9 * j, ?_, ?_, ?_⟩
    · apply Ê.2
      constructor
      · apply Ś
          (show D ⊆ Æ A N from Ä _ _)
          (show D ⊆ Æ A N from Ä _ _)
        apply t
        exact Ü.2 ⟨j, u, rfl⟩
      · rw [â]
        exact ⟨a / 3 + 3 * j, by
          have := Ŵ e
          omega⟩
    · omega
    · omega
  exact i1 q b s h (di q b k (jG q b s E d f e t c) i) l
lemma fD {A} {N a : ℕ}
    (q : Γ A) (e : A ⊆ À 1 N)
    (F : (ř (Â A N 0)))
    (k : #(Æ A N) ≤
      3 * #(Â A N 0))
    (f : 3 ∣ a)
    (p : Í a 6 (2 * #(Â A N 0) - 1) ⊆
      Â A N 0 + Â A N 0)
    (d : ã
      (Â A N 0 + Â A N 0) 6) :
    3 * #A ≤ N + 18 := by
  let V := Æ A N
  let B := Â A N 0
  let len := 2 * #B - 1
  change #V ≤ 3 * #B at k
  have C : ã B 6 := Ĩ F d
  let ⟨r, n⟩ := C
  have E : B ⊆ À (N / 2 + 1) N :=
    (ň (Ä _ _) (Ď e))
  let i := Û r E n
  change 6 * #B ≤ (N + 6) - (N / 2 + 1) at i
  let h : 4 * #V ≤ N + 12 := by omega
  let c : 2 * #V ≤ 3 * len + 3 := by omega
  let b : #V ≤ len + #B + 1 := by omega
  let g : Í (a / 3) 2 len ⊆ é A N := by
    intro z l
    let ⟨j, o, l⟩ := Ü.1 l
    apply Ľ.2
    refine ⟨a + 6 * j, ?_, ?_, ?_⟩
    · apply Ê.2
      constructor
      · apply Ś
          (show B ⊆ Æ A N from Ä _ _)
          (show B ⊆ Æ A N from Ä _ _)
        apply p
        exact Ü.2 ⟨j, o, rfl⟩
      · rw [â]
        exact ⟨a / 3 + 2 * j, by
          have := Ŵ f
          omega⟩
    · omega
    · omega
  exact e0 q e h c b g
lemma iq {A} {N a : ℕ}
    (n : Γ A) (f : A ⊆ À 1 N)
    (B : (ř (Â A N 0)))
    (d : (N + 1) / 2 < 3 * #(Æ A N))
    (g : #(Æ A N) ≤
      3 * #(Â A N 0))
    (c : 6 * #(Ç A N) < N + 144)
    (e : 3 ∣ a)
    (m : Í a 3 (2 * #(Â A N 0) - 1) ⊆
      Â A N 0 + Â A N 0) :
    3 * #A ≤ N + 100000 := by
  let V := Æ A N
  let k := Â A N 0
  let len := 2 * #k - 1
  change #V ≤ 3 * #k at g
  let p : 0 < #k := card_pos.2 B
  let b : 0 < len := by omega
  let h : 2 * #V ≤ 3 * (len + 1) := by omega
  let o : Í (a / 3) 1 len ⊆ é A N := by
    intro z i
    let ⟨j, l, i⟩ := Ü.1 i
    apply Ľ.2
    refine ⟨a + 3 * j, ?_, ?_, ?_⟩
    · apply Ê.2
      constructor
      · apply Ś
          (show k ⊆ Æ A N from Ä _ _)
          (show k ⊆ Æ A N from Ä _ _)
        apply m
        exact Ü.2 ⟨j, l, rfl⟩
      · rw [â]
        exact ⟨a / 3 + j, by
          have := Ŵ e
          omega⟩
    · omega
    · omega
  exact dg n f d c b h o
lemma co {A : Ψ ℕ} (q : Γ A)
    {a b i j} (s : a ∈ A) (l : b ∈ A) (p : 0 < a)
    (r : 0 < b) : 3 ^ i * a ≠ 2 * (3 ^ j * b) := by
  intro d
  rcases le_total i j with n | hji
  · let o : 3 ^ j = 3 ^ i * 3 ^ (j - i) := by
      rw [← pow_add, aP n]
    rw [o, ĉ, ← ĉ 2 (3 ^ i), î 2 (3 ^ i),
      ĉ] at d
    let c : a = 2 * (3 ^ (j - i) * b) :=
      ē (bC (by omega : 0 < 3)) d
    let f : b < a := by
      let u : 1 ≤ 3 ^ (j - i) :=
        qM.2 (pow_ne_zero _ (by omega))
      nlinarith
    apply q.q5 l s f
    exact ⟨2 * 3 ^ (j - i), by simpa [ĉ, î, mul_left_comm]
      using c⟩
  · by_cases e : i = j
    · subst i
      let h : 3 ^ j * a = 3 ^ j * (2 * b) := by grind
      have := ē (bC (by omega : 0 < 3)) h
      let f : b < a := by nlinarith
      apply q.q5 l s f
      exact ⟨2, by omega⟩
    · let g:= lt_of_le_of_ne hji (Ne.symm e)
      let o : 3 ^ i = 3 ^ j * 3 ^ (i - j) := by
        rw [← pow_add, aP hji]
      rw [o, ĉ, ← ĉ 2 (3 ^ j), î 2 (3 ^ j),
        ĉ] at d
      let c : 3 ^ (i - j) * a = 2 * b :=
        ē (bC (by omega : 0 < 3)) d
      let t : 3 ≤ 3 ^ (i - j) := by
        let ⟨k, w⟩ := cB (de (kg g))
        rw [w, aX]
        have : 1 ≤ 3 ^ k :=
          qM.2 (pow_ne_zero _ (by omega))
        nlinarith
      let m : a < b := by nlinarith
      apply q.q4 s l m
      exact ⟨3 ^ (i - j), by simpa [î] using c.symm⟩
noncomputable def Ŏ (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ů (Þ 1 N 6) (Ô A N))
def ń (N z : ℕ) : ℕ := if 9 * z ≤ 2 * N then 2 * z else z
noncomputable def ò (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ů (ń N) (Ŏ A N))
lemma i7 {A} {N}
    (c : Γ A) (b : A ⊆ À 1 N) :
    #(Ŏ A N) = #(Ô A N) := by
  apply Ŝ.2
  apply aI (c.mono (Ä _ _))
  grind
lemma d4 {A} {N}
    (h : Γ A) (d : A ⊆ À 1 N) :
    Ŏ A N ⊆ À (N / 6 + 1) (N / 2) := by
  intro z g
  obtain ⟨a, j, rfl⟩ := ű.1 g
  have e := Ö.1 j
  have c := h.q7 d e.1
  have f := ž (b := 1) (T := N) (q := 6) (by omega) c
  have i := bd (b := 1) (T := N) (q := 6) (by omega) c
    (by omega)
  grind
lemma Ť {A} {N z}
    (b : z ∈ Ŏ A N) :
    ∃ a ∈ Ô A N, ∃ e : ℕ, z = 3 ^ e * a := by
  obtain ⟨a, c, rfl⟩ := ű.1 b
  exact ⟨a, c, ù 1 N 6 a, by simp [Þ]⟩
lemma ck {A : Ψ ℕ} {N x y : ℕ}
    (d : Γ A) (c : A ⊆ À 1 N)
    (g : x ∈ Ŏ A N) (h : y ∈ Ŏ A N) :
    x ≠ 2 * y := by
  obtain ⟨a, f, i, rfl⟩ := Ť g
  obtain ⟨b, e, j, rfl⟩ := Ť h
  exact co (d.mono (Ä _ _)) f e
    (d.q7 c (Ö.1 f).1)
    (d.q7 c (Ö.1 e).1)
lemma f3 {A} {N}
    (d : Γ A) (b : A ⊆ À 1 N) :
    ă (ń N) (Ŏ A N) := by
  intro x c y e a
  simp [ń] at a
  split at a <;> split at a
  · omega
  · exact False.elim (ck d b e c a.symm)
  · exact False.elim (ck d b c e a)
  · exact a
lemma bT {A} {N}
    (b : Γ A) (a : A ⊆ À 1 N) :
    #(ò A N) = #(Ô A N) := by
  rw [ò, Ŝ.2 (f3 b a),
    i7 b a]
lemma Ū {A} {N}
    (f : Γ A) (a : A ⊆ À 1 N) :
    ò A N ⊆ À (2 * N / 9 + 1) (N / 2) := by
  intro z e
  obtain ⟨b, d, rfl⟩ := ű.1 e
  have c := Ű.1 (d4 f a d)
  simp [ń]
  split
  · grind
  · grind
lemma gc {A} {N z}
    (c : z ∈ ò A N) :
    ∃ a ∈ Ô A N, ∃ e : ℕ,
      z = 3 ^ e * a ∨ z = 2 * (3 ^ e * a) := by
  obtain ⟨b, f, rfl⟩ := ű.1 c
  obtain ⟨a, d, e, rfl⟩ := Ť f
  refine ⟨a, d, e, ?_⟩
  simp [ń]
  grind
noncomputable def aa (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ò A N).filter λ z ↦ 3 * z ≤ N ∧ z % 2 = 1
noncomputable def ĕ (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ò A N).filter λ z ↦
    3 * z ≤ N ∧ z % 2 = 0 ∧ 3 * (z / 2) ∈ ò A N
noncomputable def ņ (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ò A N).filter λ z ↦
    3 * z ≤ N ∧ z % 2 = 0 ∧ 3 * (z / 2) ∉ ò A N
noncomputable def Ļ (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  Ů (λ z ↦ N < 3 * z) (ò A N)
noncomputable def ĵ (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ů (λ z ↦ 3 * (z / 2)) (ņ A N)) ∪ Ļ A N
lemma bf {A} {N z}
    (d : z ∈ ò A N) :
    ∃ a ∈ A, 2 * a ≤ N ∧ a ∣ z := by
  obtain ⟨a, b, e, c | c⟩ := gc d
  · refine ⟨a, (Ö.1 b).1, (Ö.1 b).2, ?_⟩
    rw [c]
    exact Į a (3 ^ e)
  · refine ⟨a, (Ö.1 b).1, (Ö.1 b).2, ?_⟩
    rw [c]
    simpa [ĉ] using Į a (2 * 3 ^ e)
lemma dG (A) (N) :
    #(aa A N) + #(ĕ A N) +
      #(ņ A N) + #(Ļ A N) =
        #(ò A N) := by
  let Z := ò A N
  let O := aa A N
  let B := ĕ A N
  let G := ņ A N
  let U := Ļ A N
  let v : É O B := by
    rw [Ë]
    intro z f g
    let k := (Ŋ.1 f).2.2
    let s := (Ŋ.1 g).2.2.1
    omega
  let t : É O G := by
    rw [Ë]
    intro z f b
    let k := (Ŋ.1 f).2.2
    let o := (Ŋ.1 b).2.2.1
    omega
  let p : É O U := by
    rw [Ë]
    intro z f e
    let k := (Ŋ.1 f).2.1
    let n := (Ŋ.1 e).2
    omega
  let q : É B G := by
    rw [Ë]
    intro z g b
    exact (Ŋ.1 b).2.2.2 (Ŋ.1 g).2.2.2
  let u : É B U := by
    rw [Ë]
    intro z g e
    let s := (Ŋ.1 g).2.1
    let n := (Ŋ.1 e).2
    omega
  let r : É G U := by
    rw [Ë]
    intro z b e
    let o := (Ŋ.1 b).2.1
    let n := (Ŋ.1 e).2
    omega
  let m : É (O ∪ B) G := by simp_all
  let j : É (O ∪ B ∪ G) U := by simp_all
  let d : O ∪ B ∪ G ∪ U = Z := by
    ext z
    simp [O, B, G, U, aa, ĕ, ņ, Ļ,
      ĥ, Ŋ]
    constructor
    · tauto
    · grind
  calc
    #O + #B + #G + #U =
        #(O ∪ B ∪ G ∪ U) := by
      rw [Ó j, Ó m,
        Ó v]
    _ = #Z := Ø cD d
lemma dP {A} {N} :
    #(ĵ A N) =
      #(ņ A N) + #(Ļ A N) := by
  let G := ņ A N
  let f : ℕ → ℕ := λ z ↦ 3 * (z / 2)
  have c : ă f G := by
    intro x j y n e
    have b:= ē (by omega) e
    calc
      x = 2 * (x / 2) := (Ŵ (Ð.2 ((Ŋ.1 j).2.2.1))).symm
      _ = 2 * (y / 2) := by rw [b]
      _ = y := Ŵ (Ð.2 ((Ŋ.1 n).2.2.1))
  have a : É (ů f G) (Ļ A N) := by
    rw [Ë]
    intro w m l
    obtain ⟨z, k, rfl⟩ := ű.1 m
    exact (Ŋ.1 k).2.2.2 (Ŋ.1 l).1
  rw [ĵ, Ó a,
    Ŝ.2 c]
lemma bM {A} {N}
    (i : Γ A) (a : A ⊆ À 1 N) :
    ĵ A N ⊆ À (N / 3 + 1) (N / 2) := by
  intro w b
  rcases ĥ.1 b with b | b
  · obtain ⟨z, g, rfl⟩ := ű.1 b
    have c := Ű.1 (Ū i a (Ŋ.1 g).1)
    have d := (Ŋ.1 g).2.1
    have f := (Ŋ.1 g).2.2.1
    exact Ű.2 ⟨by omega, by omega⟩
  · have c := Ű.1 (Ū i a (Ŋ.1 b).1)
    have d := (Ŋ.1 b).2
    exact Ű.2 ⟨by omega, c.2⟩
lemma eg {A} {N w}
    (c : w ∈ ĵ A N) :
    ∃ a ∈ A, 2 * a ≤ N ∧ a ∣ 2 * w := by
  rcases ĥ.1 c with c | c
  · obtain ⟨z, i, rfl⟩ := ű.1 c
    obtain ⟨a, h, b, g⟩ := bf (Ŋ.1 i).1
    refine ⟨a, h, b, ?_⟩
    have f:= Ð.2 ((Ŋ.1 i).2.2.1)
    have : 2 * (3 * (z / 2)) = 3 * z := by omega
    rw [this]
    exact g.mul_left 3
  · obtain ⟨a, h, b, e⟩ := bf (Ŋ.1 c).1
    exact ⟨a, h, b, e.mul_left 2⟩
lemma ŗ {A} {N i}
    (f : Γ A) (b : A ⊆ À 1 N)
    (h : i = 1 ∨ i = 3) :
    #(aa A N) + #(Î (Ç A N) i) ≤
      N / 12 + 10 := by
  apply e4 f b
  · intro z c
    refine Ű.2 ⟨(Ű.1 (Ū f b (Ŋ.1 c).1)).1, ?_⟩
    rw [aQ (by omega : 0 < 3)]
    simpa [î] using (Ŋ.1 c).2.1
  · intro z c
    exact (Ŋ.1 c).2.2
  · intro z c
    let ⟨a, j, g, e⟩ := bf (Ŋ.1 c).1
    exact ⟨a, j, by omega, e.mul_left 6⟩
  · exact h
lemma bY {A : Ψ ℕ} {N : ℕ}
    (p : Γ A) (c : A ⊆ À 1 N) :
    #(ĵ A N) +
      #(ä (Ç A N) 0) ≤ N / 6 + 3 := by
  let Z := ĵ A N
  let E := ä (Ç A N) 0
  let W := Ì (À (2 * N / 3 + 1) N) (0 : Á 2)
  have k : É (Z.image λ z ↦ 2 * z) E := by
    rw [Ë]
    intro w n t
    obtain ⟨z, f, rfl⟩ := ű.1 n
    obtain ⟨a, v, u, j⟩ := eg f
    have i : a < 2 * z := by
      have g := Ű.1 (bM p c f)
      grind
    exact p.q5 v (ü.1 (Ā.1 t).1).1 i j
  have o : (ů (λ z ↦ 2 * z) Z) ⊆ W := by
    intro w n
    obtain ⟨z, f, rfl⟩ := ű.1 n
    have g := Ű.1 (bM p c f)
    apply Ê.2
    exact ⟨Ű.2 ⟨by omega, by omega⟩, by
      rw [â]
      exact b0 2 z⟩
  have l : E ⊆ W := by
    intro z f
    have h := Ā.1 f
    have g := Ű.1 (ċ c h.1)
    apply Ê.2
    refine ⟨Ű.2 g, ?_⟩
    apply (Ų z 0 2).2
    simpa using h.2
  have b := Ũ k o l
  have e := Û (S := W) (L := 2 * N / 3 + 1) (U := N)
    (0 : Á 2) (Ä _ _)
    (λ z f ↦ (Ê.1 f).2)
  have d : #(Z.image λ z ↦ 2 * z) = #Z := by
    apply Ŝ.2
    intro x α y β m
    exact ē (by omega) m
  rw [d] at b
  grind
lemma h8 {A} {N}
    (k : (ř (Î (Ç A N) 1)))
    (l : (ř (Î (Ç A N) 3))) :
    max (#(Î (Ç A N) 1) +
          #(Î (Ç A N) 3))
        (max (2 * #(Î (Ç A N) 0))
          (2 * #(Î (Ç A N) 2))) ≤
      #(ā A N) + 1 := by
  let H := Ç A N
  let S := ā A N
  have e : Î H 1 + Î H 3 ⊆ S := by
    intro z h
    obtain ⟨x, g, y, j, rfl⟩ := Ą.1 h
    have d := ó.1 g
    have b := ó.1 j
    apply Ê.2
    refine ⟨ç d.1 b.1, ?_⟩
    rw [â, Ð,
      ý, d.2, b.2]
  have i := ĝ k l
  have f := Å e
  have n : #(Î H 1) + #(Î H 3) ≤ #S + 1 := by
    grind
  have c (r : ℕ) (C : r = 0 ∨ r = 2) :
      2 * #(Î H r) ≤ #S + 1 := by
    obtain u | B := (Î H r).eq_empty_or_nonempty
    · simp [u]
    · have a : Î H r + Î H r ⊆ S := by
        intro z h
        obtain ⟨x, g, y, j, rfl⟩ := Ą.1 h
        have d := ó.1 g
        have b := ó.1 j
        apply Ê.2
        refine ⟨ç d.1 b.1, ?_⟩
        rw [â, Ð,
          ý, d.2, b.2]
        rcases C with rfl | rfl <;> decide
      have m := ĝ B B
      have o := Å a
      grind
  have p := c 0 (ê rfl)
  have q := c 2 (ð rfl)
  grind
lemma dh {A} {N}
    (n : Γ A) (b : A ⊆ À 1 N) :
    #(ĵ A N) + #(ā A N) ≤ N / 6 + 4 := by
  let Z := ĵ A N
  let S := ā A N
  let W := Ì (À (4 * N / 3 + 1) (2 * N)) (0 : Á 4)
  have p : ∀ z ∈ Z, ∃ a ∈ A, a ≤ N / 2 ∧ a ∣ 4 * z := by
    intro z e
    obtain ⟨a, γ, α, g⟩ := eg e
    exact ⟨a, γ, by omega, dvd_trans g (by exact ⟨2, by ring⟩)⟩
  have β : ∀ x ∈ Ç A N, x ∈ A ∧ N / 2 < x := by
    intro x f
    have i := ü.1 f
    exact ⟨i.1, by omega⟩
  have l : (ů (λ z ↦ 4 * z) Z) ⊆ W := by
    intro w h
    obtain ⟨z, e, rfl⟩ := ű.1 h
    have q := Ű.1 (bM n b e)
    apply Ê.2
    exact ⟨Ű.2 ⟨by omega, by omega⟩, by
      rw [â]
      exact b0 4 z⟩
  have j : S ⊆ W := by
    intro w h
    have d := Ê.1 h
    obtain ⟨x, f, y, r, rfl⟩ := Ą.1 d.1
    have o := Ű.1 (ċ b f)
    have u := Ű.1 (ċ b r)
    exact Ê.2 ⟨Ű.2 ⟨by omega, by omega⟩, d.2⟩
  have v := ŭ (k := 4) (t := N / 2) (by omega) n p β
    (Ä _ _) l j
  have c := Û (S := W) (L := 4 * N / 3 + 1) (U := 2 * N)
    (0 : Á 4) (Ä _ _)
    (λ z e ↦ (Ê.1 e).2)
  change #Z + #S ≤ #W at v
  change 4 * #W ≤ (2 * N + 4) - (4 * N / 3 + 1) at c
  have s : 4 * N / 3 + 1 ≤ 2 * N + 4 := by omega
  have m := (eI s).1 c
  change #Z + #S ≤ N / 6 + 4
  omega
lemma dH (H) :
    #(Î H 0) + #(Î H 1) +
      #(Î H 2) + #(Î H 3) = #H := by
  simpa [qx, sum_range_zero, aY, Î] using
    Ÿ H 4 (by decide)
lemma iy {A} {N}
    (n : Γ A) (a : A ⊆ À 1 N)
    (c : 6 * #(Ç A N) < N + 144)
    (f : N + 2 < 3 * #A) :
    N ≤ 24 * (#(ï A N) + #(ĕ A N)) + 2000 := by
  let O := aa A N
  let B := ĕ A N
  let G := ņ A N
  let U := Ļ A N
  let R := ĵ A N
  let H := Ç A N
  let Y := ï A N
  let J := Î H 0
  let F := Î H 1
  let Q := Î H 2
  let D := Î H 3
  let E := ä H 0
  let P := ä H 1
  let h := bT n a
  let m := dG A N
  let e := dP (A := A) (N := N)
  let j := aC H
  let d := dH H
  let p := ŏ H
  let g := š a
  let r := Ŗ a
  let s := bY n a
  by_cases v : F.Nonempty
  · by_cases u : D.Nonempty
    · let M := max (#F + #D) (max (2 * #J) (2 * #Q))
      let w := h8 v u
      let t := dh n a
      let o := ŗ n a (i := 1) (ê rfl)
      let l := ŗ n a (i := 3) (ð rfl)
      let b : 24 * (#O + #R + #H) ≤ 7 * N + 504 := by
        grind
      let k : #A = #B + #Y + #O + #R + #H := by
        grind
      grind
    · have K : #D = 0 := qp.2 (Ķ.1 u)
      let o := ŗ n a (i := 1) (ê rfl)
      let k : #A = #B + #Y + #O + #R + #H := by
        grind
      grind
  · have L : #F = 0 := qp.2 (Ķ.1 v)
    let l := ŗ n a (i := 3) (ð rfl)
    let k : #A = #B + #Y + #O + #R + #H := by
      grind
    grind
def ĺ (N z : ℕ) : ℕ := if 3 * z ≤ N then 2 * z else z
noncomputable def au (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ů (ĺ N) (ò A N)) ∪ ï A N
lemma bL {A} {N z}
    (g : Γ A) (c : A ⊆ À 1 N)
    (f : z ∈ ò A N) (e : 3 * z ≤ N) :
    z ∈ Ŏ A N := by
  let ⟨b, d, a⟩ := ű.1 f
  let h := Ű.1 (d4 g c d)
  simp [ń] at a
  grind
lemma d6 {A} {N x}
    (e : Γ A) (a : A ⊆ À 1 N)
    (h : x ∈ ò A N) (d : 3 * x ≤ N) :
    2 * x ∉ ò A N := by
  intro g
  obtain ⟨b, i, c⟩ := ű.1 g
  simp [ń] at c
  split at c
  · have k : b = x := by omega
    subst b
    have j := Ű.1 (Ū e a h)
    omega
  · apply ck e a i (bL e a h d)
    omega
lemma gh {A} {N}
    (d : Γ A) (b : A ⊆ À 1 N) :
    ă (ĺ N) (ò A N) := by
  intro x c y e a
  simp [ĺ] at a
  split at a <;> split at a
  · omega
  · exact False.elim (d6 d b c (by assumption)
      (by simpa [a] using e))
  · exact False.elim (d6 d b e (by assumption)
      (by simpa [a] using c))
  · exact a
lemma jM {A} {N}
    (f : Γ A) (a : A ⊆ À 1 N) :
    (ů (ĺ N) (ò A N)) ⊆
      À (N / 3 + 1) (2 * N / 3) := by
  intro w e
  obtain ⟨z, c, rfl⟩ := ű.1 e
  have d := Ű.1 (Ū f a c)
  simp [ĺ]
  split
  · grind
  · grind
lemma en {A} {N w}
    (e : w ∈ (ů (ĺ N) (ò A N))) :
    ∃ a ∈ A, 2 * a ≤ N ∧ a ∣ w := by
  obtain ⟨z, d, rfl⟩ := ű.1 e
  obtain ⟨a, f, c, b⟩ := bf d
  refine ⟨a, f, c, ?_⟩
  simp [ĺ]
  split
  · grind
  · exact b
lemma gA {A} {N}
    (e : Γ A) (a : A ⊆ À 1 N) :
    au A N ⊆ À (N / 3 + 1) (2 * N / 3) := by
  intro z b
  rcases ĥ.1 b with b | b
  · exact jM e a b
  · simp_all;omega
lemma fL {A} {N z}
    (b : z ∈ au A N) :
    ∃ a ∈ A, 3 * a ≤ 2 * N ∧ a ∣ z := by
  rcases ĥ.1 b with b | b
  · let ⟨a, f, e, d⟩ := en b
    exact ⟨a, f, by omega, d⟩
  · let c := ħ.1 b
    exact ⟨z, c.1, c.2.2, dvd_refl z⟩
lemma jB {A} {N}
    (g : Γ A) (b : A ⊆ À 1 N) :
    #(au A N) =
      #(Ô A N) + #(ï A N) := by
  let Z := ò A N
  let f := ĺ N
  let Y := ï A N
  let c : É (ů f Z) Y := by
    rw [Ë]
    intro z j k
    let ⟨a, l, i, h⟩ := en j
    let e := ħ.1 k
    let d : a < z := by omega
    exact g.q5 l e.1 d h
  change #((ů f Z) ∪ Y) = #(Ô A N) + #Y
  rw [Ó c,
    Ŝ.2 (gh g b),
    bT g b]
lemma av {A} {N z}
    (n : Γ A) (g : A ⊆ À 1 N)
    (s : z ∈ ĕ A N) :
    ∃ a ∈ Ô A N, ∃ e : ℕ,
      4 ∣ z ∧ 9 * (z / 4) = 3 ^ e * a ∧
        N < 2 * (9 * (z / 4)) ∧ 3 * (9 * (z / 4)) ≤ 2 * N := by
  let o := (Ŋ.1 s).1
  let t := Ŵ (Ð.2 ((Ŋ.1 s).2.2.1))
  let ⟨a, γ, i, y⟩ := Ť (bL n g o ((Ŋ.1 s).2.1))
  let ⟨b, α, l⟩ := ű.1 ((Ŋ.1 s).2.2.2)
  by_cases f : 9 * b ≤ 2 * N
  · simp [ń, bJ f] at l
    let ⟨c, q, j, h⟩ := Ť α
    let k : 4 ∣ 3 * z := by omega
    let m :=
      (show Ĝ 4 3 by decide).dvd_mul_left.1 k
    let r := Ŵ m
    let β : b = 3 * (z / 4) := by omega
    refine ⟨c, q, j + 1, m, ?_, ?_, ?_⟩
    · calc
        9 * (z / 4) = 3 * b := by omega
        _ = 3 ^ (j + 1) * c := by rw [h, aX]; ring
    · let δ := Ű.1 (Ū n g o)
      omega
    · omega
  · simp [ń, aZ f] at l
    let ⟨c, q, j, h⟩ := Ť α
    let d : 3 ^ (i + 1) * a = 2 * (3 ^ j * c) := by grind
    exact False.elim ((co n
      (Ö.1 γ).1 (Ö.1 q).1
      (n.q7 g (Ö.1 γ).1)
      (n.q7 g (Ö.1 q).1)) d)
noncomputable def aH (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  (ĕ A N).image λ z ↦ 9 * (z / 4)
lemma d0 {A} {N}
    (j : Γ A) (b : A ⊆ À 1 N) :
    aH A N ⊆ À (N / 2 + 1) (2 * N / 3) := by
  intro w i
  obtain ⟨z, g, rfl⟩ := ű.1 i
  obtain ⟨a, k, e, f, h, d, c⟩ := av j b g
  grind
lemma dw {A} {N w}
    (k : Γ A) (b : A ⊆ À 1 N)
    (j : w ∈ aH A N) :
    ∃ a ∈ A, 2 * a ≤ N ∧ a ∣ w := by
  obtain ⟨z, h, rfl⟩ := ű.1 j
  obtain ⟨a, f, e, g, c, i, d⟩ := av k b h
  refine ⟨a, (Ö.1 f).1, (Ö.1 f).2, ?_⟩
  rw [c]
  exact Į a (3 ^ e)
lemma h9 {A} {N}
    (l : Γ A) (c : A ⊆ À 1 N) :
    #(aH A N) = #(ĕ A N) := by
  apply Ŝ.2
  intro x n y s e
  let ⟨a, v, i, f, p, g, h⟩ := av l c n
  let ⟨b, u, j, d, o, k, m⟩ := av l c s
  grind
lemma gB {A} {N}
    (e : Γ A) (c : A ⊆ À 1 N) :
    É (aH A N) (au A N) := by
  rw [Ë]
  intro w f r
  rcases ĥ.1 r with q | C
  · let ⟨x, t, g⟩ := ű.1 q
    let ε := Ű.1 (d0 e c f)
    simp [ĺ] at g
    split at g
    · let n := bL e c t (by assumption)
      let ⟨b, v, j, p⟩ := Ť n
      let ⟨z, δ, m⟩ := ű.1 f
      let ⟨a, l, i, α, s, y, u⟩ :=
        av e c δ
      let d : 3 ^ i * a = 2 * (3 ^ j * b) := by omega
      exact (co e
        (Ö.1 l).1 (Ö.1 v).1
        (e.q7 c (Ö.1 l).1)
        (e.q7 c (Ö.1 v).1)) d
    · let β := Ű.1 (Ū e c t)
      omega
  · let ⟨a, l, γ, o⟩ := dw e c f
    let h := ħ.1 C
    let k : a < w := by omega
    exact e.q5 l h.1 k o
noncomputable def aF (A : Ψ ℕ) (N : ℕ) : Ψ ℕ :=
  aH A N ∪ au A N
lemma i6 {A} {N}
    (_hsub : A ⊆ À 1 N) :
    #(Ô A N) + #(ï A N) =
      #(ě A N) := by
  let b : É (Ô A N) (ï A N) := by
    rw [Ë]
    intro x j f
    let e := Ö.1 j
    let d := ħ.1 f
    omega
  let a : Ô A N ∪ ï A N = ě A N := by
    ext x
    simp [ĥ, Ö, ħ, bk]
    constructor <;> grind
  rw [← Ó b, a]
lemma hZ {A} {N}
    (b : Γ A) (a : A ⊆ À 1 N) :
    #(aF A N) =
      #(ě A N) + #(ĕ A N) := by
  rw [aF,
    Ó (gB b a),
    h9 b a, jB b a,
    ← i6 a]
  omega
lemma dF {A} {N}
    (d : Γ A) (a : A ⊆ À 1 N) :
    aF A N ⊆ À (N / 3 + 1) (2 * N / 3) := by
  intro z b
  rcases ĥ.1 b with b | b
  · let c := Ű.1 (d0 d a b)
    exact Ű.2 ⟨by omega, c.2⟩
  · exact gA d a b
lemma gG {A} {N z}
    (f : Γ A) (b : A ⊆ À 1 N)
    (c : z ∈ aF A N) :
    ∃ a ∈ A, 3 * a ≤ 2 * N ∧ a ∣ z := by
  rcases ĥ.1 c with c | c
  · let ⟨a, g, e, d⟩ := dw f b c
    exact ⟨a, g, by omega, d⟩
  · exact fL c
lemma jN {A} {N}
    (l : Γ A) (c : A ⊆ À 1 N) :
    É (aF A N) (é A N) := by
  rw [Ë]
  intro b h p
  let ⟨a, f, z, g⟩ := gG l c h
  let v := Ű.1 (dF l c h)
  let d : 0 < b := by omega
  let n:= l.q7 c f
  let k:= qc d g
  let ⟨x, r, y, u, q⟩ := Ą.1 ((Ê.1 (Ċ p)).1)
  let j := ñ.1 r
  let i := ñ.1 u
  let s := (Ű.1 (c j.1)).2
  let w := (Ű.1 (c i.1)).2
  by_cases o : a < x
  · by_cases m : a < y
    · apply l.q6 f j.1 i.1 o m
      rw [q]
      exact g.mul_left 3
    · have : x > N := by omega
      omega
  · omega
lemma fj {A : Ψ ℕ} {N : ℕ}
    (b : Γ A) (a : A ⊆ À 1 N) :
    #(ě A N) + #(ĕ A N) +
      #(é A N) ≤
        #(À (N / 3 + 1) (2 * N / 3)) := by
  let c := Ũ
    (jN b a)
    (dF b a) (Ţ a)
  rw [hZ b a] at c
  exact c
lemma gm {A} {N}
    (n : Γ A) (a : A ⊆ À 1 N) :
    #A ≤ #(ô A N 3 1) +
      #(Č A N 1) +
      #(Č A N 2) +
      #(Â A N 1) +
      #(Â A N 2) := by
  let V := Æ A N
  let F := Â A N 0
  let H := Â A N 1
  let J := Â A N 2
  let L := Ô A N
  let B := Ů (λ x ↦ x % 3 = 0) L
  let G := Ů (λ x ↦ x % 3 ≠ 0) L
  let D := ô A N 3 1
  let M := Č A N 1
  let K := Č A N 2
  let d := ŝ A N
  let c := es (A := A) (N := N)
  let f := ba n a
  let j : #B + #G = #L := by
    simpa [B, G, not_le] using L.card_filter_add_card_filter_not (λ x ↦ x % 3 = 0)
  have z : B ⊆ D := by
    intro x k
    let b := Ŋ.1 k
    let e := Ö.1 b.1
    apply į.2
    refine ⟨e.1, Ð.2 b.2, ?_⟩
    let m := (Ű.1 (a e.1)).2
    omega
  have E : F ⊆ D := by
    intro x k
    let b := æ.1 k
    let g := ñ.1 b.1
    apply į.2
    refine ⟨g.1, Ð.2 (by simpa using b.2), ?_⟩
    let m := (Ű.1 (a g.1)).2
    omega
  have q : É B F := by
    rw [Ë]
    intro x e g
    let p := Ö.1 (Ŋ.1 e).1
    let o := ñ.1 (æ.1 g).1
    omega
  let i : #B + #F ≤ #D := by
    rw [← Ó q]
    exact Å (ĭ z E)
  let l := Ŗ a
  grind
lemma eZ {H} :
    Î H 1 + Î H 3 ⊆
      Ì (H + H) (0 : Á 4) := by
  intro z d
  obtain ⟨x, c, y, e, rfl⟩ := Ą.1 d
  have b := ó.1 c
  have a := ó.1 e
  apply Ê.2
  refine ⟨ç b.1 a.1, ?_⟩
  rw [â, Ð,
    ý, b.2, a.2]
lemma dc {H} {r} (f : r = 0 ∨ r = 2) :
    Î H r + Î H r ⊆
      Ì (H + H) (0 : Á 4) := by
  intro z d
  obtain ⟨x, c, y, e, rfl⟩ := Ą.1 d
  have b := ó.1 c
  have a := ó.1 e
  apply Ê.2
  refine ⟨ç b.1 a.1, ?_⟩
  rw [â, Ð,
    ý, b.2, a.2]
  omega
lemma jQ {A} {N}
    (y : Γ A) (c : A ⊆ À 1 N)
    (u : N + 2 < 3 * #A) :
    N ≤ 12 * (#(ï A N) + #(ĕ A N)) + 1000 ∨
      ∃ a d len : ℕ, 0 < d ∧
        Í a d len ⊆ ā A N ∧
        #(Ç A N) ≤ 2 * (len + 1) := by
  let O := aa A N
  let B := ĕ A N
  let R := ĵ A N
  let H := Ç A N
  let Y := ï A N
  let H₀ := Î H 0
  let H₁ := Î H 1
  let H₂ := Î H 2
  let H₃ := Î H 3
  let S := ā A N
  let w := bT y c
  let α := dG A N
  let t := dP (A := A) (N := N)
  let s := dH H
  let v := š c
  let ν := Ŗ c
  change #O + #B + #(ņ A N) + #(Ļ A N) =
    #(ò A N) at α
  change #R = #(ņ A N) + #(Ļ A N) at t
  change #H₀ + #H₁ + #H₂ + #H₃ = #H at s
  change #Y + #H = #(Æ A N) at v
  change #(Ô A N) + #(Æ A N) = #A at ν
  change #(ò A N) = #(Ô A N) at w
  change N + 2 < 3 * #A at u
  by_cases υ : H₁.Nonempty
  · by_cases τ : H₃.Nonempty
    · let m : H₁ + H₃ ⊆ S := eZ
      let l : H₀ + H₀ ⊆ S := dc (ê rfl)
      let p : H₂ + H₂ ⊆ S := dc (ð rfl)
      let e := #H₁ + #H₃
      let f := 2 * #H₀
      let g := 2 * #H₂
      let b : #H ≤ 2 * max e (max f g) := by omega
      let ζ : 0 < e := by grind
      let ρ := dh y c
      change #R + #S ≤ N / 6 + 4 at ρ
      let γ := ŗ y c (i := 1) (ê rfl)
      let z := ŗ y c (i := 3) (ð rfl)
      change #O + #H₁ ≤ N / 12 + 10 at γ
      change #O + #H₃ ≤ N / 12 + 10 at z
      let ξ : #O + max #H₁ #H₃ ≤ N / 12 + 10 := by omega
      let h (hHS : #H ≤ #S + 3 + max #H₁ #H₃) :
          N ≤ 12 * (#Y + #B) + 1000 := by
        let ο : #O + #R + #H ≤ N / 4 + 20 := by omega
        omega
      rcases le_total e (max f g) with k | hge
      · rcases le_total f g with ι | h20
        · let μ:= max_eq_right ι
          rw [μ] at k b
          let j:= max_eq_right k
          rw [j] at b
          let n : 0 < #H₂ := by dsimp [g] at k; omega
          rcases ay (S := H₂) (T := H₂)
            (card_pos.1 n) (card_pos.1 n) with ε | hs
          · left
            apply h
            let σ := Å p
            simp [min_self] at ε
            dsimp [e, f, g] at k ι
            omega
          · right
            let ⟨a, d, κ, θ, x⟩ := hs
            refine ⟨a, d, g - 1, κ, ?_, ?_⟩
            · simpa [g, two_mul] using (ň θ p)
            · let δ : 0 < g := by dsimp [g]; omega
              rw [û (by omega : 1 ≤ g)]
              exact b
        · let μ:= max_eq_left h20
          rw [μ] at k b
          let j:= max_eq_right k
          rw [j] at b
          let o : 0 < #H₀ := by dsimp [f] at k; omega
          rcases ay (S := H₀) (T := H₀)
            (card_pos.1 o) (card_pos.1 o) with ε | hs
          · left
            apply h
            let σ := Å l
            simp [min_self] at ε
            dsimp [e, f, g] at k h20
            omega
          · right
            let ⟨a, d, κ, θ, x⟩ := hs
            refine ⟨a, d, f - 1, κ, ?_, ?_⟩
            · simpa [f, two_mul] using (ň θ l)
            · let η : 0 < f := by dsimp [f]; omega
              rw [û (by omega : 1 ≤ f)]
              exact b
      · let j:= max_eq_left hge
        rw [j] at b
        rcases ay υ τ with ε | hs
        · left
          apply h
          let σ := Å m
          change #H₁ + #H₃ + min #H₁ #H₃ ≤
            #(H₁ + H₃) + 3 at ε
          dsimp [e, f, g] at hge
          omega
        · right
          let ⟨a, d, κ, θ, x⟩ := hs
          refine ⟨a, d, e - 1, κ, ?_, ?_⟩
          · simpa [e] using (ň θ m)
          · rw [û (by omega : 1 ≤ e)]
            exact b
    · left
      have hH₃ : #H₃ = 0 := qp.2 (Ķ.1 τ)
      let β := bY y c
      change #R + #(ä H 0) ≤ N / 6 + 3 at β
      let γ := ŗ y c (i := 1) (ê rfl)
      change #O + #H₁ ≤ N / 12 + 10 at γ
      let q := ŏ H
      let r := aC H
      change #(ä H 0) + #(ä H 1) = #H at q
      change #H₁ + #H₃ = #(ä H 1) at r
      change N ≤ 12 * (#Y + #B) + 1000
      omega
  · left
    have hH₁ : #H₁ = 0 := qp.2 (Ķ.1 υ)
    let β := bY y c
    change #R + #(ä H 0) ≤ N / 6 + 3 at β
    let z := ŗ y c (i := 3) (ð rfl)
    change #O + #H₃ ≤ N / 12 + 10 at z
    let q := ŏ H
    let r := aC H
    change #(ä H 0) + #(ä H 1) = #H at q
    change #H₁ + #H₃ = #(ä H 1) at r
    change N ≤ 12 * (#Y + #B) + 1000
    omega
lemma c4 {A} {N}
    (a : A ⊆ À 1 N) :
    ā A N ⊆ À (4 * N / 3 + 1) (2 * N) := by
  intro z e
  obtain ⟨x, c, y, g, rfl⟩ := Ą.1 (Ê.1 e).1
  have f := Ű.1 (ċ a c)
  have d := Ű.1 (ċ a g)
  exact Ű.2 ⟨by omega, by omega⟩
lemma iC {A} {N a d len : ℕ}
    (e : A ⊆ À 1 N) (s : 0 < d)
    (j : Í a d len ⊆ ā A N)
    (t : #(Ç A N) ≤ 2 * (len + 1)) :
    9 * #(Ç A N) ≤ N + 100 ∨ d = 4 ∨ d = 8 := by
  by_cases o : 2 ≤ len
  · let g : a ∈ ā A N := j (Ü.2 ⟨0, by omega, by simp⟩)
    let h : a + d ∈ ā A N := by
      apply j
      exact Ü.2 ⟨1, by omega, by simp⟩
    let f : 4 ∣ a := by
      have := (Ê.1 g).2
      rw [â] at this
      exact this
    let b : 4 ∣ a + d := by
      have := (Ê.1 h).2
      rw [â] at this
      exact this
    let m : 4 ∣ d := by omega
    rcases m with ⟨k, rfl⟩
    by_cases r : 3 ≤ k
    · left
      let c : a + 4 * k * (len - 1) ∈ ā A N := by
        apply j
        exact Ü.2 ⟨len - 1, by omega, by ring⟩
      let p := Ű.1 (c4 e g)
      let q := Ű.1 (c4 e c)
      let i : 12 * (len - 1) ≤ 2 * N - (4 * N / 3 + 1) := by
        let n : 12 * (len - 1) ≤ 4 * k * (len - 1) := by nlinarith
        omega
      omega
    · right
      let l : 0 < k := by omega
      interval_cases k <;> simp_all
  · left
    omega
lemma jt {a d r} (c : 4 ∣ a)
    (e : d = 4 ∨ d = 8) (b : r = 1 ∨ r = 2) :
    ∃ t < 3, (a + d * t) % 12 = (4 * r) % 12 := by
  obtain ⟨k, rfl⟩ := c
  have f : k % 3 < 3 := á _ (by omega)
  rcases e with rfl | rfl <;> rcases b with rfl | rfl <;>
    interval_cases hkm : k % 3 <;>
    first
    | exact ⟨0, by omega, by omega⟩
    | exact ⟨1, by omega, by omega⟩
    | exact ⟨2, by omega, by omega⟩
def an (a d len t : ℕ) : Ψ ℕ :=
  (ś (len / 3)).image λ j ↦ a + d * (t + 3 * j)
lemma jR {a d len t} (e : 0 < d) :
    #(an a d len t) = len / 3 := by
  unfold an
  rw [Ŝ.2]
  · simp
  · intro x f y g c
    have := ē e (bz c)
    omega
lemma jq {a d len t} (g : t < 3) :
    an a d len t ⊆ Í a d len := by
  intro z e
  obtain ⟨j, c, rfl⟩ := ű.1 e
  apply Ü.2
  grind
lemma jK {a d len t r}
    (f : d = 4 ∨ d = 8) (c : (a + d * t) % 12 = (4 * r) % 12) :
    ∀ z ∈ an a d len t, z % 12 = (4 * r) % 12 := by
  intro z e
  obtain ⟨j, g, rfl⟩ := ű.1 e
  rcases f with rfl | rfl <;> omega
lemma fC {A U B : Ψ ℕ} {N r : ℕ}
    (i : Γ A) (f : A ⊆ À 1 N)
    (g : U ⊆ Æ A N) (c : ∀ x ∈ U, x % 3 = r % 3)
    (j : B ⊆ ë A N)
    (a : ∀ b ∈ B, b % 3 = r % 3)
    (e : ∀ b ∈ B, 5 * b ≤ 2 * N)
    (d : N / 6 + 6 ≤ 2 * #U) :
    15 * #B + 6 * #U ≤ N + 30 := by
  let h := el (M := 2 * N) (le_refl _)
    i f g c j a e d
  omega
lemma gR {A B P : Ψ ℕ} {N r : ℕ}
    (v : Γ A) (f : A ⊆ À 1 N)
    (s : B ⊆ ë A N)
    (c : ∀ b ∈ B, b % 3 = r % 3)
    (e : ∀ b ∈ B, 2 * N < 5 * b)
    (d : P ⊆ ā A N)
    (g : ∀ z ∈ P, z % 12 = (4 * r) % 12) :
    18 * (#B + #P) ≤ N + 30 := by
  let W := Ì (À (4 * N / 3 + 1) (2 * N)) ((4 * r : ℕ) : Á 12)
  have h : ∀ b ∈ B, ∃ a ∈ A, a ≤ N / 2 ∧ a ∣ 4 * b := by
    intro b l
    obtain ⟨a, δ, β, n⟩ := bp
      (aG A N (s l))
    exact ⟨a, δ, by omega, n.mul_left 4⟩
  have γ : ∀ x ∈ Ç A N, x ∈ A ∧ N / 2 < x := by
    intro x w
    have o := ü.1 w
    exact ⟨o.1, by omega⟩
  have m : (ů (λ b ↦ 4 * b) B) ⊆ W := by
    intro z i
    obtain ⟨b, l, rfl⟩ := ű.1 i
    have y := Ű.1 (aA v f (s l))
    have q := c b l
    have u := e b l
    apply Ê.2
    constructor
    · exact Ű.2 ⟨by omega, by omega⟩
    · apply (Ų (4 * b) (4 * r) 12).2
      calc
        (4 * b) % 12 = 4 * (b % 3) := kj 4 b 3
        _ = 4 * (r % 3) := by rw [q]
        _ = (4 * r) % 12 := (kj 4 r 3).symm
  have p : P ⊆ W := by
    intro z i
    apply Ê.2
    refine ⟨c4 f (d i), ?_⟩
    apply (Ų z (4 * r) 12).2
    exact g z i
  have α := ŭ (k := 4) (t := N / 2) (by omega) v h γ
    (ň d (Ä _ _)) m p
  have j := Û (S := W) (L := 4 * N / 3 + 1) (U := 2 * N)
    ((4 * r : ℕ) : Á 12)
    (Ä _ _) (λ z i ↦ (Ê.1 i).2)
  omega
lemma df {A} {N r a d len : ℕ}
    (γ : Γ A) (k : A ⊆ À 1 N)
    (ζ : r = 1 ∨ r = 2)
    (α : d = 4 ∨ d = 8) (u : 0 < len)
    (β : Í a d len ⊆ ā A N)
    (η : #(Ç A N) ≤ 2 * (len + 1))
    (j : N / 6 + 6 ≤ 2 * #(Â A N r)) :
    90 * #(Č A N r) +
        36 * #(Â A N r) +
        15 * #(Ç A N) ≤ 11 * N + 500 := by
  let U := Â A N r
  let C := Č A N r
  let E := Ů (λ b ↦ 5 * b ≤ 2 * N) C
  let D := Ů (λ b ↦ 2 * N < 5 * b) C
  let v : #E + #D = #C := by
    simpa [E, D, not_le] using C.card_filter_add_card_filter_not (λ b ↦ 5 * b ≤ 2 * N)
  let o : U ⊆ Æ A N := Ä _ _
  let e : ∀ x ∈ U, x % 3 = r % 3 := by
    intro x δ
    exact (æ.1 δ).2
  let f : C ⊆ ë A N := by
    intro b g
    exact (ė.1 g).1
  let c : ∀ b ∈ C, b % 3 = r % 3 := by
    intro b g
    exact (ė.1 g).2
  let n := fC γ k o e
    (B := E) (ň (Ä _ _) f)
    (λ b g ↦ c b (Ŋ.1 g).1)
    (λ b g ↦ (Ŋ.1 g).2) j
  let y : a ∈ ā A N := β (Ü.2 ⟨0, u, by simp⟩)
  let w : 4 ∣ a := by
    let q := (Ê.1 y).2
    rw [â] at q
    exact q
  let ⟨t, ε, l⟩ := jt w α ζ
  let P := an a d len t
  let i := jR (a := a) (d := d) (len := len) (t := t)
    (by rcases α with rfl | rfl <;> omega)
  let p : P ⊆ ā A N :=
    (ň (jq ε) β)
  let m : ∀ z ∈ P, z % 12 = (4 * r) % 12 :=
    jK α l
  let h := gR γ k
    (B := D) (P := P) (ň (Ä _ _) f)
    (λ b g ↦ c b (Ŋ.1 g).1)
    (λ b g ↦ (Ŋ.1 g).2) p m
  grind
lemma d8 {a y b d h n c : ℕ}
    (e : 1000000000 ≤ n)
    (i : 3 * d ≤ n / 3 + c)
    (g : 6 * h < n + 144)
    (j : n ≤ 12 * (y + b) + 1000)
    (f : 60 * a + 32 * y + 54 * b ≤ 60 * d + 11 * n + 500 + 22 * h) :
    3 * a ≤ n + c := by
  omega
lemma dY {a y b d h n c : ℕ}
    (e : 1000000000 ≤ n)
    (i : 3 * d ≤ n / 3 + c)
    (j : n ≤ 24 * (y + b) + 2000)
    (g : 9 * h ≤ n + 100)
    (f : 60 * a + 32 * y + 54 * b ≤ 60 * d + 11 * n + 500 + 22 * h) :
    3 * a ≤ n + c := by
  omega
lemma ek {a y b d h n c : ℕ}
    (e : 1000000000 ≤ n)
    (i : 3 * d ≤ n / 3 + c)
    (g : 6 * h < n + 144)
    (j : n ≤ 24 * (y + b) + 2000)
    (f : 180 * a + 96 * y + 162 * b ≤
      180 * d + 37 * n + 2000 + 36 * h) :
    3 * a ≤ n + c := by
  omega
lemma gP {A : Ψ ℕ} {N C : ℕ}
    (β : Γ A) (e : A ⊆ À 1 N)
    (κ : 1000000000 ≤ N)
    (t : 2 ≤ C)
    (θ : (N + 1) / 2 < 3 * #(Æ A N))
    (g : 6 * #(Ç A N) < N + 144)
    (ρ : 2 * #(Æ A N) ≤
      3 * (#(Â A N 1) + #(Â A N 2)))
    (w :
      #(Â A N 1) + #(Â A N 2) +
        min #(Â A N 1) #(Â A N 2) ≤
          #(Â A N 1 + Â A N 2) + 3)
    (ξ : ą C (N / 3)
      ((ô A N 3 1).image λ x ↦ x / 3))
    (f : ¬ ą C N A) : False := by
  let V := Æ A N
  let V₁ := Â A N 1
  let V₂ := Â A N 2
  let H := Ç A N
  let Y := ï A N
  let B := ĕ A N
  let D := ô A N 3 1
  let C₁ := Č A N 1
  let C₂ := Č A N 2
  let R := Ì (V + V) (0 : Á 3)
  let Q := é A N
  have s : N + 2 < 3 * #A := by
    by_contra hn
    apply f
    change 3 * #A ≤ N + C
    omega
  have E : V₁ + V₂ ⊆ R := by
    intro z γ
    obtain ⟨x, ν, y, M, rfl⟩ := Ą.1 γ
    have σ := æ.1 ν
    have ο := æ.1 M
    apply Ê.2
    refine ⟨ç σ.1 ο.1, ?_⟩
    have ω : (x : Á 3) = 1 := by
      apply (Ò x 1 3).2
      change x % 3 = 1 % 3
      simpa using σ.2
    have υ : (y : Á 3) = 2 := by
      apply (Ò y 2 3).2
      change y % 3 = 2 % 3
      simpa using ο.2
    push_cast
    rw [ω, υ]
    decide
  have χ : #(V₁ + V₂) ≤ #Q := by
    have S := Å E
    have ψ := b8 A N
    change #Q = #R at ψ
    omega
  have ε : #V₁ + #V₂ + min #V₁ #V₂ + #B ≤ #H + 3 := by
    by_contra hn
    have F := fj β e
    have L : 3 * #(À (N / 3 + 1) (2 * N / 3)) ≤ N + 2 := by
      simp
      omega
    have J := dq A N
    change #(ě A N) + #H = #A at J
    change #(ě A N) + #B + #Q ≤
      #(À (N / 3 + 1) (2 * N / 3)) at F
    change #V₁ + #V₂ + min #V₁ #V₂ ≤
      #(V₁ + V₂) + 3 at w
    have O : #H + 1 ≤ #Q + #B := by omega
    apply f
    omega
  have G := š e
  change #Y + #H = #V at G
  change 2 * #V ≤ 3 * (#V₁ + #V₂) at ρ
  change (N + 1) / 2 < 3 * #V at θ
  change 6 * #H < N + 144 at g
  have p := iy β e g s
  change N ≤ 24 * (#Y + #B) + 2000 at p
  have h :
      N ≤ 12 * (#Y + #B) + 1000 ∨
      9 * #H ≤ N + 100 ∨
      ∃ a d len, 0 < len ∧ (d = 4 ∨ d = 8) ∧
        Í a d len ⊆ ā A N ∧ #H ≤ 2 * (len + 1) := by
    rcases jQ β e s with P | F
    · exact ê P
    · obtain ⟨a, d, len, τ, μ, ι⟩ := F
      change #H ≤ 2 * (len + 1) at ι
      by_cases q : 0 < len
      · rcases iC e τ μ ι with i | hstep
        · exact ð (ê i)
        · exact ð (ð ⟨a, d, len, q, hstep, μ, ι⟩)
      · right
        left
        have : len = 0 := by omega
        omega
  have α := gm β e
  change #A ≤ #D + #C₁ + #C₂ + #V₁ + #V₂ at α
  have c := bi (k := 3) (ell := 1)
    (C := C) (by omega) (by omega) β e ξ
  change 3 * #D ≤ N / 3 + C at c
  have hC₁sub : C₁ ⊆ ë A N := by
    intro z γ
    exact (ė.1 γ).1
  have hC₂sub : C₂ ⊆ ë A N := by
    intro z γ
    exact (ė.1 γ).1
  have hC₁res : ∀ z ∈ C₁, z % 3 = 1 := by
    intro z γ
    simpa using (ė.1 γ).2
  have hC₂res : ∀ z ∈ C₂, z % 3 = 2 := by
    intro z γ
    simpa using (ė.1 γ).2
  rcases le_total #V₂ #V₁ with K | h12c
  · have v : min #V₁ #V₂ = #V₂ := min_eq_right K
    have δ : #V + 3 * #Y + 3 * #B ≤ 3 * #V₁ + 9 := by
      rw [v] at ε
      omega
    have j : N / 6 + 6 ≤ 2 * #V₁ := by omega
    have m : N / 6 + 5 ≤ 2 * #V₁ := by omega
    have l : V₁ ⊆ V := Ä _ _
    have n : ∀ x ∈ V₁, x % 3 = 1 := by
      intro x ν
      simpa using (æ.1 ν).2
    have η := bX (r := 1) β e l n
      (B := C₂) hC₂sub hC₂res m
    have ζ := bS (r := 1) β e l n
      (B := C₁) hC₁sub hC₁res j
    change 12 * #C₂ + 6 * #V₁ ≤ N + 24 at η
    change 10 * #C₁ + 4 * #V₁ ≤ N + 30 at ζ
    rcases h with o | h
    · have b :
          60 * #A + 32 * #Y + 54 * #B ≤
            60 * #D + 11 * N + 500 + 22 * #H := by omega
      apply f
      exact d8 κ c g o b
    · rcases h with i | ⟨a, d, len, q, τ, μ, ι⟩
      · have b :
            60 * #A + 32 * #Y + 54 * #B ≤
              60 * #D + 11 * N + 500 + 22 * #H := by omega
        apply f
        exact dY κ c p i b
      · have u := df β e (r := 1)
          (a := a) (d := d) (len := len) (ê rfl) τ q μ ι j
        change 90 * #C₁ + 36 * #V₁ + 15 * #H ≤ 11 * N + 500 at u
        have b :
            180 * #A + 96 * #Y + 162 * #B ≤
              180 * #D + 37 * N + 2000 + 36 * #H := by omega
        apply f
        exact ek κ c g p b
  · have v : min #V₁ #V₂ = #V₁ := min_eq_left h12c
    have δ : #V + 3 * #Y + 3 * #B ≤ 3 * #V₂ + 9 := by
      rw [v] at ε
      omega
    have j : N / 6 + 6 ≤ 2 * #V₂ := by omega
    have m : N / 6 + 5 ≤ 2 * #V₂ := by omega
    have l : V₂ ⊆ V := Ä _ _
    have n : ∀ x ∈ V₂, x % 3 = 2 := by
      intro x ν
      simpa using (æ.1 ν).2
    have η := bX (r := 2) β e l n
      (B := C₁) hC₁sub hC₁res m
    have ζ := bS (r := 2) β e l n
      (B := C₂) hC₂sub hC₂res j
    change 12 * #C₁ + 6 * #V₂ ≤ N + 24 at η
    change 10 * #C₂ + 4 * #V₂ ≤ N + 30 at ζ
    rcases h with o | h
    · have b :
          60 * #A + 32 * #Y + 54 * #B ≤
            60 * #D + 11 * N + 500 + 22 * #H := by omega
      apply f
      exact d8 κ c g o b
    · rcases h with i | ⟨a, d, len, q, τ, μ, ι⟩
      · have b :
            60 * #A + 32 * #Y + 54 * #B ≤
              60 * #D + 11 * N + 500 + 22 * #H := by omega
        apply f
        exact dY κ c p i b
      · have u := df β e (r := 2)
          (a := a) (d := d) (len := len) (ð rfl) τ q μ ι j
        change 90 * #C₂ + 36 * #V₂ + 15 * #H ≤ 11 * N + 500 at u
        have b :
            180 * #A + 96 * #Y + 162 * #B ≤
              180 * #D + 37 * N + 2000 + 36 * #H := by omega
        apply f
        exact ek κ c g p b
end a6
open a6
lemma jF : ∃ C : ℕ, ∀ N : ℕ, ∀ A ⊆ À 1 N,
    Γ A → 3 * #A ≤ N + C := by
  refine ⟨2000000000, ?_⟩
  intro N
  induction N using cw with
  | h N ih =>
      intro A b p
      by_cases ν : N < 1000000000
      · let κ := Å b
        simp [aS, Nat.add_sub_cancel_right] at κ
        omega
      let υ : 1000000000 ≤ N := by omega
      let e : 1000 ≤ N := by omega
      by_contra hfail
      let u : 0 < (N + 1) / 2 := by omega
      let δ : (N + 1) / 2 ≤ N := by omega
      let α : N - (N + 1) / 2 < N := by omega
      let n : ą 2000000000
          (N - (N + 1) / 2) (Ń A N ((N + 1) / 2)) := by
        apply ih (N - (N + 1) / 2) α
        · exact f0 b
        · exact jU p
      let c := gj
        u δ hfail n
      rw [jZ b] at c
      let t : ą 2000000000 (N / 3)
          ((ô A N 3 1).image λ x ↦ x / 3) := by
        apply ih (N / 3) (by omega)
        · simpa using dn
            (A := A) (N := N) (k := 3) (ell := 1)
            (by omega) (by omega) b
        · exact dk
            (A := A) (N := N) (k := 3) (ell := 1) (by omega) p
      let β : ą 2000000000 (N / 6)
          ((ô A N 3 2).image λ x ↦ x / 3) := by
        apply ih (N / 6) (by omega)
        · simpa using dn
            (A := A) (N := N) (k := 3) (ell := 2)
            (by omega) (by omega) b
        · exact dk
            (A := A) (N := N) (k := 3) (ell := 2) (by omega) p
      by_cases ζ : 2 * N + 12 ≤ 9 * #(Ç A N)
      · let θ := eY p b ζ
        apply hfail
        omega
      let γ : 9 * #(Ç A N) < 2 * N + 12 := by omega
      by_cases ε : N + 144 ≤ 6 * #(Ç A N)
      · let θ := gO p b ε γ
        apply hfail
        omega
      let m : 6 * #(Ç A N) < N + 144 := by omega
      by_cases i : #(Æ A N) ≤
          3 * #(Â A N 0)
      · let w : 0 < #(Â A N 0) := by
          omega
        let z:= kk.1 w
        rcases cm (Â A N 0) with j | B
        · let v : 3 * #(Â A N 0) ≤
              #(Â A N 0 + Â A N 0) + 3 := by
            omega
          let θ := k0 p b i v
          apply hfail
          omega
        · let ⟨a, d, ρ, ι, f⟩ := B
          let y : Í a d (2 * #(Â A N 0) - 1) ⊆
              Â A N 0 + Â A N 0 := by
            simpa [two_mul] using ι
          let q := iU z y
          rcases fQ b e z c i ρ y f with
            rfl | rfl | rfl
          · let θ := iq
              p b z c i m q y
            apply hfail
            omega
          · let θ := fD
              p b z i q y f
            apply hfail
            omega
          · apply hfail
            exact f8
              p b e z c i q y f β
      · let ξ := ŝ A N
        let g : 2 * #(Æ A N) ≤
            3 * (#(Â A N 1) +
              #(Â A N 2)) := by
          omega
        by_cases o : (ř (Â A N 1))
        · by_cases l : (ř (Â A N 2))
          · by_cases μ : #(Ç A N) + 3 ≤
                2 * #(ï A N)
            · let θ := iI p b o l μ
              apply hfail
              omega
            · rcases ay o l with j | B
              · by_cases η : #(Ç A N) + 3 ≤
                    #(Â A N 1) +
                      #(Â A N 2) +
                        min #(Â A N 1)
                          #(Â A N 2)
                · let θ := g4 p b j η
                  apply hfail
                  omega
                · exact gP p b υ
                    (by omega) c m g j t hfail
              · let ⟨a, d, ρ, ι, f⟩ := B
                let q := gw o l ι
                rcases g5 b e o l c g
                    ρ ι f with rfl | rfl | rfl
                · let θ := gS
                    p b o l c g m q ι
                  apply hfail
                  omega
                · let θ := g7
                    p b o l g q ι f
                  apply hfail
                  omega
                · by_cases ο : (a / 3) % 3 = 0
                  · let τ:= Ŵ q
                    let σ : a % 9 = 0 := by omega
                    let θ := f4
                      p b o l c g σ ι f
                    apply hfail
                    omega
                  · apply hfail
                    exact ft
                      p b e o l c g q ο ι f β
          · apply hfail
            exact du (r := 1) (s := 2) (ê ⟨rfl, rfl⟩)
              p b e c g l t
        · apply hfail
          exact du (r := 2) (s := 1) (ð ⟨rfl, rfl⟩)
            p b e c g o t
lemma gH : ∃ K : ℕ, ∀ (m : ℕ) (A : Ψ ℕ),
    A ⊆ À 1 (3 * m) → m + K < #A →
    ∃ a ∈ A, ∃ b : Fin 2 → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i := by
  let ⟨C, o⟩ := jF
  refine ⟨C, ?_⟩
  intro m A h g
  by_contra no
  let c : Γ A := by
    intro a p x k y n d l
    apply no
    refine ⟨a, p, ![x, y], ?_, ?_⟩
    · simp [km, k, ((lt_min_iff.1 d).1), n, ((lt_min_iff.1 d).2)]
    · tauto
  grind
end a5
end
section
namespace Δ
open Finset
def è (r : ℕ) (A : Ψ ℕ) : Prop :=
  ∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ a ∣ ∑ i, b i
lemma g2 (n c k) (a : k ≤ n * c) :
    ∃ t : Fin n → ℕ, (∀ i, t i ≤ c) ∧ ∑ i, t i = k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simpa using a
    exact ⟨λ _ ↦ 0, λ i ↦ i.elim0, by simp [this]⟩
  | succ n ih =>
    let ⟨f, d, b⟩ := ih (k - min k c) (by rw [ai] at a; omega)
    refine ⟨Fin.cons (min k c) f, Fin.forall_fin_succ.2 ⟨by simp, by simpa using d⟩, ?_⟩
    simp only [eL, kp, kq, b]
    omega
lemma dJ {A P : Ψ ℕ} {a J r : ℕ} (o : 0 < J)
    (c : ∀ u ∈ P, ∀ i ∈ À 1 J, i * a + u ∈ A) (e : è r A)
    {u k} (q : u ∈ P) (b : Fin r → ℕ) (p : ∀ i, b i ∈ P)
    (l : ∀ i, u < b i) (d : r ≤ k) (j : k ≤ r * J) :
    ∑ i, b i ≠ k * u := by
  intro f
  let g : k - r ≤ r * (J - 1) := by
    rw [Nat.mul_sub, qD]
    omega
  let ⟨t, s, m⟩ := g2 r (J - 1) (k - r) g
  let n (i : Fin r) := (t i + 1) * a + b i
  let h : a + u ∈ A := by simpa using c u q 1 (Ű.2 ⟨eN, o⟩)
  apply e (a + u) h n
  · grind
  · grind
  · refine ⟨k, ?_⟩
    simp [n, kc, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, eM, Ň, qD, m, f]
    rw [û d]
    ring
lemma jn {A P : Ψ ℕ} {a J r : ℕ} (t : 0 < J)
    (c : ∀ u ∈ P, ∀ i ∈ À 1 J, i * a + u ∈ A)
    (j : è r A) (X) : è r (P.filter λ x ↦ x ≤ X ∧ X < J*x) := by
  intro u v b p m l
  let ⟨o, w, n⟩ := Ŋ.1 v
  let e : 0 < u := by by_contra! hn; simp [show u = 0 by omega] at n
  let ⟨k, q⟩ := l
  let d : r*u ≤ ∑ i, b i := by
    simpa using Ŷ (s := (univ : Ψ (Fin r)))
      (f := λ _ ↦ u) (g := b) (λ i _ ↦ (m i).le)
  let h : ∑ i, b i ≤ r*(J*u) := by
    simpa using Ŷ (s := (univ : Ψ (Fin r)))
      (f := b) (g := λ _ ↦ J*u) (λ i _ ↦ (Ŋ.1 (p i)).2.1.trans n.le)
  rw [q, î u k] at d h
  exact dJ t c j o b (λ i ↦ (Ŋ.1 (p i)).1) m
    (eO d e) (eO (by
      rwa [aT] : k*u ≤ r*J*u) e) (by simpa [Ĕ] using q)
def q9 (B : Ψ ℕ) (a J : ℕ) : Ψ ℕ :=
  Ů (λ u ↦ ∀ k ∈ À 1 J, k * a + u ∈ B) (ů (· % a) B)
lemma dm {B} {a J} (β : 0 < J)
    (c : ∀ b ∈ B, b / a ∈ À 1 J) :
    #B ≤ (J-1) * #(ů (· % a) B) + #(q9 B a J) := by
  let R := (ů (· % a) B)
  let S (u : ℕ) := Ů (λ i ↦ i*a+u ∈ B) (À 1 J)
  let v (u : ℕ) : #(Ů (λ b ↦ b%a=u) B) ≤ #(S u) := by
    apply qd (λ b ↦ b/a)
    · intro x m
      let ⟨f, h⟩ := Ŋ.1 m
      apply Ŋ.2
      exact ⟨c x f, by simpa [← h, Nat.div_add_mod'] using f⟩
    · intro x m y z t
      change x/a=y/a at t
      let w := dV x a
      let α := dV y a
      rw [t, ((Ŋ.1 m).2)] at w
      rw [((Ŋ.1 z).2)] at α
      omega
  let g (u) (hu : u ∈ R) :
      #(Ů (λ b ↦ b%a=u) B) ≤ (J-1) + (if u ∈ q9 B a J then 1 else 0) := by
    let j : S u ⊆ À 1 J := Ä _ _
    let o : #(À 1 J) = J := by simp
    let s := Å j
    let l := v u
    split_ifs with d
    · omega
    · let n : S u ≠ À 1 J := by
        intro r
        apply d
        apply Ŋ.2
        refine ⟨hu, λ k hk ↦ ?_⟩
        rw [← r] at hk
        exact (Ŋ.1 hk).2
      have := card_lt_card (ssubset_of_subset_of_ne j n)
      omega
  let sum := Ŷ g
  rw [← card_eq_sum_card_image] at sum
  let e : q9 B a J ⊆ R := Ä _ _
  simpa [kc, Ĕ, inter_eq_right.2 e] using sum
end Δ
end
section
namespace a7
open Finset Δ
lemma jC {r a X : ℕ} {A P S : Ψ ℕ}
    (o : ∀ u ∈ P, ∀ k ∈ À 1 2, k*a+u ∈ A) (j : è r A)
    (n : S ⊆ P) (c : ∀ u ∈ S, 0 < u ∧ u ≤ X ∧ r*X < (2*r+1)*u) :
    è r S := by
  intro u p b q m v
  let ⟨k, t⟩ := v
  let e : r*u ≤ ∑ i, b i := by
    simpa using Ŷ (s := (univ : Ψ (Fin r))) (f := λ _ ↦ u)
      (g := b) (λ i _ ↦ (m i).le)
  let d : ∑ i, b i ≤ r*X := by
    simpa using Ŷ (s := (univ : Ψ (Fin r))) (f := b)
      (g := λ _ ↦ X) (λ i _ ↦ (c _ (q i)).2.1)
  let eq : ∑ i, b i = k*u := by simpa [Ĕ] using t
  rw [eq] at e d
  let h : k ≤ r*2 := by
    let w:= Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt d (c _ p).2.2)
    omega
  exact dJ (by decide : 0 < 2) o j (n p) b
    (λ i ↦ n (q i)) m (eO e (c _ p).1) h eq
end a7
end
section
open scoped Pointwise
namespace Finset
variable {G : Type*} [qK G] [ķ G]
lemma c6 {s : Ψ G} : (0 : G) ∈ s.å ↔ ř s :=
  @Ł (Multiplicative G) _ _ s
lemma fT {s t : Ψ G} (a : ř t) :
    s.å ⊆ (s + t).å :=
  @dK (Multiplicative G) _ _ s t a
lemma e7 {r : ℕ} (n : 0 < r) (B : Ψ G) (l : ř B) :
    r * #B ≤ #(r • B) + (r - 1) * #((r • B).å) := by
  have g (j : ℕ) (hj : j + 1 ≤ r) :
      (j + 1) * #B ≤ #((j + 1) • B) + j * #((r • B).å) := by
    induction j with
    | zero => simp
    | succ j ih =>
      let T := (j + 1) • B
      let S := (j + 2) • B
      have hS : ř S := l.nsmul
      have k : T + B = S := (succ_nsmul B (j + 1)).symm
      have a : 0 ∈ S.å := c6.2 hS
      have b : #T + #B ≤ #S + #(S.å) := by
        have m := e9 T B
        rw [k] at m
        exact (ks (Å (subset_add_left T a))
          (Å (subset_add_left B a))).trans m
      have f : j + 2 + (r - (j + 2)) = r := by omega
      have c : S.å ⊆ (r • B).å := by
        have i : (ř ((r - (j + 2)) • B)) := l.nsmul
        simpa [S, ← add_nsmul, f] using (fT (s := S) i)
      have e := ih (by omega)
      nlinarith only [b, (Å c), e]
  obtain ⟨j, rfl⟩ := cB n.ne'
  simpa using g j eN
end Finset
end
section
namespace OMA.Λ
open Finset
open scoped Pointwise
lemma iR {G : Type} [qK G] [ķ G]
    (S : Ψ G) (g : ř S) :
    let H := AddAction.stabilizer G (S : Set G)
    let p := QuotientAddGroup.mk' H
    ∀ (q : G ⧸ H), q ∈ (S.image p).å ↔ q = 0 := by
  intro H p
  have c (x : G) : x ∈ H ↔ x +ᵥ S = S := by
    rw [AddAction.mem_stabilizer_iff, ← eP, eQ]
  have b (z : G) : p z ∈ (ů p S) ↔ z ∈ S := by
    constructor
    · intro f
      obtain ⟨y, i, j⟩ := ű.1 f
      have e := qu (a := z - y) i
      rw [(c _).1 (QuotientAddGroup.eq_iff_sub_mem.1 j.symm)] at e
      simpa [vadd_eq_add] using e
    · simp_all;grind
  intro q
  rw [Finset.b7 (g.image _)]
  constructor
  · intro k
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    apply (QuotientAddGroup.eq_zero_iff x).2
    apply (c x).2
    apply kt _ (by simp)
    intro z f
    obtain ⟨y, i, rfl⟩ := qq.1 f
    apply (b _).1
    have h := qu (a := p x) (qo p i)
    rw [k] at h
    simpa [vadd_eq_add, map_add] using h
  · rintro rfl
    simp
lemma fN {r a : ℕ} (D : 2 ≤ r) (ω : 0 < a)
    (T : Ψ ℕ) (A : ř T)
    (ζ : ∀ b : Fin r → ℕ, (∀ i, b i ∈ T) → ¬ a ∣ ∑ i, b i) :
    ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ (∀ b ∈ T, ¬ d ∣ b) ∧
      r * #(ů (λ x ↦ x % d) T) ≤ d + r - 2 := by
  let : NeZero a := ⟨ω.ne'⟩
  let B := T.image (λ x : ℕ ↦ (x : Á a))
  let S := r • B
  have ο : ř B := A.image _
  have hS : ř S := ο.nsmul
  have ψ : (0 : Á a) ∉ S := by
    intro h
    obtain ⟨f, υ⟩ := Finset.mem_nsmul.1 h
    have e (i : Fin r) : ∃ x ∈ T, (x : Á a) = (f i : Á a) :=
      ű.1 (f i).2
    choose b ν J using e
    apply ζ b ν
    apply (â _ _).1
    rw [Nat.cast_sum]
    simpa [J, kv] using υ
  let H := AddAction.stabilizer (Á a) (S : Set (Á a))
  let Q := Á a ⧸ H
  let p := QuotientAddGroup.mk' H
  let C := ů p B
  have α (x : Á a) (θ : x ∈ H) : x +ᵥ S = S := by
    apply Finset.coe_inj.1
    rw [eP]
    exact AddAction.mem_stabilizer_iff.1 θ
  have s : (ů p S) = r • C := kw p B r
  have ε : (0 : Q) ∉ r • C := by
    rw [← s]
    rintro h
    obtain ⟨y, ι, μ⟩ := ű.1 h
    have ρ := qu (a := -y) ι
    rw [(α (-y) (H.neg_mem ((QuotientAddGroup.eq_zero_iff y).1 μ)))] at ρ
    exact ψ (by simpa [vadd_eq_add] using ρ)
  have ξ : (r • C).å = {0} := by
    ext q
    rw [← s, al]
    exact iR S hS q
  have τ : ř C := ο.image _
  have c := Finset.e7 (r := r) (by omega) C τ
  rw [ξ] at c
  have t : r * #C ≤ #(r • C) + (r - 1) := by
    simpa [bH, qD] using c
  let g : Q := p 1
  let d := addOrderOf g
  have o (n : ℕ) : p (n : Á a) = n • g := by
    rw [← map_nsmul]
    simp [qE]
  let : Fintype Q := kx _
  have χ : d = Fintype.card Q := by
    rw [← cu]
    apply addOrderOf_eq_card_of_forall_mem_zmultiples
    intro x
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective H x
    apply AddSubgroup.mem_zmultiples_iff.2
    refine ⟨(z.val : ℤ), ?_⟩
    rw [natCast_zsmul]
    rw [← o, ZMod.natCast_zmod_val]
  have v := Finset.card_lt_univ_of_notMem ε
  have w : 0 < d := χ ▸ kz
  refine ⟨d, w, ?_, ?_, ?_⟩
  · apply qL.2
    simpa using (o a).symm
  · intro b ν β
    have u : p (b : Á a) = 0 := (o b).trans (qL.1 β)
    have γ : p (b : Á a) ∈ C := qo _ (qo _ ν)
    rw [u] at γ
    apply ε
    simpa using (nsmul_mem_nsmul (n := r) γ)
  · have η (n : ℕ) : (n % d) • g = p (n : Á a) :=
      (nsmul_eq_nsmul_iff_modEq.2 (Nat.mod_modEq n d)).trans (o n).symm
    have l : (ů (λ i ↦ i • g) (T.image (λ x ↦ x % d))) = C := by
      dsimp [C, B]
      rw [kA, kA]
      exact Finset.image_congr λ n _ ↦ η n
    have κ : (↑(ů (λ x ↦ x % d) T) : Set ℕ).InjOn (λ i ↦ i • g) := by
      intro x θ y ι σ
      obtain ⟨m, _, rfl⟩ := ű.1 θ
      obtain ⟨n, _, rfl⟩ := ű.1 ι
      have k := nsmul_eq_nsmul_iff_modEq.1 σ
      change m % d % d = n % d % d at k
      simpa [Nat.mod_mod] using k
    have j := Finset.card_image_of_injOn κ
    rw [l] at j
    rw [← j]
    omega
end OMA.Λ
end
section
namespace OMA.Ξ
open Finset
lemma Ŧ {B : Ψ ℕ} {a d k : ℕ} (p : 0 < d)
    (l : B ⊆ Ñ a (a + k*d)) :
    #B ≤ k * #(ů (λ x ↦ x % d) B) := by
  let f := λ x : ℕ ↦ ((x - (a+1)) / d, x % d)
  have b : #B ≤ #((ś k) ×ˢ (B.image λ x ↦ x % d)) := by
    apply qd f
    · intro x c
      have h := ų.1 (l c)
      exact c0.2 ⟨Ō.2 ((aj p).2 (by omega)),
        qo _ c⟩
    · intro x c y q m
      have o := ų.1 (l c)
      have n := ų.1 (l q)
      have e : (x - (a+1))/d = (y - (a+1))/d := Ø Prod.fst m
      have g : x ≡ y [MOD d] := Ø Prod.snd m
      have j : (x-(a+1)) % d = (y-(a+1)) % d :=
        Nat.ModEq.sub_right (by omega) (by omega) g
      have i := ć (x-(a+1)) d
      rw [e, j, ć] at i
      omega
  simp_all
lemma dj {r a d N : ℕ} (β : 2 ≤ r) (γ : N ≤ 2*a)
    (m : a ≤ N) (δ : 16*r < d) (i : d ∣ a) (B)
    (u : B ⊆ Ñ a N) (k : r * #(ů (λ x ↦ x%d) B) ≤ d + r - 2) :
    (r+1)*#B ≤ N + 16*r := by
  let b : 0 < d := by omega
  let ⟨h, t⟩ := i
  let R := (ů (λ x ↦ x%d) B)
  change r*#R ≤ d+r-2 at k
  let c : r*#R ≤ d+r := by omega
  by_cases e : h ≤ 16
  · let f : B ⊆ Ñ a (a+h*d) := by
      grind
    let g:= Ŧ b f
    let l := È r g
    let s := È h c
    let o := Õ r e
    let len := Å u
    rw [bD] at len
    let j : #B + a ≤ N := by omega
    nlinarith only [l, s, o, j, t]
  · let q := (N-a)/d
    let z : q*d ≤ N-a := ar _ _
    let len : N-a < (q+1)*d := by
      rw [bs, bA]
      have := ć (N-a) d
      have := á (N-a) b
      rw [Ĕ ((N-a)/d) d]
      omega
    let g : #B ≤ (q+1)*#R := by
      apply Ŧ b
      intro x v
      let α := ų.1 (u v)
      exact ų.2 ⟨α.1, by omega⟩
    let l := È r g
    let s := È (q+1) c
    let n := È q (show 16*r ≤ d by omega)
    let p := È d (show 16 ≤ h by omega)
    let y : (N-a) + a = N := by omega
    let w := Õ #B β
    nlinarith only [l, s, n, p, z, t, y, γ, m, w, í N, í r]
open Finset
lemma g8 {r a d N : ℕ} (σ : 3 ≤ r)
    (β : 4*r*N ≤ 8*r*a + N)
    (w : a ≤ N) (χ : 16*r < d) (k : d ∣ a) (B : Ψ ℕ)
    (ν : B ⊆ Ñ a N) (l : r * #(ů (λ x ↦ x%d) B) ≤ d + r - 2) :
    (r+1)*#B ≤ N + 32*r := by
  by_cases v : N ≤ 2*a
  · let ε := dj (by omega) v w χ k B ν l
    omega
  let η : N - 2*a + 2*a = N := by omega
  let i := Ø (λ n : ℕ ↦ 4*r*n) η
  let c : 4*r*(N-2*a) ≤ N := by grind
  let δ := Õ (N-2*a) (show 1 ≤ r by omega)
  let u : 4*(N-2*a) ≤ N := by grind
  let b : 8*(N-a) ≤ 5*N := by omega
  let f : 0 < d := by omega
  let ⟨h, ρ⟩ := k
  let R := (ů (λ x ↦ x%d) B)
  change r*#R ≤ d+r-2 at l
  let g : r*#R ≤ d+r := by omega
  by_cases j : h ≤ 16
  · let P := Ů (λ x ↦ x ≤ 2*a) B
    let Q := Ů (λ x ↦ ¬ x ≤ 2*a) B
    let m : P ⊆ Ñ a (a+h*d) := by grind
    let υ := Ŧ f m
    let ι : (ů (λ x ↦ x%d) P) ⊆ R := image_subset_image (Ä _ _)
    let o := (ň υ (È h (Å ι)))
    let z := È r o
    let ο := È h g
    let θ := Õ r j
    let τ : Q ⊆ Ñ (2*a) N := by grind
    let p := Å τ
    rw [bD] at p
    let κ := È r p
    let e : #P+#Q = #B := B.card_filter_add_card_filter_not _
    let t := Ø (λ s : ℕ ↦ r*s) e
    let γ := Õ #B σ
    let ξ : 2*a ≤ N := by omega
    nlinarith only [z, ο, θ, ρ, κ, t, γ, ξ, c, í r]
  · let q := (N-a)/d
    let y : q*d ≤ N-a := ar _ _
    let len : N-a < (q+1)*d := by
      rw [bs, bA]
      have := ć (N-a) d
      have := á (N-a) f
      rw [Ĕ ((N-a)/d) d]
      omega
    let o : #B ≤ (q+1)*#R := by
      apply Ŧ f
      intro x α
      let ψ := ų.1 (ν α)
      exact ų.2 ⟨ψ.1, by omega⟩
    let z := È r o
    let ο := È (q+1) g
    let ζ := È q (show 16*r ≤ d by omega)
    let μ := È d (show 16 ≤ h by omega)
    let γ := Õ #B σ
    nlinarith only [z, ο, ζ, μ, y, ρ, w, b, γ, í N, í r]
lemma ż {r t N L K : ℕ} (A : Ψ ℕ)
    (e : ∀ a ∈ A, 0 < a)
    (g : ∀ a ∈ A, (ř (A.filter λ x ↦ a < x)) →
      ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ (∀ b ∈ A, a < b → ¬ d ∣ b) ∧
        r * #(ů (λ x ↦ x % d) (A.filter λ x ↦ a < x)) ≤ d + r - 2)
    (n : ∀ a ∈ A, ∀ d : ℕ, L < d → d ∣ a →
      r * #(ů (λ x ↦ x % d) (A.filter λ x ↦ a < x)) ≤ d+r-2 →
      t*#(A.filter λ x ↦ a<x) ≤ N+K) :
    t*#A ≤ N + K + t*(L+1) := by
  let δ (a) (ha : a ∈ A) : ∃ d : ℕ, 0 < d ∧ d ∣ a ∧
      (∀ b ∈ A, a < b → ¬ d ∣ b) ∧
      r * #(ů (λ x ↦ x % d) (A.filter λ x ↦ a < x)) ≤ d+r-2 := by
    by_cases m : (ř (A.filter λ x ↦ a < x))
    · exact g a ha m
    · rw [Ķ] at m
      refine ⟨a, e a ha, dvd_refl _, ?_, by simp [m]⟩
      intro b ε w
      let o : b ∈ (A.filter λ x ↦ a < x) := Ŋ.2 ⟨ε, w⟩
      simp [m] at o
  choose! f pos div later size using δ
  let E := Ů (λ x ↦ f x ≤ L) A
  let v : #E ≤ L := by
    let s : #E ≤ #(À 1 (L)) := by
      apply qd f
      · intro x i
        let h := Ŋ.1 i
        exact Ű.2 ⟨pos x h.1, h.2⟩
      · intro x i y γ α
        let l := (Ŋ.1 i).1
        let k := (Ŋ.1 γ).1
        rcases lt_trichotomy x y with h | h | h
        · exact False.elim (later x l y k h (α ▸ div y k))
        · exact h
        · exact False.elim (later y k x l h (α ▸ div x l))
    simpa using s
  let G := Ů (λ x ↦ L < f x) A
  by_cases p : ř G
  · let a := G.min' p
    let z : a ∈ G := min'_mem _ _
    let q := Ŋ.1 z
    let B := Ů (λ x ↦ a < x) A
    let m : t*#B ≤ N+K := n a q.1 (f a) q.2 (div a q.1) (size a q.1)
    let c : A ⊆ E ∪ insert a B := by
      intro x i
      by_cases h : f x ≤ L
      · exact qk _ (Ŋ.2 ⟨i,h⟩)
      · let u : x ∈ G := Ŋ.2 ⟨i, by omega⟩
        let β : a ≤ x := min'_le _ _ u
        by_cases eq : x = a
        · exact qj _ (bB.2 (ê eq))
        · exact qj _ (bB.2 (ð (Ŋ.2 ⟨i, by omega⟩)))
    let η := (ň (Å c) (qn _ _))
    let ζ := card_insert_le a B
    let j : #A ≤ L+1+#B := by omega
    have := È (r+1) j
    nlinarith only [this, m]
  · let c : A ⊆ E := by
      intro x i
      apply Ŋ.2
      refine ⟨i, ?_⟩
      by_contra! h
      exact p ⟨x,Ŋ.2 ⟨i,h⟩⟩
    let s := È (r+1) (ň (Å c) v)
    nlinarith only [s, í N, í r, í K]
lemma iQ {r N} (l : 3 ≤ r) (A : Ψ ℕ)
    (e : ∀ a ∈ A, 0 < a ∧ 4*r*N ≤ 8*r*a + N ∧ a ≤ N)
    (c : ∀ a ∈ A, (ř (A.filter λ x ↦ a < x)) →
      ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ (∀ b ∈ A, a < b → ¬ d ∣ b) ∧
        r * #(ů (λ x ↦ x % d) (A.filter λ x ↦ a < x)) ≤ d + r - 2) :
    (r+1)*#A ≤ N + (r+1)*(16*r+1) + 32*r := by
  rw [Nat.add_right_comm N]
  apply ż A (λ x i ↦ (e x i).1) c
  intro a j d k g f
  apply g8 l (e a j).2.1 (e a j).2.2 k g _ _ f
  intro x i
  grind
end OMA.Ξ
end
section
namespace OMA.Λ
open Finset
lemma Š {r} (l : 2 ≤ r) {A : Ψ ℕ} (e : Δ.è r A)
    (pos : ∀ a ∈ A, 0 < a) (a) (j : a ∈ A)
    (h : (ř (A.filter λ x ↦ a < x))) :
    ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ (∀ b ∈ A, a < b → ¬ d ∣ b) ∧
        r * #(ů (λ x ↦ x % d) (A.filter λ x ↦ a < x)) ≤ d + r - 2 := by
  let ⟨d, k, f, g, c⟩ := fN l (pos a j) _ h
    (λ b hb ↦ e a j b (λ i ↦ (Ŋ.1 (hb i)).1) (λ i ↦ (Ŋ.1 (hb i)).2))
  exact ⟨d, k, f, λ b hb hlt ↦ g b (Ŋ.2 ⟨hb,hlt⟩), c⟩
lemma gU (B) {a d} (k : 0 < a) (i : 0 < d)
    (b : d ∣ a) :
    #(ů (λ x ↦ x % a) B) ≤ (a / d) * #(ů (λ x ↦ x % d) B) := by
  let T := (ů (λ x ↦ x % d) B)
  have c : #(ů (λ x ↦ x % a) B) ≤ #((ś (a / d)) ×ˢ T) := by
    apply qd (λ x ↦ (x / d, x % d))
    · intro x e
      obtain ⟨y, g, rfl⟩ := ű.1 e
      refine c0.2 ⟨Ō.2 ?_, ?_⟩
      · apply (aj i).2
        rw [cE b]
        exact á _ k
      · change y % a % d ∈ T
        rw [e1 _ b]
        exact qo _ g
    · intro x e y g f
      have h : x / d = y / d := Ø Prod.fst f
      have j : x % d = y % d := Ø Prod.snd f
      have eq := ć x d
      rwa [h, j, ć, eq_comm] at eq
  simpa [card_product] using c
lemma az (B) {r a d} (g : 0 < a) (f : 0 < d)
    (b : d ∣ a) (e : r * #(ů (λ x ↦ x % d) B) ≤ d + r - 2) :
    r * #(ů (λ x ↦ x % a) B) ≤ a + (a / d) * r := by
  calc r * #(ů (λ x ↦ x % a) B) ≤ r * ((a/d) * #(ů (λ x ↦ x % d) B)) :=
         È _ (gU B g f b)
       _ = (a/d) * (r * #(ů (λ x ↦ x % d) B)) := by ring
       _ ≤ (a/d) * (d+r) := È _ (by omega)
       _ = _ := by rw [Ĥ, cE b]
lemma d7 {r N} (d : 3 ≤ r) (A)
    (c : ∀ a ∈ A, 0 < a ∧ 4*r*N ≤ 8*r*a + N ∧ a ≤ N) (b : Δ.è r A) :
    (r+1)*#A ≤ N + (r+1)*(16*r+1) + 32*r :=
  OMA.Ξ.iQ d A c
    (Š (by omega) b (λ a ha ↦ (c a ha).1))
end OMA.Λ
end
section
namespace OMA.Ξ
open Finset Δ a7
lemma jE {r a C D : ℕ} (ε : 3 ≤ r) {A P : Ψ ℕ}
    (o : ∀ u ∈ P, ∀ k ∈ À 1 2, k*a+u ∈ A) (p : è r A)
    (m : ∀ (X : ℕ) (S : Ψ ℕ), (∀ x ∈ S, 0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X) →
      è r S → (r+1)*#S ≤ X+C)
    (g : ∀ u ∈ P, u ≤ D) :
    25*#P ≤ 12*D + 25*(100*(C+1)+1) := by
  let F (t : ℕ) := Ů (λ u ↦ u ≤ t) P
  let b (X : ℕ) : 25*#(F X) ≤ 12*X + 25*(100*(C+1)+1) := by
    induction X using cw with
    | h X ih =>
      by_cases q : X ≤ 100*(C+1)
      · let d : F X ⊆ ś (X+1) := by
          intro x f
          exact Ō.2 (by let s := (Ŋ.1 f).2; omega)
        let β := Å d
        rw [bG] at β
        omega
      let t := if r = 3 then 11*X/24 else X/2
      let α : t < X := by dsimp [t]; split_ifs <;> omega
      let S := Ů (λ x ↦ t < x) (F X)
      let c (x : ℕ) (f : x ∈ S) :
          0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X ∧ r*X < (2*r+1)*x := by
        let ⟨w, l⟩ := Ŋ.1 f
        by_cases v : r = 3
        · grind
        · simp [t, aZ v] at l
          let γ : X ≤ 2*x := by omega
          let s := È r γ
          let e : 0 < x := by omega
          exact ⟨e, by nlinarith only [s, í X], ((Ŋ.1 w).2), by nlinarith only [s, e]⟩
      let d : S ⊆ P := (ň (Ä _ _) (Ä _ _))
      let y := m X S (λ x f ↦ ⟨(c x f).1, (c x f).2.1, (c x f).2.2.1⟩)
        (jC o p d (λ x f ↦ ⟨(c x f).1,(c x f).2.2⟩))
      let j : 25*#S + 12*t ≤ 12*X := by
        by_cases v : r = 3
        · grind
        · simp [t, aZ v]
          let δ := Õ #S (show 5 ≤ r+1 by omega)
          omega
      let i := (F X).card_filter_add_card_filter_not (λ x ↦ t < x)
      let eq : ((F X).filter λ x ↦ ¬t<x) = F t := by
        grind
      rw [eq] at i
      change #S + #(F t) = #(F X) at i
      let z := ih t α
      omega
  let eq : F D = P := filter_eq_self.2 g
  simpa [eq] using b D
lemma dQ {r a N E C : ℕ} {A B : Ψ ℕ} (γ : 3 ≤ r) (β : 0 < a)
    (t : a ∈ A) (lo : 2*a ≤ N) (ε : N ≤ 3*a) (l : B ⊆ A)
    (v : B ⊆ Ñ a N) (j : Δ.è r A)
    (α : r*#(ů (·%a) B) ≤ a+E)
    (s : ∀ (X : ℕ) (S : Ψ ℕ), (∀ x ∈ S, 0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X) →
      Δ.è r S → (r+1)*#S ≤ X+C) :
    (24*(r+1)+1)*#B ≤ 24*N+48*E+2*(25*(100*(C+1)+1)) := by
  let P := Δ.q9 B a 2
  let c (u : ℕ) (hu : u ∈ P) (k : ℕ) (hk : k ∈ À 1 2) :
      k*a+u ∈ B := (Ŋ.1 hu).2 k hk
  let e (u : ℕ) (hu : u ∈ P) : u ≤ N-2*a := by
    have := (ų.1 (v (c u hu 2 (by decide)))).2
    omega
  let p := jE γ
    (λ u hu k hk ↦ l (c u hu k hk)) j s e
  let i (b : ℕ) (hb : b ∈ B) : b / a ∈ À 1 2 := by
    let w := ų.1 (v hb)
    let g : b < 3*a := by
      by_contra! hbr
      let eq : b = 3*a := by omega
      let δ : a ∣ b := eq ▸ Į _ _
      let o : a ∣ ∑ _i : Fin r, b := by
        simpa using δ.trans (Į b r)
      exact j a t (λ _ ↦ b) (λ _ ↦ l hb) (λ _ ↦ w.1) o
    refine Ű.2 ⟨ah w.1.le β, ?_⟩
    exact kB ((aj β).2 g)
  let m : #B ≤ #(ů (·%a) B) + #P := by
    simpa [P] using Δ.dm (B := B) (by decide : 0 < 2) i
  let q : P ⊆ (ů (·%a) B) := Ä _ _
  let h : #B ≤ 2*#(ů (·%a) B) := by have := Å q; omega
  let f : 25 ≤ 24*r := by omega
  let d := È (24*r-25) h
  let eq := û f
  let y := Ø (λ n : ℕ ↦ n*#B) eq
  let z := Ø (λ n : ℕ ↦ n*#(ů (·%a) B)) eq
  grind
lemma dd {r a d N : ℕ} (u : 3 ≤ r) (w : N ≤ 3*a)
    (g : a ≤ N) (v : 64*r < d) (i : 64 < a/d)
    (B) (s : B ⊆ Ñ a N)
    (f : r * #(ů (λ x ↦ x%d) B) ≤ d + r - 2) :
    (24*(r+1)+1)*#B ≤ 24*N+100*r := by
  let c : 0 < d := by omega
  let m := (ň (Õ d (show 64 ≤ a/d by omega)) (ar _ _))
  let R := (ů (λ x ↦ x%d) B)
  change r*#R ≤ d+r-2 at f
  let e : r*#R ≤ d+r := by omega
  let b : 3*(N-a) ≤ 2*N := by omega
  let q := (N-a)/d
  let o : q*d ≤ N-a := ar _ _
  let len : N-a < (q+1)*d := by
    rw [bs, bA]
    have := ć (N-a) d
    have := á (N-a) c
    rw [Ĕ ((N-a)/d) d]
    omega
  let j : #B ≤ (q+1)*#R := by
    apply Ŧ c
    intro x l
    let p := ų.1 (s l)
    exact ų.2 ⟨p.1, by omega⟩
  let k := È r j
  let t := È (q+1) e
  let h := È q (show 64*r ≤ d by omega)
  let n := Õ #B u
  grind
lemma bl {s t b N D : ℕ} (e : 0 < s)
    (a : (s*t+1)*b ≤ s*N+D) : t*b ≤ N+D := by
  let d := Õ D (show 1 ≤ s by omega)
  let c : s*(t*b) ≤ s*(N+D) := by grind
  exact qy c e
lemma gF {r N} (u : 3 ≤ r) (A : Ψ ℕ)
    (h : ∀ a ∈ A, 0 < a ∧ N ≤ 3*a ∧ a ≤ N) (k : è r A) :
    (r+1)*#A ≤ N + (48*(64*r) + 2*(25*(100*((r+1)*(16*r+1)+32*r+1)+1)) + 100*r + 16*r) + (r+1)*(64*r+1) := by
  let pos (a) (p : a ∈ A) := (h a p).1
  apply ż A pos (OMA.Λ.Š (by omega) k pos)
  intro a c d z j g
  let B := Ů (λ x ↦ a < x) A
  change (r+1)*#B ≤ _
  let q : B ⊆ Ñ a N := by grind
  let i := pos a c
  let p := (h a c).2.1
  let n := (h a c).2.2
  by_cases l : N ≤ 2*a
  · have := dj (by omega : 2≤ r) l n (by omega : 16*r<d) j B q g
    omega
  by_cases m : 64 < a/d
  · have := bl (s := 24) (by decide) (dd u p n z m B q g)
    omega
  · let f := OMA.Λ.az B i (by omega : 0<d) j g
    let y := (ň f (aU (Õ r (show a/d≤64 by omega)) a))
    let w (X : ℕ) (S : Ψ ℕ)
        (hs : ∀ x ∈ S, 0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X) (o : è r S) :
        (r+1)*#S ≤ X+((r+1)*(16*r+1)+32*r) := by
      simpa [cp] using OMA.Λ.d7 u S hs o
    let e := dQ u i c (by omega : 2*a ≤ N) p
      (show B ⊆ A by exact Ä _ _) q k y w
    let α := bl (s := 24) (t := r+1) (b := #B) (N := N)
      (D := 48*(64*r) + 2*(25*(100*((r+1)*(16*r+1)+32*r+1)+1))) (by decide)
      (by simpa [cp] using e)
    omega
lemma iz {r m a E : ℕ} (o : 3 ≤ r) (A B : Ψ ℕ)
    (k : B ⊆ A) (n : B ⊆ Ñ a ((r+1)*m))
    (b : 2*#(Ñ (r*m) ((r+1)*m) ∩ A) ≤ m)
    (f : r*#B ≤ a+E) :
    (24*(r+1)+1)*#B ≤ 24*((r+1)*m)+25*E := by
  let T := Ñ (r*m) ((r+1)*m) ∩ A
  by_cases i : a ≤ r*m
  · let d : B ⊆ Ñ a (r*m) ∪ T := by
      grind
    let c := (ň (Å d) (qn _ _))
    rw [bD] at c
    let g : (r+1)*#B ≤ (r+1)*(m+E) := by grind
    let h:= qy g (by omega)
    nlinarith only [c, (û i), b, f, h, í m]
  · let d : B ⊆ T := by
      grind
    let l:= (ň (È 2 (Å d)) b)
    nlinarith only [l, (È r l), í m, í E]
lemma gV {r m} (q : 3 ≤ r) (A : Ψ ℕ)
    (g : ∀ a ∈ A, 0 < a ∧ (r+1)*m ≤ 3*a ∧ a ≤ (r+1)*m)
    (j : è r A) (f : 2*#(Ñ (r*m) ((r+1)*m) ∩ A) ≤ m) :
    (24*(r+1)+1)*#A ≤ 24*((r+1)*m) +
      (3072*r + 2*(25*(100*((r+1)*(16*r+1)+32*r+1)+1))) +
      (24*(r+1)+1)*(64*r+1) := by
  let N := (r+1)*m
  let pos (a) (s : a ∈ A) := (g a s).1
  apply ż A pos (OMA.Λ.Š (by omega) j pos)
  intro a b d β l i
  let B := Ů (λ x ↦ a < x) A
  change (24*(r+1)+1)*#B ≤ 24*N+_
  let n : B ⊆ A := Ä _ _
  let o : B ⊆ Ñ a N := by grind
  let c := pos a b
  let s : N ≤ 3*a := (g a b).2.1
  let u : a ≤ N := (g a b).2.2
  by_cases k : 64 < a/d
  · have := dd q s u β k B o i
    omega
  let e := OMA.Λ.az B c (by omega : 0<d) l i
  let α := (ň e (aU (Õ r (show a/d≤64 by omega)) a))
  by_cases v : N ≤ 2*a
  · let z : #B ≤ #(ů (λ x ↦ x%a) B) := by
      let γ : B ⊆ Ñ a (a+1*a) := by grind
      simpa [bA] using Ŧ c γ
    let h := iz q A B n o f (ň (È r z) α)
    change (24*(r+1)+1)*#B ≤ 24*N+25*(64*r) at h
    omega
  · let w (X : ℕ) (S : Ψ ℕ)
        (hs : ∀ x ∈ S, 0 < x ∧ 4*r*X ≤ 8*r*x+X ∧ x ≤ X) (p : è r S) :
        (r+1)*#S ≤ X+((r+1)*(16*r+1)+32*r) := by
      simpa [cp] using OMA.Λ.d7 q S hs p
    let h := dQ q c b (by omega : 2*a ≤ N) s n o j α w
    convert h using 1 <;> ring
end OMA.Ξ
end
section
namespace OMA.a1
open Finset Δ
def ţ (r J C : ℕ) : Prop :=
  ∀ (N : ℕ) (A : Ψ ℕ), (∀ a ∈ A, 0 < a ∧ N ≤ J*a ∧ a ≤ N) →
    è r A → (r+1)*#A ≤ N+C
open Finset Δ OMA.Ξ
lemma jy {r J} (e : 3 ≤ J) (f : J < r) :
    (4*J+1)*J + 4*(r+1) + 1 ≤ 4*J*(r+1) := by
  let b : r-(J+1)+(J+1)=r := by omega
  let a : J-1+1=J := by omega
  let c := Ø (λ z : ℕ ↦ J*z) b
  let d := Ø (λ z : ℕ ↦ z*(r-(J+1))) a
  grind
lemma gJ {r J X C t b : ℕ} (i : 3 ≤ J) (j : J < r)
    (g : (r+1)*b ≤ X+C) (e : J*t ≤ X) (h : J*(4*J+1)*C ≤ X) :
    (4*J+1)*b+4*t ≤ 4*X := by
  let f := È (J*(4*J+1)) g
  let c := È (4*(r+1)) e
  let d := Õ X (jy i j)
  let a : J*(r+1)*((4*J+1)*b+4*t) ≤ J*(r+1)*(4*X) := by grind
  exact qy a (by positivity)
lemma gd {r a J C D : ℕ} (w : 3 ≤ J) (y : J < r) {A P : Ψ ℕ}
    (b : ∀ u ∈ P, ∀ k ∈ À 1 J, k*a+u ∈ A) (n : è r A)
    (j : ţ r J C) (e : ∀ u ∈ P, u ≤ D) :
    (4*J+1)*#P ≤ 4*D + (4*J+1)*(J*(4*J+1)*C+1) := by
  let F (t : ℕ) := Ů (λ u ↦ u ≤ t) P
  let o (X : ℕ) : (4*J+1)*#(F X) ≤ 4*X + (4*J+1)*(J*(4*J+1)*C+1) := by
    induction X using cw with
    | h X ih =>
      by_cases g : X ≤ J*(4*J+1)*C
      · let m : F X ⊆ ś (X+1) := by
          intro x p
          exact Ō.2 (by have := (Ŋ.1 p).2; omega)
        let s := Å m
        rw [bG] at s
        have := È (4*J+1) (show #(F X) ≤ J*(4*J+1)*C+1 by omega)
        omega
      let t := X/J
      let q : t < X := Nat.div_lt_self (by omega) (by omega)
      let S := Ů (λ u ↦ u ≤ X ∧ X < J*u) P
      let i := j X S (by
        intro x p
        let h := (Ŋ.1 p).2
        let v : 0 < x := by grind
        exact ⟨v,h.2.le,h.1⟩) (jn (by omega : 0<J) b n X)
      let c := gJ w y i (cC X J) (le_of_not_ge g)
      let f := (F X).card_filter_add_card_filter_not (λ x ↦ t < x)
      let l (x : ℕ) : t<x ↔ X<J*x := by
        rw [aj (by omega : 0<J), Ĕ]
      have E : ((F X).filter λ x ↦ t<x) = S := by grind
      have B : ((F X).filter λ x ↦ ¬t<x) = F t := by grind
      rw [E,B] at f
      let z := ih t q
      let d := Ø (λ k ↦ (4*J+1)*k) f
      rw [Ĥ] at d
      omega
  let h := o D
  let eq : F D = P := filter_eq_self.2 e
  simpa [eq] using h
lemma j5 {r J N a E K R P B : ℕ} (z : 3 ≤ J) (u : J < r)
    (lo : J*a ≤ N) (b : r*R ≤ a+E) (f : P ≤ R)
    (c : (4*J+1)*P ≤ 4*(N-J*a)+K) (d : B ≤ (J-1)*R+P) :
    (4*J*(r+1)+1)*B ≤ 4*J*N+4*J*J*E+J*K := by
  let i : J-1+1=J := by omega
  let j := Ø (λ k : ℕ ↦ k*R) i
  let g : B ≤ J*R := by grind
  let H := 4*J*r
  let L := (4*J+1)*(J-1)
  let x : L ≤ H := by
    dsimp [L,H]
    nlinarith only [(È (4*J) u.le),(Ø (λ k : ℕ ↦ (4*J+1)*k) i),í J]
  let m := Ø (λ n : ℕ ↦ 4*J*n) (û lo)
  let y := È (J*(4*J+1)) d
  let w := È J c
  let t := È (4*J*J) b
  let h := È (H-L) g
  let e := û x
  let s := Ø (λ n : ℕ ↦ n*B) e
  let q := Ø (λ n : ℕ ↦ n*J*R) e
  let v := Ø (λ k : ℕ ↦ (4*J+1)*k*B) i
  grind
lemma cY {r J a N E C : ℕ} {A B : Ψ ℕ} (s : 3 ≤ J) (q : J < r)
    (t : 0 < a) (o : a ∈ A) (lo : J*a ≤ N) (w : N ≤ (J+1)*a)
    (i : B ⊆ A) (p : B ⊆ Ñ a N) (h : è r A)
    (d : r*#(ů (·%a) B) ≤ a+E) (l : ţ r J C) :
    (4*J*(r+1)+1)*#B ≤ 4*J*N+4*J*J*E+J*((4*J+1)*(J*(4*J+1)*C+1)) := by
  let P := Δ.q9 B a J
  let c (u : ℕ) (hu : u ∈ P) (k : ℕ) (hk : k ∈ À 1 J) :
      k*a+u ∈ B := (Ŋ.1 hu).2 k hk
  let f (u) (hu : u ∈ P) : u ≤ N-J*a := by
    have := (ų.1 (p (c u hu J (Ű.2 ⟨by omega,eN⟩)))).2
    omega
  let g (b : ℕ) (hb : b ∈ B) : b / a ∈ À 1 J := by
    let z := ų.1 (p hb)
    let e : b < (J+1)*a := by
      by_contra! hbr
      let eq : b = (J+1)*a := by omega
      let v : a ∣ b := eq ▸ Į _ _
      let m : a ∣ ∑ _i : Fin r, b := by
        simpa using v.trans (Į b r)
      exact h a o (λ _ ↦ b) (λ _ ↦ i hb) (λ _ ↦ z.1) m
    refine Ű.2 ⟨ah z.1.le t, ?_⟩
    exact kB ((aj t).2 e)
  let j : P ⊆ (ů (·%a) B) := Ä _ _
  exact j5 s q lo d (Å j) (gd s q (λ u hu k hk ↦ i (c u hu k hk)) h l f)
    (Δ.dm (by omega : 0<J) g)
lemma cV {r a d N : ℕ} (γ : 3 ≤ r) (q : a ≤ N) (k : N ≤ r*a)
    (β : 4*r*r*(r+1) < d) (m : 4*(r+1) < a/d)
    (B) (p : B ⊆ Ñ a N)
    (o : r * #(ů (λ x ↦ x%d) B) ≤ d+r-2) :
    (2*r*r*(r+1)+1)*#B ≤ 2*r*r*N+2*r*r*(r+1) := by
  let R := (ů (λ x ↦ x%d) B)
  change r*#R ≤ d+r-2 at o
  let t := (N-a)/d
  let c : 0 < d := by omega
  let b : t*d ≤ N-a := ar _ _
  let e := (ň (Õ d m.le) (ar _ _))
  let n : t*(4*r*r*(r+1)) ≤ r*a := by
    exact (ň (È t β.le) (ň b (by omega)))
  let u : t*(4*r*(r+1)) ≤ a := by
    apply qy _ (by omega : 0<r)
    convert n using 1 <;> ring
  let len : N-a < (t+1)*d := by
    rw [ai]
    let y := ć (N-a) d
    let v := á (N-a) c
    rw [Ĕ ((N-a)/d) d]
    omega
  let l : #B ≤ (t+1)*#R := by
    apply OMA.Ξ.Ŧ c
    intro x w
    let h := ų.1 (p w)
    exact ų.2 ⟨h.1, by omega⟩
  let g := È r l
  let f := È (t+1) (show r*#R ≤ d+r by omega)
  let j : r*#B ≤ N-a+d+t*r+r := by grind
  let L := È (r+1) j
  let s := Ø (λ z : ℕ ↦ (r+1)*z) (û q)
  let α : 2*r*((r+1)*#B)+a ≤ 2*r*N+2*r*(r+1) := by grind
  let C := Å p
  rw [bD] at C
  let card : #B ≤ r*a := by omega
  let i := È r α
  grind
lemma ip {r J C : ℕ} (η : 3 ≤ J) (ζ : J < r) (l : ţ r J C) :
    ∃ K : ℕ, ţ r (J+1) K := by
  let L := 4*r*r*(r+1)
  let E := 4*(r+1)*r
  let K := C + 2*r*r*(r+1) + (4*J*J*E + J*((4*J+1)*(J*(4*J+1)*C+1)))
  refine ⟨K + (r+1)*(L+1), ?_⟩
  intro N A j g
  let pos (a : ℕ) (w : a ∈ A) := (j _ w).1
  rw [← cp N K]
  apply OMA.Ξ.ż (L := L) A pos
    (OMA.Λ.Š (by omega) g pos)
  intro a e d δ u k
  let B := Ů (λ x ↦ a < x) A
  change (r+1)*#B ≤ N + K
  let y : B ⊆ Ñ a N := by grind
  let n : è r B := λ x q b hb ↦ g _ (Ŋ.1 q).1 b
    (λ i ↦ (Ŋ.1 (hb i)).1)
  let w := (j a e).1
  let β := (j a e).2.1
  by_cases f : N ≤ J*a
  · let h := l N B (by
      intro x q
      let ε := ų.1 (y q)
      exact ⟨by omega, (ň f (È J ε.1.le)), ε.2⟩) n
    dsimp [K]
    omega
  by_cases p : 4*(r+1) < a/d
  · let m:= (ň β (Õ a ζ))
    let o := cV (r := r) (by omega) ((j a e).2.2) m δ p B y k
    let γ : 0 < r := by omega
    let h := bl (s := 2*r*r) (by positivity) o
    dsimp [K]
    omega
  · let v : 0 < d := by dsimp [L] at δ; omega
    let c :=
      (ň (OMA.Λ.az B w v u k) (aU (Õ r (show a/d ≤ 4*(r+1) by omega)) a))
    let o := cY η ζ w e (by omega : J*a ≤ N) β
      (show B ⊆ A by exact Ä _ _) y g c l
    let h := bl (s := 4*J) (t := r+1) (b := #B) (N := N)
      (D := 4*J*J*E + J*((4*J+1)*(J*(4*J+1)*C+1))) (by positivity)
      (by simpa [cp] using o)
    dsimp [K]
    omega
lemma d5 (r) (b : 3 ≤ r) : ∃ C : ℕ, ţ r r C := by
  let c (j : ℕ) : j+3 ≤ r → ∃ C : ℕ, ţ r (j+3) C := by
    induction j with
    | zero =>
      intro _
      exact ⟨(48*(64*r) + 2*(25*(100*((r+1)*(16*r+1)+32*r+1)+1)) + 100*r + 16*r) + (r+1)*(64*r+1),
        by intro N A h f; simpa [cp] using OMA.Ξ.gF b A h f⟩
    | succ j ih =>
      intro h
      let ⟨C, a⟩ := ih (by omega)
      exact ip (by omega) (by omega) a
  simpa [û b] using c (r-3) (by omega)
lemma cq {r M t N C D b : ℕ} (le : t ≤ M) (c : (r+1)*b ≤ N+C)
    (a : (t*(r+1)+1)*b ≤ t*N+D) :
    (M*(r+1)+1)*b ≤ M*N+(D+M*C) := by
  let d := È (M-t) c
  let h := û le
  let f := Ø (λ k : ℕ ↦ k*(r+1)*b) h
  let g := Ø (λ k : ℕ ↦ k*N) h
  let e := Õ C (aL M t)
  grind
lemma gb (r) (γ : 3 ≤ r) :
    ∃ K : ℕ, ∀ (m : ℕ) (A : Ψ ℕ),
      (∀ a ∈ A, 0 < a ∧ (r+1)*m ≤ r*a ∧ a ≤ (r+1)*m) → è r A →
      2*#(Ñ (r*m) ((r+1)*m) ∩ A) ≤ m →
      (24*r*r*(r+1)+1)*#A ≤ 24*r*r*((r+1)*m)+K := by
  let ⟨C, t⟩ := d5 r γ
  let G := (3072*r + 2*(25*(100*((r+1)*(16*r+1)+32*r+1)+1))) +
    (24*(r+1)+1)*(64*r+1)
  let M := 24*r*r
  let L := 4*r*r*(r+1)
  let E := 4*(r+1)*r
  let P := 2*r*r*(r+1)
  let H := 4*r*r*E+r*((4*r+1)*(r*(4*r+1)*C+1))
  let D := G+P+H
  refine ⟨D+M*C+(M*(r+1)+1)*(L+1), ?_⟩
  intro m A n l p
  let N := (r+1)*m
  let pos (a) (w : a ∈ A) := (n a w).1
  rw [← cp (M*N)]
  apply ż A pos (OMA.Λ.Š (by omega) l pos)
  intro a j d ο y q
  let B := Ů (λ x ↦ a < x) A
  let e : B ⊆ A := Ä _ _
  let ε : B ⊆ Ñ a N := λ x hx ↦ ų.2
    ⟨(Ŋ.1 hx).2,(n x (e hx)).2.2⟩
  let k : è r B := λ x hx b hb ↦ l _ (e hx) b (λ i ↦ e (hb i))
  let g := t N B (λ x hx ↦ n x (e hx)) k
  let w := pos a j
  let ζ : a ≤ N := (n a j).2.2
  let β : N ≤ r*a := (n a j).2.1
  by_cases θ : N ≤ 3*a
  · let z (x) (hx : x ∈ B) : 0 < x ∧ N ≤ 3*x ∧ x ≤ N := by
      let h := ų.1 (ε hx)
      exact ⟨pos x (e hx),by omega,h.2⟩
    let card := Å (inter_subset_inter (Subset.rfl (s := Ñ (r*m) N)) e)
    let ν : 2*#(Ñ (r*m) N ∩ B) ≤ m := (ň (È 2 card) p)
    let c : (24*(r+1)+1)*#B ≤ 24*N+G := by
      simpa [N,G,cp] using gV γ B z k ν
    let o : 24 ≤ M := by dsimp [M]; nlinarith [ak γ γ]
    apply cq o g
    exact (ň c (aU (by dsimp [D]; omega) _))
  by_cases δ : 4*(r+1) < a/d
  · let c := cV γ ζ β ο δ B ε q
    let o : 2*r*r ≤ M := by dsimp [M]; gcongr <;> decide
    apply cq o g
    exact (ň c (aU (by dsimp [D,P]; omega) _))
  · let J := (N-1)/a
    let ρ : 3 ≤ J := by
      apply (aQ w).2
      omega
    let F : J < r := by
      apply (aj w).2
      omega
    let η : J*a ≤ N := (ň (ar _ _) (aL _ _))
    let κ : N ≤ (J+1)*a := by
      let τ := ć (N-1) a
      let μ := á (N-1) w
      rw [bs,bA,Ĕ ((N-1)/a) a]
      omega
    let α : 0 < d := by omega
    let u := OMA.Λ.az B w α y q
    let σ := u.trans (aU
      (Õ r (show a/d ≤ 4*(r+1) by omega)) a)
    let v : ţ r J C := by
      intro X S hS f
      exact t X S (λ x hx ↦ ⟨(hS x hx).1,(hS x hx).2.1.trans
        (Õ x F.le),(hS x hx).2.2⟩) f
    let ι := cY ρ F w j η κ e ε l σ v
    let o : 4*J ≤ M := by
      have := Õ r (show 1 ≤ r by omega)
      dsimp [M]
      nlinarith only [F, this, í (r*r)]
    apply cq o g
    let ξ : 4*J*J*E+J*((4*J+1)*(J*(4*J+1)*C+1)) ≤ H := by
      dsimp [H]
      gcongr <;> omega
    change (4*J*(r+1)+1)*#B ≤ 4*J*N+4*J*J*E+J*((4*J+1)*(J*(4*J+1)*C+1)) at ι
    dsimp [D]
    omega
end OMA.a1
end
section
namespace a0
open Finset
lemma dz (q t s) (j : s ≤ q) (R) :
    ∀ (v : ℕ) (B : Ψ ℕ), B ⊆ Đ v (v + (t * q + s)) →
      (∀ b ∈ B, b % q ∈ R) → #B ≤ t * #R + min s #R := by
  let e (v : ℕ) (B : Ψ ℕ) (a : B ⊆ Đ v (v+q))
      (d : ∀ b ∈ B, b % q ∈ R) : #B ≤ #R := by
    apply qd (λ x : ℕ ↦ x % q) d
    exact (kC v q).mono (by exact_mod_cast a)
  induction t with
  | zero =>
    intro v B a d
    simp only [Nat.zero_mul, Nat.zero_add] at a ⊢
    apply le_min
    · have := Å a
      simpa using this
    · apply e v B _ d
      exact (ň a (Ico_subset_Ico_right (by omega)))
  | succ t ih =>
    intro v B a d
    let P := (Ů (λ b ↦ b < v+q) B)
    let Q := (Ů (λ b ↦ ¬b < v+q) B)
    let k : #P ≤ #R := by
      apply e v P
      · grind
      · grind
    let i : #Q ≤ t * #R + min s #R := by
      apply ih (v+q) Q
      · grind
      · grind
    let f := B.card_filter_add_card_filter_not (λ b ↦ b < v+q)
    change #P + #Q = #B at f
    rw [ai]
    omega
open Finset
lemma jb {r m q c b : ℕ} (ο : 3 ≤ r) (F : 0 < q)
    (μ : q ≤ m) (G : r*c ≤ q+r-2) (a : 2*m < (r+1)*b)
    (ε : b ≤ (m / q)*c + min (m % q) c) :
    q ≤ 6*r ∨ (r*m/(r+1) - r ≤ q ∧ q ≤ r*m/(r+1)+2) := by
  by_cases d : q ≤ 6*r
  · exact ê d
  right
  let t := m/q
  let s := m%q
  let e : s + t*q = m := by
    simpa [Ĕ] using ć m q
  let α : 3*c ≤ r*c := Õ c ο
  let γ : r*c ≤ q+r := by omega
  let E : (r+1)*c ≤ 2*q := by grind
  let ξ : (3*r+1)*c ≤ 4*q := by grind
  let i : b ≤ t*c + min s c := ε
  let w (n : ℕ) : (r+1)*min n c ≤ 2*n+(r-1)*c := by
    let ι : r-1+1=r := by omega
    nlinarith only [(È (r-1) (cM n c)),bI n c,(Ø (λ j ↦ j*(min n c)) ι)]
  let χ : t ≤ 1 := by
    by_contra! high
    let l : (2*q-(r+1)*c) + (r+1)*c = 2*q := û E
    let ρ := Ø (λ k ↦ k*c) (show r-1+1=r by omega)
    nlinarith only [(Ø (λ k ↦ t*k) l),(Õ (2*q-(r+1)*c) high),l,ρ,ξ,(È (r+1) i),w s,a,e]
  let z : t = 1 := Nat.le_antisymm χ (ah μ F)
  rw [z, bA] at e i
  let ω : b ≤ 2*c := by omega
  let C : b ≤ c+s := by omega
  let B : r*m < (r+1)*(q+r) := by
    let o : m < (r+1)*c := by nlinarith only [(È (r+1) ω),a]
    let u := eS o (show 0 < r by omega)
    nlinarith only [u,(È (r+1) γ)]
  let ν : r*m/(r+1) < q+r :=
    (aj (by omega : 0<r+1)).2 (by simpa [Ĕ] using B)
  refine ⟨by omega, ?_⟩
  let σ := eS (a.trans_le (È (r+1) C)) (show 0 < r by omega)
  let δ : (r-1)*(r+1)*q < (r-1)*(r*m)+2*(r-1)*(r+1) := by
    let ζ := Ø (λ k : ℕ ↦ k*(r+1)*q) (show r-1+1=r by omega)
    let κ := Ø (λ k : ℕ ↦ k*(r*m)) (show r-1+1=r by omega)
    let η := Ø (λ k : ℕ ↦ k*(r+1)) (show r-1+1=r by omega)
    nlinarith only [σ,(È (r+1) γ),(Ø (λ x : ℕ ↦ r*(r+1)*x) e),ζ,κ,η,ο,e]
  let clear : (r+1)*q < r*m+2*(r+1) := Nat.lt_of_mul_lt_mul_left (by
    calc (r-1)*((r+1)*q) = (r-1)*(r+1)*q := by ring
         _ < (r-1)*(r*m)+2*(r-1)*(r+1) := δ
         _ = (r-1)*(r*m+2*(r+1)) := by ring)
  let v := ć (r*m) (r+1)
  let y := á (r*m) (show 0<r+1 by omega)
  by_contra! fail
  let A := È (r+1) (show r*m/(r+1)+3 ≤ q by omega)
  nlinarith only [A,clear,v,y]
lemma jl {r m b a : ℕ} (i : 3 ≤ r) (j : (r+1)*r*r ≤ m)
    (e : 2*m < (r+1)*b) (h : r*b ≤ a+r-2) :
    (r+1)*m ≤ r*a := by
  let d : (r+1)*(r+1)+1 ≤ 2*r*r := by
    have := Õ r i
    nlinarith only [this,i]
  let g := Õ m d
  let f := È (r*r) e.le
  let c := È (r*(r+1)) (show r*b ≤ a+r by omega)
  apply qy _ (by omega : 0<r+1)
  grind
lemma d1 (r) (δ : 3 ≤ r) : ∃ K : ℕ, ∀ (m : ℕ) (A : Ψ ℕ),
    A ⊆ À 1 ((r+1)*m) → Δ.è r A →
    2*m < (r+1)*#(Ñ (r*m) ((r+1)*m) ∩ A) → #A ≤ m+K := by
  let ⟨C, o⟩ := OMA.a1.d5 r δ
  refine ⟨C+(7*r+4)+(r+1)*((r+1)*r*r), ?_⟩
  intro m A k n d
  by_cases ε : (r+1)*r*r ≤ m
  · let N := (r+1)*m
    let B := Ñ (r*m) N ∩ A
    let D := (Ů (λ a ↦ r*a < N) A)
    let U := (Ů (λ a ↦ ¬r*a < N) A)
    let E := ś (6*r+1) ∪ À (r*m/(r+1)-r) (r*m/(r+1)+2)
    let θ : #E ≤ 7*r+4 := by
      let h := qn (ś (6*r+1)) (À (r*m/(r+1)-r) (r*m/(r+1)+2))
      simp [bG, aS] at h
      change #(range (6*r+1) ∪ À (r*m/(r+1)-r) (r*m/(r+1)+2)) ≤ _
      omega
    let g := A.card_filter_add_card_filter_not (λ a ↦ r*a < N)
    change #D + #U = #A at g
    let ξ : #U ≤ m+C := by
      let p : Δ.è r U := λ x j b β ↦ n _ (Ŋ.1 j).1 b
        (λ i ↦ (Ŋ.1 (β i)).1)
      let c := o N U (by
        intro x j
        let h := Ŋ.1 j
        let ρ := Ű.1 (k h.1)
        exact ⟨ρ.1, le_of_not_gt h.2, ρ.2⟩) p
      change (r+1)*#U ≤ (r+1)*m+C at c
      by_contra! high
      let τ := È (r+1) (show m+C+1 ≤ #U by omega)
      nlinarith only [c,τ,í (r*C),í r]
    let σ : B ⊆ Đ (r*m+1) (r*m+1+m) := by grind
    let t (a : ℕ) (e : a ∈ D) : a ≤ r*m := by
      let h := (Ŋ.1 e).2
      change r*a < (r+1)*m at h
      rw [bs, bA] at h
      let υ := Õ a δ
      let ω := Õ m δ
      omega
    let u (a : ℕ) (e : a ∈ D) : B ⊆ (Ů (λ x ↦ a < x) A) := by grind
    let w : ř B := by
      apply kk.1
      by_contra! z
      change 2*m < (r+1)*#B at d
      let ψ : #B=0 := by omega
      simp [ψ] at d
    let ι (a : ℕ) (e : a ∈ D) : ∃ q : ℕ, 0 < q ∧ q ∣ a ∧
          (∀ x ∈ A, a < x → ¬ q ∣ x) ∧
          r*#(ů (λ x ↦ x%q) (Ů (λ x ↦ a < x) A)) ≤ q+r-2 :=
      OMA.Λ.Š (by omega) n (λ x j ↦ (Ű.1 (k j)).1)
        a (Ŋ.1 e).1 (w.mono (u a e))
    choose! f fpos fdvd fonly fcard using ι
    let y (a : ℕ) (e : a ∈ D) : f a ∈ E := by
      let q := f a
      let c := Å (image_subset_image (f := λ x ↦ x%q) (u a e))
      let μ:= (ň (È r c) (fcard a e))
      let l:= fpos a e
      by_cases κ : q ≤ m
      · let ζ := ć m q
        let η : m/q*q + m%q = m := by simpa [Ĕ,Nat.add_comm] using ζ
        let α : B ⊆ Đ (r*m+1) (r*m+1+(m/q*q + m%q)) := by simpa [η] using σ
        rcases jb δ l κ μ d (dz q (m/q) (m%q) (á _ l).le (ů (λ x ↦ x%q) B) (r*m+1) B α (λ x j ↦ qo _ j)) with h | h
        · exact qk _ (Ō.2 (by omega : q < 6*r+1))
        · exact qj _ (Ű.2 h)
      · let ν : (B : Set ℕ).InjOn (λ x ↦ x%q) := by
          apply (kC (r*m+1) q).mono
          intro x j
          let h := aw.1 (σ j)
          exact aw.2 ⟨h.1,by omega⟩
        rw [card_image_of_injOn ν] at μ
        let χ := qc (Ű.1 (k (Ŋ.1 e).1)).1 (fdvd a e)
        change q ≤ a at χ
        let s := jl δ ε d (ň μ (by omega : q+r-2≤ a+r-2))
        exact False.elim ((not_lt_of_ge s) (Ŋ.1 e).2)
    let ο : #D ≤ #E := by
      apply qd f y
      intro a e b β v
      rcases lt_trichotomy a b with h | h | h
      · exact False.elim (fonly a e b (Ŋ.1 β).1 h (v.symm ▸ fdvd b β))
      · exact h
      · exact False.elim (fonly b β a (Ŋ.1 e).1 h (v ▸ fdvd a e))
    omega
  · let c := Å k
    simp [aS, Nat.add_one_sub_one] at c
    let h := È (r+1) (show m ≤ (r+1)*r*r by omega)
    omega
end a0
end
section
namespace Θ
open Finset
lemma fr (A B) {L U t s : ℕ}
    (b : #(À L U \ A) ≤ t) (a : #(À L U \ B) ≤ t)
    (m : 2*(L+t) ≤ s) (i : s+2*t ≤ 2*U) :
    ∃ x ∈ A, ∃ y ∈ B, x+y=s := by
  let J := À (s/2-t) (s/2+t)
  by_contra! hn
  let e : J ⊆ (À L U \ A) ∪ (ů (λ y ↦ s-y) (À L U \ B)) := by
    intro x j
    let h := Ű.1 j
    let l : x ∈ À L U := Ű.2 ⟨by omega,by omega⟩
    let k : s-x ∈ À L U := Ű.2 ⟨by omega,by omega⟩
    by_cases g : x∈A
    · let d : s-x ∉ B := λ byw ↦ hn x g (s-x) byw (by omega)
      exact qj _ (ű.2 ⟨s-x,ŵ.2 ⟨k,d⟩,by omega⟩)
    · grind
  let c := (ň (Å e) (qn _ _))
  let f : #J=2*t+1 := by rw [aS]; omega
  grind
lemma cd {t L U b : ℕ} {S} (h : #(À L U \ S) ≤ t)
    (e : L ≤ b) (d : b+t ≤ U) : ∃ x ∈ S, b≤ x ∧ x≤ b+t := by
  by_contra! no
  let a : À b (b+t) ⊆ À L U \ S := by grind
  let c := (ň (Å a) h)
  rw [aS] at c
  omega
open Finset
lemma fk {r t p J : ℕ} (T) (S : Fin r → Ψ ℕ)
    (w : 2*p+1 ≤ J) (g : t < p) (d : r*t*t ≤ (p-t)*p)
    (e : #(À 1 J \ T) ≤ t) (Ú : ∀ i, #(À 1 J \ S i) ≤ t) :
    ∃ h ∈ T, p<h ∧ h≤2*p ∧ t*#(Ů (λ i ↦ h+1 ∉ S i) univ) ≤ p := by
  let I := Ñ p (2*p)
  let U := (Ů (λ h ↦ h∈T) I)
  let y : #(Ů (λ h ↦ ¬h∈T) I) ≤ t := by
    refine (ň (Å ?_) e)
    intro x α
    let ⟨mem,n⟩ := Ŋ.1 α
    let ⟨u,l⟩ := ų.1 mem
    exact ŵ.2 ⟨Ű.2 ⟨by omega,by omega⟩,n⟩
  let c : p-t ≤ #U := by
    let eq := I.card_filter_add_card_filter_not (λ h ↦ h∈T)
    let v : #I=p := by rw [bD]; omega
    change #U+_=_ at eq
    omega
  let f (i : Fin r) : #(Ů (λ h ↦ h+1∉S i) U) ≤ t := by
    refine (qd (λ h : ℕ ↦ h+1) ?_ (λ _ _ _ _ eq ↦ k9 eq)).trans
      (Ú i)
    intro h s
    let ⟨mem,n⟩ := Ŋ.1 s
    let ⟨k,_⟩ := Ŋ.1 mem
    let ⟨u,l⟩ := ų.1 k
    change h+1 ∈ À 1 J \ S i
    exact ŵ.2 ⟨Ű.2 ⟨by omega,by omega⟩,n⟩
  let b (h : ℕ) := #(Ů (λ i ↦ h+1∉S i) univ)
  let j : ∑ h∈U, b h ≤ r*t := by
    calc
      (∑ h∈U, b h) = ∑ i, #(Ů (λ h ↦ h+1∉S i) U) := by
        simp [b,Finset.card_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _ : Fin r,t := Ŷ (λ i _ ↦ f i)
      _ = r*t := by simp
  by_contra! n
  let m (h) (s : h∈U) : p+1 ≤ t*b h := by grind
  let a := Ŷ m
  simp [bF,qE,eT,← ō] at a
  let o := È t j
  let q := Õ p c
  grind
lemma fs {n L U t s : ℕ} (η : 2≤ n) (p : L+6*t≤ U)
    (S : Fin n → Ψ ℕ) (Ú : ∀ i, #(À L U \ S i)≤ t)
    (b : Fin n → ℕ) (d : ∀ i,b i∈S i ∧ L≤ b i ∧ b i≤ L+t)
    (a : (∑ i,b i)+2*t ≤ s) (c : s ≤ n*(U-t)) :
    ∃ f : Fin n → ℕ, (∀ i,f i∈S i) ∧ ∑ i,f i=s := by
  let u := U-t
  have q : u+t=U := by omega
  have k (j : ℕ) : ∀ (S : Fin (j+2) → Ψ ℕ) (b : Fin (j+2) → ℕ) (s : ℕ),
      (∀ i, #(À L U \ S i)≤ t) → (∀ i,b i∈S i ∧ L≤ b i ∧ b i≤ L+t) →
      (∑ i,b i)+2*t ≤ s → s ≤ (j+2)*u →
      ∃ f : Fin (j+2) → ℕ, (∀ i,f i∈S i) ∧ ∑ i,f i=s := by
    induction j with
    | zero =>
      intro S b s h d lo m
      have ξ := (d 0).2.1
      have μ := (d 1).2.1
      rw [eK] at lo
      obtain ⟨x,r,y,δ,ζ⟩ := fr (s:=s) (S 0) (S 1) (h 0) (h 1) (by omega) (by omega)
      exact ⟨![x,y],by simpa [km] using ap r δ,
        by simpa [eK] using ζ⟩
    | succ j ih =>
      intro S b s h d a c
      let B := ∑ i : Fin (j+2),b i.succ
      have e := Ŷ (s:=univ) (λ (i : Fin (j+2)) _ ↦ (d i.succ).2.2)
      simp [bF,card_univ,eM,qE,eT] at e
      obtain ⟨m,β,w,α⟩ := cd (h 0) (b:=u) (by omega) (by omega)
      have ο := (d 0).2.1
      have g : B+2*t+m ≤ (j+2)*u+b 0 := by
        have z := È j (show L+t≤ u by omega)
        rw [bs] at e ⊢
        dsimp [u] at *
        omega
      have o : B+b 0+2*t≤ s := by
        rw [eL] at a
        omega
      have l : s≤(j+2)*u+u := by rwa [← ai]
      have ext : ∃ v∈S 0, B+2*t+v≤ s ∧ s≤(j+2)*u+v := by
        grind
      obtain ⟨v,κ,ν,ι⟩ := ext
      obtain ⟨f,γ,θ⟩ := ih (λ i↦S i.succ) (λ i↦b i.succ) (s-v) (λ i↦h i.succ)
        (λ i↦d i.succ) (by change B+2*t≤ s-v;omega) (by omega)
      exact ⟨Fin.cons v f,Fin.forall_fin_succ.2 ⟨by simpa,by simpa using γ⟩,by
        simp [eL,kp,kq,θ];omega⟩
  obtain ⟨j,ε⟩ := Nat.exists_eq_add_of_le η
  have eq : n=j+2 := by omega
  clear ε
  subst n
  exact k j S b s Ú d a c
open Finset Δ
def aD (A : Ψ ℕ) (a J u : ℕ) := Ů (λ h ↦ h*a+u ∈ A) (À 1 J)
open Finset Δ
lemma iD {r J t a k : ℕ} (E : 128≤ r) (ψ : r≤ J) (Y : 0<a)
    (G : r+40≤ k) (H : 8*(t+1)*k≤ r*J)
    (m : 8*t+8≤ J/8) (w : r*t*t ≤ (J/8-t)*(J/8))
    (A P : Ψ ℕ) (ω : è r A) (ι : ∀ u∈P, 0<u ∧ u<a)
    (Ú : ∀ u∈P, #(À 1 J \ aD A a J u) ≤ t)
    (u) (C : u∈P) (v : Fin r → ℕ) (ξ : ∀ i,v i∈P) :
    ¬ (∑ i,v i) ≡ k*u [MOD a] := by
  let Z : r≤ k := by omega
  intro κ
  let ⟨c,ο⟩ := Nat.modEq_iff_dvd.1 κ
  push_cast at ο
  let β := Ŷ (s:=univ) (f:=v) (g:=λ _ ↦ a-1) (λ i _ ↦ by
    have := (ι _ (ξ i)).2; omega)
  simp [bF,card_univ,eM,qE,eT] at β
  let γ : (∑ i,v i) < r*a := by
    let eq := Ø (λ z : ℕ ↦ r*z) (û (show 1≤ a by omega))
    nlinarith only [β,eq,E]
  let ε : -(r:ℤ) < c := by
    by_contra! h
    let δ := Ĉ h (cJ a)
    zify at γ
    nlinarith only [ο,δ,γ,cN (cJ k) (cJ u)]
  let η : c < (k:ℤ) := by
    by_contra! h
    let h := Ĉ h (cJ a)
    let ρ := eS (ι u C).2 (show 0<k by omega)
    zify at ρ
    let K : (0:ℤ) ≤ ∑ i,(v i:ℤ) := sum_nonneg (λ i _ ↦ cJ _)
    nlinarith only [ρ,h,ο,K]
  let V (i : Fin r) := aD A a J (v i)
  let b (h : ℕ) := #(Ů (λ i ↦ h+1∉V i) univ)
  let p := J/8
  let ν : 8*p≤ J ∧ J<8*p+8 := by omega
  change 8*t+8≤ p at m
  let μ : ∃ h∈aD A a J u,
      h+1+6*t≤ J ∧ r*(h+1)+t*b h+2*t+r ≤ k*h ∧ k*(h+1)≤ r*(J-t) := by
    by_cases y : k≤2*r
    · let ⟨h,δ,ζ,τ,q⟩ := fk (p:=p) _ V (by omega : 2*p+1≤ J)
        (by omega) w (Ú u C) (λ i ↦ Ú _ (ξ i))
      change t*b h ≤ p at q
      let o := Õ h G
      let d := Õ (h+1) y
      let e := È r (show 2*(h+1)≤ J-t by omega)
      exact ⟨h,δ,by omega,by nlinarith only [o,q,E,ψ,ν.2,m,ζ],
        by nlinarith only [d,e]⟩
    · let ⟨h,δ,ζ,τ⟩ := cd (Ú u C) (b:=2*t+3) (by omega) (by omega)
      let R : b h ≤ r := by
        simpa [b] using (card_filter_le (s:=(univ : Ψ (Fin r))) (λ i↦h+1∉V i))
      let o := Õ h (show 2*r≤ k by omega)
      let U := Õ t (show 2≤ r by omega)
      let d := È k (show 2*(h+1)≤8*(t+1) by omega)
      let e := È r (show J≤2*(J-t) by omega)
      exact ⟨h,δ,by omega,by nlinarith only [È t R,o,È r ζ,U,E],by nlinarith only [H,d,e]⟩
  let ⟨h,δ,χ,lo,M⟩ := μ
  let S (i : Fin r) := (Ů (λ j↦j∈V i) (À (h+1) J))
  let F (i) : #(À (h+1) J \ S i) ≤ t := by
    refine (ň (Å ?_) (Ú _ (ξ i)))
    intro z L
    let ⟨Q,no⟩ := ŵ.1 L
    let ⟨l,T⟩ := Ű.1 Q
    exact ŵ.2 ⟨Ű.2 ⟨by omega,T⟩,λ ve ↦ no (Ŋ.2 ⟨Q,ve⟩)⟩
  let n (i : Fin r) : ∃ z∈S i, h+1≤ z ∧ z≤ h+1+(if h+1∉V i then t else 0) := by
    by_cases θ : h+1∈V i
    · exact ⟨h+1,Ŋ.2 ⟨Ű.2 ⟨eN,by omega⟩,θ⟩,eN,by simp [θ]⟩
    · let ⟨z,L,x,α⟩ := cd (Ú _ (ξ i)) (b:=h+1) (by omega) (by omega)
      exact ⟨z,Ŋ.2 ⟨Ű.2 ⟨x,by omega⟩,L⟩,x,by simpa [θ] using α⟩
  choose z B x α using n
  let N : (∑ i,z i) ≤ r*(h+1)+t*b h := by
    simpa [b,kc,sum_ite,Ĕ] using (Ŷ (s:=univ) (λ i _↦α i))
  let σ : (((∑ i,z i)+2*t:ℕ):ℤ) ≤ ((k*h:ℕ):ℤ)+c := by omega
  let W : ((k*h:ℕ):ℤ)+c ≤ (r*(J-t):ℕ) := by grind
  let X := (((k*h:ℕ):ℤ)+c).toNat
  let υ : (X:ℤ)=((k*h:ℕ):ℤ)+c := Int.toNat_of_nonneg (le_trans (cJ _) σ)
  let ⟨f,O,hs⟩ := fs (s:=X) (by omega : 2≤ r) χ S F z
    (λ i ↦ ⟨B i,x i,by let ξ := α i; split at ξ <;> omega⟩) (by omega) (by omega)
  apply ω (h*a+u) (Ŋ.1 δ).2 (λ i ↦ f i*a+v i)
  · intro i
    exact (Ŋ.1 (Ŋ.1 (O i)).2).2
  · intro i
    let D := Õ a ((Ű.1 (Ŋ.1 (O i)).1).1)
    rw [bs,bA] at D
    have := (ι u C).2
    omega
  · refine ⟨k,?_⟩
    rw [kc,← sum_mul,hs]
    zify at υ ο ⊢
    push_cast at *
    nlinarith only [υ,ο]
open Finset
open scoped Pointwise
lemma bO {q k : ℕ} (a : k.Coprime q) :
    cy (λ x : Á q ↦ k • x) := by
  intro x y h
  simpa [qE] using ((ZMod.isUnit_iff_coprime k q).2 a).mul_right_inj.1
    (show (k : Á q)*x = k*y by simpa [qE] using h)
open Finset
open scoped Pointwise
lemma iL {r a : ℕ} (K : Ψ ℕ) (σ : 0 < a) (P : Ψ ℕ) (δ : ř P)
    (n : ∀ u ∈ P, ∀ j ∈ K, ∀ v : Fin r → ℕ,
      (∀ i,v i ∈ P) → ¬ (∑ i,v i) ≡ j*u [MOD a]) :
    ∃ q : ℕ, ∃ _hq : 0 < q, q ∣ a ∧
      let R := (ů (λ x : ℕ ↦ (x : Á q)) P)
      (r • R).å = {0} ∧
        ∀ x ∈ R, ∀ j ∈ K, j • x ∉ r • R := by
  let : NeZero a := ⟨σ.ne'⟩
  let B := P.image (λ x : ℕ ↦ (x : Á a))
  let S := r • B
  have μ : ř B := δ.image _
  have hS : ř S := μ.nsmul
  let H := AddAction.stabilizer (Á a) (S : Set (Á a))
  let Q := Á a ⧸ H
  let π := QuotientAddGroup.mk' H
  let g : Q := π 1
  let q := Nat.card Q
  let : Fintype Q := kx _
  have ι : 0 < q := by dsimp [q]; rw [cu]; exact kz
  let : NeZero q := ⟨ι.ne'⟩
  have c (x : Q) : x ∈ AddSubgroup.zmultiples g := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective H x
    apply AddSubgroup.mem_zmultiples_iff.2
    refine ⟨(z.val : ℤ),?_⟩
    rw [natCast_zsmul]
    change z.val • π 1 = π z
    rw [← map_nsmul]
    simp [qE]
  let e : Á q ≃+ Q := zmodAddEquivOfGenerator c rfl
  let p := e.symm.toAddMonoidHom.comp π
  have ξ : p 1 = 1 := zmodAddEquivOfGenerator_symm_apply_generator c rfl
  have ζ (x : ℕ) : p (x : Á a) = (x : Á q) := by
    calc
      p (x : Á a) = p (x • (1 : Á a)) := by simp [qE]
      _ = x • p 1 := map_nsmul _ _ _
      _ = x := by rw [ξ]; simp [qE]
  have α : Function.Surjective p := e.symm.surjective.comp (QuotientAddGroup.mk'_surjective H)
  have o (z : Á a) : z ∈ H ↔ z +ᵥ S = S := by
    change z ∈ AddAction.stabilizer (Á a) (S : Set (Á a)) ↔ _
    rw [AddAction.mem_stabilizer_iff,← eP,eQ]
  have s (z : Á a) : p z ∈ (ů p S) ↔ z ∈ S := by
    refine ⟨?_,qo _⟩
    intro θ
    obtain ⟨y,ε,η⟩ := ű.1 θ
    have J : π y = π z := e.symm.injective η
    have t : z-y ∈ H := QuotientAddGroup.eq_iff_sub_mem.1 J.symm
    have f := qu (a := z-y) ε
    rw [(o _).1 t] at f
    simpa [vadd_eq_add] using f
  let R := (ů (λ x : ℕ ↦ (x : Á q)) P)
  have d : (ů p S) = r • R := by
    have m : (ů p B) = R := by
      dsimp [B,R]
      rw [image_image]
      exact image_congr λ x _ ↦ ζ x
    exact (kw p B r).trans (Ø (r • ·) m)
  refine ⟨q,ι,?_,?_,?_⟩
  · apply (â _ _).1
    simp [← ζ a]
  · ext w
    change w ∈ (r • R).å ↔ _
    rw [← d,al,b7 (hS.image _)]
    constructor
    · obtain ⟨z,rfl⟩ := α w
      intro ρ
      have θ : z ∈ H := (o _).2 (by
        apply kt _ (by simp)
        intro v γ
        obtain ⟨y,ε,rfl⟩ := qq.1 γ
        apply (s _).1
        have h := qu (a:=p z) (qo p ε)
        rw [ρ] at h
        simpa [vadd_eq_add] using h)
      change e.symm (π z)=0
      rw [show π z =0 from ((QuotientAddGroup.eq_zero_iff z).2 θ),map_zero]
    · rintro rfl
      simp
  · intro x κ j ο l
    obtain ⟨u,ν,rfl⟩ := ű.1 κ
    change j • (u : Á q) ∈ r • R at l
    rw [← d,← ζ u,← map_nsmul,s] at l
    obtain ⟨v,γ⟩ := Finset.mem_nsmul.1 l
    have β (i : Fin r) : ∃ w ∈ P, (w : Á a)=(v i:Á a) := ű.1 (v i).2
    choose b T U using β
    apply n u ν j ο b T
    apply (Ò _ _ _).1
    rw [Nat.cast_sum,Nat.cast_mul]
    simpa [kv,U,qE] using γ
open Finset Δ
open scoped Pointwise
lemma il {q r T g : ℕ} [NeZero q] (K : 80 ≤ r) (ψ : 3 ≤ T) (η : T ≤ r)
    (D : r+40 ≤ g) (σ : g ≤ 2*r) (γ : g.Coprime q) (I : Ψ ℕ)
    (c : ∀ i ∈ I, 1 ≤ i ∧ i ≤ T ∧ i.Coprime q)
    (τ : ∀ i ∈ I, ∀ j ∈ I, i < j → i+40 ≤ j) (R : Ψ (Á q)) (A : ř R)
    (θ : (r • R).å={0})
    (t : ∀ x ∈ R, ∀ k ∈ À (r+40) (2*r*T), k • x ∉ r • R) :
    (2*r+#I)*#R ≤ 2*q := by
  let S := r • R
  have κ : r*#R ≤ #S+(r-1) := by
    have h := Finset.e7 (r:=r) (by omega) R A
    rwa [θ,bH,qD] at h
  have χ := È (2*r) ψ
  have β (U : Ψ (Á q)) (disj : É S U) : #S+#U ≤ q := by
    have h := (S∪U).card_le_univ
    rwa [Ó disj,aN] at h
  obtain ⟨x,ν⟩ := A
  have v : 2*r < addOrderOf x := by
    by_contra! small
    let d := addOrderOf x
    have F : 0 < d := addOrderOf_pos _
    let z := 39/d+1
    have ξ := ć 39 d
    rw [î d _] at ξ
    have C := á 39 F
    have b : 40 ≤ z*d ∧ z*d ≤ 39+d := by rw [bs,bA];omega
    have m := t x ν (r+z*d) (Ű.2 ⟨by omega,by change d ≤ 2*r at small; omega⟩)
    have v0 : (z*d) • x=0 := qL.1 (Į _ _)
    rw [add_nsmul,v0,add_zero] at m
    exact m (nsmul_mem_nsmul ν)
  let ε (j : ℕ) := (r+40+j) • x
  have s := β (ů ε (ś (2*r))) (Ë.2 (by
    intro z υ h
    obtain ⟨i,hi,rfl⟩ := ű.1 h
    have b := Ō.1 hi
    exact t x ν _ (Ű.2 ⟨by omega,by omega⟩) υ))
  have ζ : #(ů ε (ś (2*r)))=2*r := by
    rw [card_image_of_injOn,bG]
    intro i hi j hj ο
    have e := (nsmul_eq_nsmul_iff_modEq.1 ο).add_left_cancel' (r+40)
    simpa [Nat.ModEq,eJ ((Ō.1 hi).trans v),
      eJ ((Ō.1 hj).trans v)] using e
  rw [ζ] at s
  let f (p : ℕ × Á q) := g • (p.1 • p.2)
  have o (i j : ℕ) (a b : Á q) (hi : i ∈ I) (hj : j ∈ I) (ρ : i < j)
      (μ : a ∈ R) (δ : b ∈ R) (e : f (i,a)=f (j,b)) : False := by
    have eq : i • a=j • b := bO γ e
    have G := τ i hi j hj ρ
    have J := (c j hj).2.1.trans η
    have y : r+40 ≤ r-i+j ∧ r-i+j ≤ 2*r*T := by omega
    apply t b δ (r-i+j) (Ű.2 y)
    have h := ç (nsmul_mem_nsmul (n:=r-i) δ) (nsmul_mem_nsmul (n:=i) μ)
    rw [eq,← add_nsmul,← add_nsmul,û ((c i hi).2.1.trans η)] at h
    exact h
  have w : ă f (I ×ˢ R : Ψ (ℕ × Á q)) := by
    rintro ⟨i,a⟩ hi ⟨j,b⟩ hj e
    obtain ⟨ω,μ⟩ := c0.1 hi
    obtain ⟨B,δ⟩ := c0.1 hj
    rcases lt_trichotomy i j with ρ|rfl|ji
    · exact False.elim (o i j a b ω B ρ μ δ e)
    · exact Prod.ext rfl (bO (c i ω).2.2 (bO γ e))
    · exact False.elim (o j i b a B ω ji δ μ e.symm)
  have α := β (ů f (I ×ˢ R)) (Ë.2 (by
    intro z υ ο
    obtain ⟨⟨i,b⟩,hp,rfl⟩ := ű.1 ο
    obtain ⟨hi,δ⟩ := c0.1 hp
    obtain ⟨pos,E,_⟩ := c i hi
    have l := È g pos
    have ι := t b δ (g*i) (Ű.2 ⟨by omega,ak σ E⟩)
    rw [Ĕ g i,mul_nsmul] at ι
    exact ι υ))
  rw [card_image_of_injOn w,card_product] at α
  rw [bs]
  nlinarith only [κ,α,s,aL r 1]
lemma jT {a r T g : ℕ} (η : 0 < a) (ζ : 80 ≤ r) (β : 3 ≤ T) (w : T ≤ r)
    (s : r+40 ≤ g) (z : g ≤ 2*r) (o : g.Coprime a) (I)
    (b : ∀ i ∈ I, 1 ≤ i ∧ i ≤ T ∧ i.Coprime a)
    (α : ∀ i ∈ I, ∀ j ∈ I, i < j → i+40 ≤ j) (P : Ψ ℕ) (t : ∀ u ∈ P, u < a)
    (h : ∀ u ∈ P, ∀ k ∈ À (r+40) (2*r*T), ∀ v : Fin r→ℕ, (∀ i,v i ∈ P) →
      ¬ (∑ i,v i) ≡ k*u [MOD a]) : (2*r+#I)*#P ≤ 2*a := by
  by_cases y : ř P
  · let ⟨q,ε,f,n,γ⟩ := iL (À (r+40) (2*r*T)) η P y h
    let : NeZero q := ⟨ε.ne'⟩
    let R := (ů (λ x : ℕ ↦ (x : Á q)) P)
    let D := P.image (·%q)
    let δ : R.image eD=D := by
      rw [image_image]
      exact image_congr (λ x _ ↦ ZMod.val_natCast _ _)
    let m:= cE f
    let d := a0.dz q (a/q) 0 (í _) D 0 P (by
      intro x p
      simpa [Nat.zero_add,Nat.add_zero,m,aw,í,true_and] using t x p)
      (λ x p ↦ qo _ p)
    simp [min_eq_left (í _),Nat.add_zero,(δ ▸ eC _ (ZMod.val_injective q))] at d
    have B := È (2*r+#I) d
    have A := È (a/q) (il ζ β w s z (o.of_dvd_right f) I (λ i hi ↦ ⟨(b i hi).1,(b i hi).2.1,(b i hi).2.2.of_dvd_right f⟩) α R (y.image _) n γ)
    nlinarith only [B,A,m]
  · rw [Ķ.1 y]
    simp
open Finset Δ
def Ž (B : Ψ ℕ) (a J u : ℕ) := #(À 1 J \ aD B a J u)
def ť (B : Ψ ℕ) (a J h : ℕ) :=
  (Ů (λ u↦Ž B a J u≤ h) (ů (·%a) B))
def bK (a T L : ℕ) : Prop :=
  ∃ I : Ψ ℕ, (∀ i ∈ I, 1 ≤ i ∧ i ≤ T ∧ Ĝ i a) ∧
    (∀ i ∈ I, ∀ j ∈ I, i < j → i + 40 ≤ j) ∧ T ≤ L * #I
lemma ii {a J} (B)
    (c : ∀ b∈B, b/a∈À 1 J) :
    #B ≤ ∑ h∈ś J,#(ť B a J h) := by
  let R := (ů (·%a) B)
  let H := aD B a J
  let d (u : ℕ) : #(Ů (λ b↦b%a=u) B) ≤ #(H u) := by
    apply qd (λ b↦b/a)
    · intro x i
      let ⟨n,k⟩ := Ŋ.1 i
      exact Ŋ.2 ⟨c x n,by simpa [← k,Nat.div_add_mod'] using n⟩
    · intro x i y o m
      have z := (Ŋ.1 i).2
      have C := (Ŋ.1 o).2
      change x/a=y/a at m
      have A := dV x a
      have E := dV y a
      rw [m,z] at A
      rw [C] at E
      omega
  let l (u : ℕ) : #(H u) = ∑ h∈ś J,if Ž B a J u≤ h then 1 else 0 := by
    rw [← sum_filter]
    let f : (Ů (λ h↦Ž B a J u≤ h) (ś J)) = Đ (Ž B a J u) J := by
      ext h
      simp [and_comm]
    rw [f]
    let g : H u⊆À 1 J := Ä _ _
    let j := Å g
    simp [aS,Nat.add_sub_cancel] at j
    simp [Ž,ql g,H] at *
    omega
  rw [card_eq_sum_card_image (λ x↦x%a) B]
  calc _ ≤ ∑ u∈R, #(H u) := Ŷ (λ u _↦d u)
       _ = _ := by
         simp_rw [l]
         rw [cK]
         apply b2 rfl
         intro h _
         rw [← sum_filter]
         simp [ť,R]
lemma gs {r J a h T L g : ℕ} (ν : 128≤ r) (t : r≤ J) (ι : 0<a)
    (sq : r≤ T*T) (F : 4≤ T) (E : T≤ r) (b : 16*(h+1)*T≤ J)
    (z : r+40≤ g) (δ : g≤2*r) (y : g.Coprime a) (m : bK a T L)
    (B) (w : è r B) (γ : ∀ u∈(ů (·%a) B), 0<u ∧ u<a) :
    6*r*r*L*#(ť B a J h)+a*T ≤ 6*r*L*a := by
  let P := ť B a J h
  let l (u) (s : u∈P) := γ _ (Ŋ.1 s).1
  let ⟨I,c,ζ,μ⟩ := m
  have A := È (h+1) F
  have G := È h F
  let j : 8*h+8≤ J/8 := (aQ (by decide)).2 (by nlinarith only [b,A])
  let e : h*T ≤ J/8-h := by
    grind
  let f : r*h*h≤(J/8-h)*(J/8) := by
    have H := Õ (h*h) sq
    have M := ak e (ň e (aL _ _))
    nlinarith only [H,M]
  let ε := jT ι (by omega : 80≤ r) (by omega : 3≤ T) E z δ y
    I c ζ P (λ u s ↦ (l u s).2) (by
      intro u s k θ v κ
      exact iD ν t ι (Ű.1 θ).1 (by nlinarith only [(È (8*(h+1)) (Ű.1 θ).2),È r b])
        j f B P w l (λ _ hx↦(Ŋ.1 hx).2) u s v κ)
  let β : I ⊆ À 1 T := λ i hi ↦ Ű.2 ⟨(c i hi).1,(c i hi).2.1⟩
  let η : #I≤ r := (ň (Å β) (by simpa using E))
  let x : 6*r*r*#P+a*#I≤6*r*a := by
    by_cases q : a≤3*r*#P
    · let o := È (3*r) ε
      let p := Õ #I q
      nlinarith only [o,p]
    · let o := È (2*r) (le_of_lt (lt_of_not_ge q))
      let p := È a η
      nlinarith only [o,p,í (r*a)]
  have N := È L x
  have O := È a μ
  grind
open Finset Δ
def ao (a r U L : ℕ) : Prop :=
  (∃ g : ℕ, r+40 ≤ g ∧ g ≤ 2*r ∧ g.Coprime a) ∧
    ∀ T : ℕ, U ≤ T → T ≤ r → bK a T L
lemma gK {K s W} (f : ℕ → ℕ)
    (a : ∀ j<K, s*W  ≤  ∑ h∈Đ (s*2^j) (s*2^(j+1)),f h) :
    K*(s*W)  ≤  ∑ h∈Đ s (s*2^K), f h := by
  let b (k : ℕ) (hk : k ≤ K) : k*(s*W)  ≤  ∑ h∈Đ s (s*2^k),f h := by
    induction k with
    | zero => simp
    | succ k ih =>
      let p : s ≤ s*2^k := kD _ (aW (by decide) _)
      let q : s*2^k ≤ s*2^(k+1) := by rw [aX,← aT];omega
      rw [← Finset.sum_Ico_consecutive f p q, ai]
      exact ks (ih (by omega)) (a k (by omega))
  exact b K eN
lemma jA {r a d J U L K : ℕ} (Y : 128 ≤ r) (Q : 0<a) (σ : r ≤ J)
    (Α : 0<L) (ο : 3072*L ≤ K) (γ : 4 ≤ U) (ω : r ≤ U*U)
    (q : 128*(U*2^K) ≤ r) (ξ : ao a r U L)
    (O : r*r ≤ d) (ρ : d∣a) (B) (τ : è r B)
    (F : ∀ u∈(ů (·%a) B), 0<u ∧ u<a)
    (y : ∀ b∈B, b/a∈À 1 J) (κ : r*#(ů (·%d) B) ≤ d+r-2) :
    (r+2)*#B ≤ J*a := by
  let W := U*2^K
  let s := J/(64*W)
  let Β : 0<W := mul_pos (by omega) (aW (by decide) _)
  let i : 64*W*s ≤ J := cC _ _
  let μ : 1 ≤ s := (aQ (by positivity)).2 (by change 128*W ≤ r at q;omega)
  let δ : J ≤ 128*s*W := by
    let P := ć J (64*W)
    let V := á J (by positivity : 0<64*W)
    change J%(64*W)+(64*W)*s=J at P
    nlinarith only [P,V,È W μ]
  let e := a/d
  let ν : 0<d := (eH (by omega : 0<r) (by omega)).trans_le O
  let n (h : ℕ) := #(ť B a J h)
  let m := 6*r*L*(a+r*e)
  let g (h : ℕ) := m-6*r*r*L*n h
  let v (h) : 6*r*r*L*n h ≤ m := by
    let le := È r (card_filter_le (ů (·%a) B) (λ u↦Ž B a J u ≤ h))
    change 6*r*r*L*#(ť B a J h) ≤ 6*r*L*(a+r*(a/d))
    dsimp [ť]
    nlinarith only [(È (6*r*L) (ň le (OMA.Λ.az B Q ν ρ κ)))]
  let ⟨⟨k,R,X,ψ⟩,units⟩ := ξ
  let υ (j) (hj : j<K) :
      s*(a*W)  ≤  ∑ h∈Đ (s*2^j) (s*2^(j+1)),g h := by
    let T := U*2^(K-j)
    let z := s*2^j
    let eq : z*T=s*W := by
      rw [show s*2^j*(U*2^(K-j))=s*U*(2^j*2^(K-j)) by ring,← pow_add]
      rw [aP (by omega : j ≤ K)]
      ring
    let Z : U ≤ T := kD _ (aW (by decide) _)
    let Ζ : T ≤ W := È U (eU (by decide) (aL _ _))
    let f : T ≤ r := by change 128*W ≤ r at q;omega
    let α (h) (hit : h∈Đ (s*2^j) (s*2^(j+1))) : a*T ≤ g h := by
      let ι := (aw.1 hit).2
      rw [aX,← aT] at ι
      let D := Õ T (show h+1 ≤ 2*z by omega)
      let H := gs Y σ Q (ň ω (ak Z Z))
        (ň γ Z) f (by nlinarith only [D,eq,i] : 16*(h+1)*T ≤ J)
        R X ψ (units T Z f) B τ F
      let ext := È (6*r*L) (aR a (r*e))
      change 6*r*r*L*n h+a*T ≤ 6*r*L*a at H
      change a*T ≤ m-6*r*r*L*n h
      change 6*r*L*a ≤ m at ext
      omega
    let sum := Ŷ α
    let θ : #(Đ (s*2^j) (s*2^(j+1))) = z := by rw [Nat.card_Ico,aX,← aT];dsimp [z];omega
    simp [bF,θ,qE] at sum
    nlinarith only [sum,Ø (a*·) eq]
  let N : Đ s (s*2^K)⊆ś J := by
    intro h S
    have Δ : 2^K ≤ W := eV _ (by omega)
    have Ε := È s Δ
    apply Ō.2
    nlinarith only [((aw.1 S).2),Ε,i]
  let G := (ň (gK (W:=a*W) g υ) (qB N (λ _ _ _↦í _)))
  let η : (∑ h∈ś J,g h)+6*r*r*L*(∑ h∈ś J,n h)=J*m := by
    rw [ō,← kc]
    calc _ = ∑ _h∈ś J,m := b2 rfl (λ h _↦û (v h))
         _ = _ := by simp
  let l := È (6*r*r*L) (ii B y)
  change 6*r*r*L*#B  ≤  6*r*r*L*(∑ h∈ś J,n h) at l
  let ε := ak ο (È a δ)
  let ζ : 3072*L*(a*J)  ≤  128*(K*(s*(a*W))) := by grind
  let β : 6*r*r*L*#B + 24*L*(J*a)  ≤  J*m := by grind
  let t : e*d=a := cE ρ
  dsimp [m] at β
  let E : 6*L*(r*r*#B+3*(J*a)) ≤ 6*L*(r*(J*a)) := by nlinarith only [β,(È (J*6*L) ((È e O).trans t.le))]
  let w := qy E (by positivity)
  have Γ := È (r+2) w
  let A : 0 ≤ r*J*a := í _
  let χ : (r*r)*((r+2)*#B) ≤ (r*r)*(J*a) := by
    nlinarith only [Γ,A,í (J*a)]
  exact qy χ (by positivity)
end Θ
end
section
namespace a0
open Finset
lemma fW {r} (n : 3 ≤ r) : ∃ K : ℕ, ∀ (m : ℕ) (A : Ψ ℕ),
    A ⊆ À 1 ((r+1)*m) → m+K < #A →
    m < 2*#(Ñ (r*m) ((r+1)*m) ∩ A) →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i := by
  let ⟨K, d⟩ := d1 r n
  refine ⟨K, ?_⟩
  intro m A j c e
  by_contra absent
  let f : Δ.è r A := by
    intro a o b k h l
    exact absent ⟨a, o, b, λ i ↦ ⟨k i, h i⟩, l⟩
  let g := Õ #(Ñ (r*m) ((r+1)*m) ∩ A)
    (show 4 ≤ r+1 by omega)
  grind
end a0
end
section
namespace Θ
open Finset Δ
lemma fM {r U L K E : ℕ} (σ : 128 ≤ r) (Δ : 0<L) (μ : 3072*L  ≤  K)
    (Γ : 4 ≤ U) (sq : r ≤ U*U) (δ : 128*(U*2^K) ≤ r)
    (P : ∀ (N) (B : Ψ ℕ), B⊆À 1 N →
      (∀ a∈B, ¬ao a r U L) → r^10*#B  ≤  N+E) :
    ∃ C : ℝ, ∀ (N : ℕ) (A : Ψ ℕ), A⊆À 1 N → è r A →
      (#A : ℝ)  ≤  (N : ℝ)/((r : ℝ)+1)+C := by
  classical
  let T := 24*r*r
  let H := T*(r+1)+1
  have S : 0<H := by omega
  have γ : (r+1)*H ≤ r^10 := by
    have Z : T  ≤  r^3 := by
      have h := Õ (r*r) (show 24 ≤ r by omega)
      dsimp [T]
      nlinarith only [h]
    have Q : r+1  ≤  2*r := by omega
    have Α : H  ≤  3*r^4 := by
      have p : 1 ≤ r^4 := aW (by omega : 0<r) 4
      dsimp [H]
      nlinarith only [ak Z Q,p]
    have τ : 6 ≤ r^5 := by
      have θ := kF (show 2 ≤ r by omega) 5
      norm_num at θ
      omega
    nlinarith only [ak Q Α,(Õ (r^5) τ)]
  obtain ⟨c,ι⟩ := OMA.a1.gb r (by omega)
  obtain ⟨e,β⟩ := a0.fW (r:=r) (by omega)
  let D := c+H*(r*r+1)+E+e
  have w (m : ℕ) (A : Ψ ℕ) (k : A⊆À 1 ((r+1)*m))
      (o : è r A) : #A ≤ m+D := by
    by_cases y : 2*#(Ñ (r*m) ((r+1)*m) ∩ A)  ≤  m
    · let N := (r+1)*m
      let G := (Ů (λ a ↦ ao a r U L) A)
      let B := (Ů (λ a ↦ ¬ao a r U L) A)
      have l : G⊆A := Ä _ _
      have η : B⊆A := Ä _ _
      have pos (x) (f : x∈G) := (Ű.1 (k (l f))).1
      have ρ : è r G := λ x f b hb ↦ o _ (l f) b (λ i ↦ l (hb i))
      have Y := OMA.Ξ.ż (r:=r) (L:=r*r) (t:=H)
        (N:=T*N) (K:=c) G pos (OMA.Λ.Š (by omega) ρ pos) (by
          intro a ε d M ω κ
          let F := (Ů (a<·) G)
          have ζ : F⊆G := Ä _ _
          have V : F⊆A := ň ζ l
          have W : è r F := λ x f b hb ↦ ρ _ (ζ f) b (λ i ↦ ζ (hb i))
          have g (x) (f : x∈F) := (Ŋ.1 f).2
          have v (x) (f : x∈F) : x ≤ N := (Ű.1 (k (V f))).2
          have ο := pos a ε
          by_cases z : N ≤ r*a
          · exact ι m F (λ x f ↦ ⟨pos _ (ζ f),
                (ň z (È r (g x f).le)),v x f⟩) W
                (ň (È 2 (Å (inter_subset_inter (Subset.rfl) V))) y)
          · have ψ (u) (hu : u∈(ů (·%a) F)) : 0<u ∧ u<a := by
              obtain ⟨x,f,rfl⟩ := ű.1 hu
              refine ⟨ag ?_,á _ ο⟩
              intro eq
              apply ρ a ε (λ _ ↦ x) (λ _ ↦ ζ f) (λ _ ↦ g x f)
              have O := qe eq
              simpa using O.trans (Į x r)
            have ν := jA σ ο ((aQ ο).2 (by omega : r*a ≤ N))
              Δ μ Γ sq δ (Ŋ.1 ε).2 M.le ω F W ψ (λ x f ↦
                Ű.2 ⟨ah (g x f).le ο,cA (v x f)⟩) κ
            have υ : (r+2)*#F  ≤  N := (ň ν (ar N a))
            have χ : H  ≤  T*(r+2) := by
              dsimp [H,T]
              nlinarith [eH (show 0<r by omega) (show 0<r by omega)]
            have Β : H*#F ≤ T*N := calc
              _ ≤ (T*(r+2))*#F := Õ #F χ
              _ = T*((r+2)*#F) := aT ..
              _ ≤ T*N := È T υ
            exact (ň Β (aR _ _)))
      have ξ := (ň (Õ #B γ) (P N B (ň η k) (λ a ε ↦ (Ŋ.1 ε).2)))
      have J : H*#B ≤ m+E := by
        apply qy _ (show 0<r+1 by omega)
        rw [Ĥ,← aT]
        have q := eV E (show 0<r+1 by omega)
        dsimp [N] at ξ
        omega
      have j : #G+#B=#A := A.card_filter_add_card_filter_not _
      have X : H*#A ≤ H*m+(c+H*(r*r+1)+E) := by
        rw [← j,Ĥ]
        have id : T*N+m=H*m := by ring
        omega
      apply qy _ S
      have lift := eV D S
      rw [Ĥ]
      dsimp [D] at lift ⊢
      omega
    · by_contra! fail
      obtain ⟨a,ε,b,R,O⟩ := β m A k (show m+e<#A by dsimp [D] at fail; omega)
        (by omega)
      exact o a ε b (λ i ↦ (R i).1) (λ i ↦ (R i).2) O
  refine ⟨(D:ℝ)+1,?_⟩
  intro N A k o
  let m := N/(r+1)+1
  have q : N ≤ (r+1)*m := by
    have Ζ := ć N (r+1)
    have Ε := á N (show 0<r+1 by omega)
    rw [Ĥ,qD]
    omega
  have a := w m A (λ x f ↦ Ű.2 ⟨(Ű.1 (k f)).1,(Ű.1 (k f)).2.trans q⟩) o
  have le : (#A:ℝ) ≤ (N/(r+1):ℕ)+1+(D:ℝ) := by exact_mod_cast a
  have M := kG (m:=N) (n:=r+1) (α:=ℝ)
  push_cast at M
  linarith
end Θ
end
section
namespace Φ
open Finset
lemma cr {T : Ψ ℕ} (c : ∀ p∈T, p.Prime) (a : ℕ) :
    (∏ p∈T,p) ∣ a ↔ ∀ p∈T,p∣a := by
  constructor
  · intro h p b
    exact (dvd_prod_of_mem (λ q : ℕ ↦ q) b).trans h
  · exact prod_primes_dvd _ (λ p b ↦ (c p b).prime)
lemma jW {T : Ψ ℕ} (f : ∀ p∈T, p.Prime) (a : ℕ) (B : ℝ) :
    (∏ p∈T, if p∣a then B else 0) = if (∏ p∈T,p)∣a then B^#T else 0 := by
  split_ifs with d
  · let c := (cr f a).1 d
    simpa [c] using (show (∏ p∈T, if p∣a then B else 0) = ∏ _∈T,B by
      apply prod_congr rfl
      intro p e
      rw [bJ (c p e)])
  · let b : ¬∀ p∈T,p∣a := λ h ↦ d ((cr f a).2 h)
    push Not at b
    let ⟨p,e,hp'⟩ := b
    exact prod_eq_zero e (aZ hp')
lemma cZ {P : Ψ ℕ} (b : ∀ p∈P,p.Prime) (a : ℕ) (B : ℝ) :
    (1+B)^(#(Ů (·∣a) P)) =
      ∑ T∈P.powerset, (if (∏ p∈T,p)∣a then B^#T else 0) := by
  calc (1+B)^(#(Ů (·∣a) P)) = ∏ p∈P,(1 + if p∣a then B else 0) := by
        rw [← kH]
        rw [Finset.prod_filter]
        apply prod_congr rfl
        intro p _
        split_ifs <;> simp_all
      _ = ∑ T∈P.powerset, (if (∏ p∈T,p)∣a then B^#T else 0) := by
        rw [Finset.prod_one_add]
        exact b2 rfl λ T hT ↦ jW (λ p hp ↦ b p (mem_powerset.1 hT hp)) a B
lemma fz {P : Ψ ℕ} (e : ∀ p∈P, p.Prime)
    (N : ℕ) (B : ℝ) (f : 0≤ B) :
    (∑ a∈Ñ 0 N,(1+B)^(#(Ů (·∣a) P))) ≤ N*∏ p∈P,(1+B/p) := by
  simp_rw [cZ e]
  rw [cK,prod_one_add,ō]
  apply Ŷ
  intro T g
  let d := ∏ p∈T,p
  let eq : (∑ a∈Ñ 0 N, if d∣a then B^#T else 0) = (N/d:ℕ)*B^#T := by
    rw [← sum_filter]
    simp [cF N d]
  let b : (∏ p∈T, B/(p:ℝ)) = B^#T/(d:ℝ) := by
    simp [d,kI]
  rw [eq,b]
  let h := cL (kG (m:=N) (n:=d) (α:=ℝ)) (pow_nonneg f #T)
  grind
lemma iW {d : ℕ} (f : 0<d) (v L : ℕ) :
    |(#(Ů (d∣·) (Ñ v (v+L))) : ℝ) - (L:ℝ)/d| ≤ 1 := by
  let F (s : Ψ ℕ) := (Ů (d∣·) s)
  let g : É (F (Ñ 0 v)) (F (Ñ v (v+L))) :=
    (Ioc_disjoint_Ioc_of_le eN).mono (Ä _ _) (Ä _ _)
  let eq : F (Ñ 0 v) ∪ F (Ñ v (v+L)) = F (Ñ 0 (v+L)) := by grind
  let a := Ó g
  dsimp [F] at eq a
  rw [eq,cF,cF] at a
  let b := #(Ů (d∣·) (Ñ v (v+L)))
  have m₁ := ć v d
  have m₂ := ć (v+L) d
  have r₁ := á v f
  have r₂ := á (v+L) f
  let h : (v+L)%d+d*b=L+v%d := by grind
  let c : (((v+L)%d:ℕ):ℝ)+(d:ℝ)*(b:ℝ) = (L:ℝ)+((v%d:ℕ):ℝ) := by exact_mod_cast h
  let e : 0<(d:ℝ) := by exact_mod_cast f
  let i : ((v%d:ℕ):ℝ)<d := by gcongr
  let j : (((v+L)%d:ℕ):ℝ)<d := by gcongr
  rw [← mul_le_mul_iff_of_pos_right e,← abs_of_pos e,← abs_mul]
  rw [abs_of_pos e, sub_mul, div_mul_cancel₀ _ e.ne']
  apply abs_le.2
  constructor <;> linarith [show (0:ℝ)≤((v%d:ℕ):ℝ) by positivity,
    show (0:ℝ)≤(((v+L)%d:ℕ):ℝ) by positivity]
lemma iu {P : Ψ ℕ} (i : ∀ p∈P,p.Prime) (v L : ℕ) :
    |(#(Ů (λ a => ∀ p∈P, ¬p∣a) (Ñ v (v+L))) : ℝ) -
      (L:ℝ)*∏ p∈P, (1-1/(p:ℝ))| ≤ 2^#P := by
  let I := Ñ v (v+L)
  let c (T : Ψ ℕ) := #(Ů ((T.prod id)∣·) I)
  let d (T : Ψ ℕ) := T.prod id
  let j : (#(Ů (λ a ↦ ∀ p∈P, ¬p∣a) I) : ℝ) =
      ∑ T∈P.powerset, (-1:ℝ)^#T*(c T:ℝ) := by
    let g (a : ℕ) : (if ∀ p∈P, ¬p∣a then (1:ℝ) else 0) =
        (1+(-1:ℝ))^(#(Ů (·∣a) P)) := by
      by_cases b : ∀ p∈P, ¬p∣a <;> simp_all
    calc (#(Ů (λ a ↦ ∀ p∈P, ¬p∣a) I) : ℝ) =
        ∑ a∈I, (if ∀ p∈P, ¬p∣a then (1:ℝ) else 0) := by rw [← sum_filter]; simp
      _ = ∑ a∈I, ∑ T∈P.powerset, (if d T∣a then (-1:ℝ)^#T else 0) := by
        apply b2 rfl
        intro a _
        exact (g a).trans (cZ i a (-1))
      _ = _ := by
        rw [cK]
        apply b2 rfl
        intro T _
        rw [← sum_filter]
        simp [c,d,î]
  let e : (L:ℝ)*∏ p∈P,(1-1/(p:ℝ)) =
      ∑ T∈P.powerset, (-1:ℝ)^#T*((L:ℝ)/(d T:ℝ)) := by
    simp_rw [sub_eq_add_neg,← neg_div]
    rw [prod_one_add,ō]
    apply b2 rfl
    intro T _
    simp [d,kI]
    ring
  rw [j,e,← sum_sub_distrib]
  calc _ ≤ ∑ T∈P.powerset, |(-1:ℝ)^#T*(c T:ℝ)-(-1:ℝ)^#T*((L:ℝ)/(d T:ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T∈P.powerset, (1:ℝ) := by
      apply Ŷ
      intro T k
      rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,cO]
      apply iW
      apply prod_pos
      exact λ p h ↦ (i p (mem_powerset.1 k h)).pos
    _ = _ := by simp
open Finset
open Real
lemma iZ {P : Ψ ℕ} {X : ℕ} (u : 2 ≤ X)
    (f : ∀ p∈P, p.Prime) (j : ∀ p∈P, p ≤ X) :
    (∑ p∈P, þ p / p) ≤ 2*þ X := by
  let I := Ñ 0 X
  have q {n : ℕ} (hn : n∈I) : (∑ p∈P, if p∣n then þ p else 0) ≤ þ X := by
    let F := (Ů (·∣n) P)
    let l : F.prod id ∣ n := (cr (T:=F)
      (λ p hp ↦ f p (Ŋ.1 hp).1) _).2 (λ _ hp ↦ (Ŋ.1 hp).2)
    let g : 0 < F.prod id := prod_pos λ p hp ↦ (f p (Ŋ.1 hp).1).pos
    rw [← sum_filter]
    rw [← log_prod (λ p hp ↦ Nat.cast_ne_zero.2 (f p (Ŋ.1 hp).1).ne_zero),
      ← kK]
    apply aV
    · positivity
    · exact_mod_cast (ň (qc ((ų.1 hn).1) l) ((ų.1 hn).2))
  let b := Ŷ (λ n hn ↦ q hn)
  rw [cK] at b
  let d (p : ℕ) : (∑ n∈I, if p∣n then þ (p:ℝ) else 0) =
      (X/p:ℕ)*þ (p:ℝ) := by
    rw [← sum_filter]
    simp [I,cF]
  simp_rw [d] at b
  simp [I] at b
  let c (p : ℕ) (hp : p∈P) :
      (X:ℝ)*(þ p / p) ≤ 2*((X/p:ℕ)*þ (p:ℝ)) := by
    let o := (f p hp).pos
    let i : 1 ≤ X / p := (Nat.one_le_div_iff o).2 (j p hp)
    let r := á X o
    let e := ć X p
    let s : X ≤ 2*(X/p)*p := by nlinarith [Õ p i]
    let t : (X:ℝ)/(p:ℝ) ≤ 2*(X/p:ℕ) := (div_le_iff₀ (by exact_mod_cast o)).2 (by exact_mod_cast s)
    let h := cL t (log_nonneg (x:=(p:ℝ)) (by exact_mod_cast (f p hp).one_le))
    linarith only [show (X:ℝ)*(þ p/p)=(X/p)*þ (p:ℝ) by ring, h]
  let h := Ŷ c
  rw [← ō,← ō] at h
  apply (le_of_mul_le_mul_left (a:=(X:ℝ)) _ (by exact_mod_cast (show 0<X by omega)))
  nlinarith
lemma gv {P : Ψ ℕ} (c : ∀ p∈P,p.Prime) :
    (∑ T∈P.powerset,(∏ p∈T,(p:ℝ)⁻¹)*(∑ p∈T,þ (p:ℝ))) ≤
      (∏ p∈P,(1+(p:ℝ)⁻¹))*(∑ p∈P,þ (p:ℝ)/p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    let a := ih (λ q hq ↦ c q (mem_insert_of_mem hq))
    let V := ∑ T∈P.powerset, (∏ q∈T,(q:ℝ)⁻¹)*(∑ q∈T,þ (q:ℝ))
    let M := ∏ q∈P, (1+(q:ℝ)⁻¹)
    let i : 0 ≤ þ (p:ℝ) := log_nonneg (by exact_mod_cast (c p (mem_insert_self p P)).one_le)
    let e : ∑ T∈P.powerset, (∏ q∈insert p T,(q:ℝ)⁻¹)*(∑ q∈insert p T,þ (q:ℝ)) =
        (p:ℝ)⁻¹*V+((p:ℝ)⁻¹*þ (p:ℝ))*M := by
      dsimp [V,M]
      rw [prod_one_add, ō, ō,← kc]
      apply b2 rfl
      intro T g
      let b : p∉T := λ h ↦ hp (mem_powerset.1 g h)
      rw [prod_insert b,sum_insert b]
      ring
    rw [sum_powerset_insert hp,e,prod_insert hp,sum_insert hp]
    rw [div_eq_mul_inv]
    let f : 0 ≤ (p:ℝ)⁻¹ := by positivity
    let k : 0 ≤ (p:ℝ)⁻¹*((p:ℝ)⁻¹*þ p*M) := by positivity
    nlinarith [Ĉ a f]
lemma e3 {P : Ψ ℕ} {X} (o : 2≤ X)
    (h : ∀ p∈P,p.Prime) (k : ∀ p∈P,p≤ X) :
    (∏ p∈P,(1+(p:ℝ)⁻¹)) ≤ 2*(1 + 4*þ X) := by
  let d (T : Ψ ℕ) := T.prod id
  let w (T : Ψ ℕ) : ℝ := (d T:ℝ)⁻¹
  let M := ∏ p∈P,(1+(p:ℝ)⁻¹)
  let H := P.powerset.filter (λ T ↦ d T ≤ X^4)
  have C {T} (b : T∈P.powerset) : 0<d T :=
    prod_pos λ p hp ↦ (h p (mem_powerset.1 b hp)).pos
  let m (T : Ψ ℕ) : w T = ∏ p∈T,(p:ℝ)⁻¹ := by
    simp [w,d]
  have D {T} (b : T∈P.powerset) : þ (d T:ℝ) = ∑ p∈T,þ (p:ℝ) := by
    simp [d,id_eq,kK]
    exact log_prod λ p hp ↦ Nat.cast_ne_zero.2 (h p (mem_powerset.1 b hp)).ne_zero
  let f : (∑ T∈P.powerset,w T) = M := by simp_rw [m]; exact (prod_one_add _).symm
  let s : (∑ T∈P.powerset, w T*þ (d T:ℝ)) ≤ M*(2*þ X) := by
    calc _ = ∑ T∈P.powerset,(∏ p∈T,(p:ℝ)⁻¹)*(∑ p∈T,þ (p:ℝ)) :=
          b2 rfl λ T b ↦ by rw [m,D b]
      _ ≤ M*(∑ p∈P,þ (p:ℝ)/p) := gv h
      _ ≤ _ := Ĉ (iZ o h k) (prod_nonneg λ _ _ ↦ by positivity)
  let l : ă d (H : Set (Ψ ℕ)) := by
    intro S hS T b eq
    have A {U} (hU : U∈H) : (d U).primeFactors=U := Nat.primeFactors_prod
      λ p hp ↦ h p (mem_powerset.1 (Ŋ.1 hU).1 hp)
    exact (A hS).symm.trans ((Ø Nat.primeFactors eq).trans (A b))
  let e : (∑ T∈H, w T) ≤ 1+4*þ X := by
    calc _ = ∑ n∈ů d H,(n:ℝ)⁻¹ := (sum_image l).symm
      _ ≤ ∑ n∈À 1 (X^4),(n:ℝ)⁻¹ := by
        apply qB
        · grind
        · simp
      _ = (harmonic (X^4):ℝ) := by simp [harmonic_eq_sum_Icc]
      _ ≤ 1+þ ((X^4:ℕ):ℝ) := harmonic_le_one_add_log _
      _ = _ := by simp
  let t : 0<þ (X:ℝ) := log_pos (by exact_mod_cast (show 1<X by omega))
  have B {T} (b : T∈P.powerset) : (4*þ (X:ℝ))*w T ≤
      (if d T ≤ X^4 then (4*þ (X:ℝ))*w T else 0)+w T*þ (d T:ℝ) := by
    let j : 0≤ w T := by positivity
    by_cases lt : d T ≤ X^4
    · rw [bJ lt]
      let g := log_nonneg (x:=(d T:ℝ)) (by exact_mod_cast C b)
      exact le_add_of_nonneg_right (cN j g)
    · rw [aZ lt,aY,î]
      apply Ĉ _ j
      let i := aV (x:=((X^4:ℕ):ℝ)) (y:=(d T:ℝ))
        (by positivity) (by exact_mod_cast (le_of_not_ge lt))
      simpa using i
  let c := Ŷ (λ T ht ↦ B ht)
  rw [← ō,f,kc,← sum_filter,← ō] at c
  apply (le_of_mul_le_mul_left (a:=2*þ (X:ℝ)) _ (by positivity))
  nlinarith
lemma gx (X : ℕ) :
    (∏ n∈À 2 (X+1), (n:ℝ)^2/((n:ℝ)^2-1)) = 2*((X:ℝ)+1)/((X:ℝ)+2) := by
  induction X with
  | zero => norm_num
  | succ X ih =>
    rw [prod_Icc_succ_top (by omega),ih]
    push_cast
    let b : 0 ≤ (X:ℝ) := by positivity
    let a : ((X:ℝ)+1+1)^2-1≠0 := by nlinarith
    field_simp [a]
    ring
lemma iM {P : Ψ ℕ} {X : ℕ} (g : 2≤ X)
    (d : ∀ p∈P,p.Prime) (c : ∀ p∈P,p≤ X) :
    (∏ p∈P,(1-(p:ℝ)⁻¹)⁻¹) ≤ 4*(1+4*þ X) := by
  let f (p : ℕ) : ℝ := (p:ℝ)^2/((p:ℝ)^2-1)
  have fbig {p : ℕ} (h : 2≤ p) : 1≤ f p := by
    let a : (2:ℝ)≤(p:ℝ) := by exact_mod_cast h
    apply (le_div_iff₀ (by nlinarith : 0<(p:ℝ)^2-1)).2
    linarith
  let e : (∏ p∈P, f p) ≤ 2 := by
    calc _ ≤ ∏ p∈À 2 (X+1), f p := by
          apply prod_le_prod_of_subset_of_one_le
          · exact λ p a ↦ Ű.2 ⟨(d p a).two_le,(ň (c p a) (by omega))⟩
          · exact λ p a ↦ (fbig (d p a).two_le).trans' zero_le_one
          · grind
      _ = _ := gx X
      _ ≤ _ := by apply (div_le_iff₀ (by positivity)).2; linarith
  let b : (∏ p∈P,(1-(p:ℝ)⁻¹)⁻¹) = (∏ p∈P,(1+(p:ℝ)⁻¹))*(∏ p∈P,f p) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p a
    let j : 2≤(p:ℝ) := by exact_mod_cast (d p a).two_le
    let i : (p:ℝ)≠0 := by linarith
    let l : (p:ℝ)-1≠0 := by linarith
    let k : (p:ℝ)^2-1≠0 := by nlinarith
    dsimp [f]
    field_simp
    ring
  rw [b]
  let H := mul_le_mul (e3 g d c) e
    (prod_nonneg (λ p a ↦ (fbig (d p a).two_le).trans' zero_le_one))
    (by have := log_nonneg (x:=(X:ℝ)) (by exact_mod_cast (show 1≤ X by omega)); positivity)
  linarith
lemma fF {P : Ψ ℕ} {X : ℕ} (e : 2≤ X)
    (d : ∀ p∈P,p.Prime) (b : ∀ p∈P,p≤ X) (B N : ℕ) (u : ℝ) :
    ((Ů (λ a ↦ u ≤ (1+(B:ℝ))^((Ů (·∣a) P).card)) (Ñ 0 N)).card:ℝ)*u ≤
      N*(2*(1+4*þ X))^B := by
  let I := Ñ 0 N
  let w (a : ℕ) := (1+(B:ℝ))^(#(Ů (·∣a) P))
  let F := (Ů (λ a ↦ u ≤ w a) I)
  let g : (∑ _a∈F,u) ≤ ∑ a∈F,w a := Ŷ (λ _ ha ↦ (Ŋ.1 ha).2)
  let c := qB (Ä (λ a ↦ u≤ w a) I)
    (f:=w) (by intro a _ _; positivity)
  let h : (∏ p∈P,(1+(B:ℝ)/p)) ≤ (∏ p∈P, (1+(p:ℝ)⁻¹))^B := by
    rw [← prod_pow]
    apply prod_le_prod (λ _ _ ↦ by positivity)
    intro p i
    rw [div_eq_mul_inv]
    apply one_add_mul_le_pow
    have : (0:ℝ)≤(p:ℝ)⁻¹ := by positivity
    linarith
  simpa [bF,qE] using g.trans (c.trans ((fz d N B
    (by positivity)).trans (Ĉ (h.trans (pow_le_pow_left₀
    (prod_nonneg (λ _ _ ↦ by positivity)) (e3 e d b) B)) (by positivity))))
open Finset Real
noncomputable def Ć (k : ℕ) : ℝ := 8*(1+4*þ (2*(k:ℝ)+2))
lemma em (k : ℕ) : 0<Ć k := by
  have : 0≤ þ (2*(k:ℝ)+2) := log_nonneg (by linarith [cG (α:=ℝ) k])
  dsimp [Ć]; positivity
lemma g6 {P : Ψ ℕ} (r : ∀p∈P,p.Prime) :
    1 ≤ Ć #P*(∏ p∈P,(1-(p:ℝ)⁻¹)) := by
  let X := 2*#P+2
  let S := (Ů (·≤ X) P)
  let Q := P \ S
  let C := 4*(1+4*þ (X:ℝ))
  let f (p : ℕ) : ℝ := 1-(p:ℝ)⁻¹
  let q : 2≤ X := by omega
  have pos {p} (g : p∈P) : 0<f p := by
    let h : 1<(p:ℝ) := by exact_mod_cast (r p g).one_lt
    exact sub_pos.2 ((inv_lt_one₀ (by linarith)).2 h)
  let d : S⊆P := Ä _ _
  let c := iM q (λ p g ↦ r p (d g))
    (λ p g ↦ (Ŋ.1 g).2)
  rw [prod_inv_distrib] at c
  let l : 0 < ∏ p∈S, f p := prod_pos λ _ g ↦ pos (d g)
  let m : 1 ≤ C*∏ p∈S,f p := by
    rw [← div_le_iff₀ l,one_div]; exact c
  let n : 0<(X:ℝ) := by grind
  let α : 2≤(X:ℝ) := by exact_mod_cast q
  let t : 0≤1-(X:ℝ)⁻¹ := sub_nonneg.2 ((inv_le_one₀ n).2 (by linarith))
  let e : (1-(X:ℝ)⁻¹)^#Q ≤ ∏ p∈Q, f p := by
    rw [← kH (s:=Q)]
    apply prod_le_prod (λ _ _ ↦ t)
    intro p g
    let h := ŵ.1 g
    let w : X < p := by
      by_contra! fail
      exact h.2 (Ŋ.2 ⟨h.1,fail⟩)
    let o : (X:ℝ)≤(p:ℝ) := by exact_mod_cast w.le
    linarith [inv_anti₀ n o]
  let b := one_add_mul_le_pow (a:= -(X:ℝ)⁻¹) (by linarith) #Q
  rw [← sub_eq_add_neg] at b
  let card : #Q ≤ #P := Å sdiff_subset
  let k : (#Q:ℝ) / (X:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ n).2
    let y : (X:ℝ)=2*(#P:ℝ)+2 := by simp [X]
    let z : (#Q:ℝ)≤(#P:ℝ) := by exact_mod_cast card
    linarith
  let i : 1/2 ≤ ∏ p∈Q, f p := by grind
  let u : Ć #P = 2*C := by simp [Ć,C,X]; ring
  let v : 0≤ C := by positivity
  rw [u, ← prod_sdiff d]
  let j := Ĉ i (cN v l.le)
  nlinarith
def Ę (X a : ℕ) : Ψ ℕ :=
  (Ů (·∣a) ((ś (X+1)).filter qJ))
def ľ (a v L : ℕ) : Ψ ℕ := (Ů (·.Coprime a) (Ñ v (v+L)))
lemma j6 (a X v L : ℕ) (d : v+L≤ X) :
    |(#(ľ a v L):ℝ)-(L:ℝ)*(∏ p∈Ę X a,(1-(p:ℝ)⁻¹))| ≤
      (2:ℝ)^#(Ę X a) := by
  let P := Ę X a
  have B {p} (h : p∈P) := Ŋ.1 (Ŋ.1 h).1
  let c : ∀p∈P,p.Prime := λ _ h ↦ (B h).2
  let eq : ľ a v L = (Ů (λ n↦∀p∈P,¬p∣n) (Ñ v (v+L))) := by
    apply filter_congr
    intro n b
    rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
    push Not
    constructor
    · rintro ⟨p,C,k,A⟩
      let e := (ň (qc (by have := (ų.1 b).1; omega) k) ((ų.1 b).2.trans d))
      exact ⟨p,Ŋ.2 ⟨Ŋ.2 ⟨Ō.2 (by omega),C⟩,A⟩,k⟩
    · rintro ⟨p,z,k⟩
      exact ⟨p,c p z,k,(Ŋ.1 z).2⟩
  simpa [eq,one_div] using iu c v L
lemma gq (a X v L : ℕ) (e : v+L≤ X)
    (b : 2*(Ć #(Ę X a))*2^#(Ę X a) ≤ (L:ℝ)) :
    (L:ℝ) ≤ 2*Ć #(Ę X a)*#(ľ a v L) := by
  let P := Ę X a
  let c : 0 ≤ (Ć #P) := (em _).le
  let f : ∀p∈P,p.Prime := λ _ h ↦ (Ŋ.1 (Ŋ.1 h).1).2
  let p := g6 f
  nlinarith [Ĉ ((abs_le.1 (j6 a X v L e)).1) c, Ĉ p (cG L : (0:ℝ)≤ L)]
open Finset Real Filter
open scoped Topology
lemma fU {r : ℕ} (n : 1≤ r)
    (d : (2*(1+4*þ (2*(r:ℝ))))^(2^48-1 : ℕ) ≤ (r:ℝ)^2) (N : ℕ) :
    r^10*((Ñ 0 N).filter (λ a ↦
      r < 2^(4*(Ę (2*r) a).card))).card ≤ N := by
  let B : ℕ := 2^48-1
  let i : 1+B=2^48 := by norm_num [B]
  let P := (Ů qJ (ś (2*r+1)))
  let F := (Ů (λ a ↦ r<2^(4*(#(Ů (·∣a) P)))) (Ñ 0 N))
  let G := (Ñ 0 N).filter (λ a ↦
    (r:ℝ)^12 ≤ (1+(B:ℝ))^(#(Ů (·∣a) P)))
  let m : F⊆G := by
    intro a k
    let ⟨k,h⟩ := Ŋ.1 k
    apply Ŋ.2 ⟨k,?_⟩
    let s := #(Ů (·∣a) P)
    let c := kF h.le 12
    let q : (2^(4*s):ℕ)^12=(1+B)^s := by
      rw [i,← pow_mul,← pow_mul]
      congr 1
      omega
    rw [q] at c
    exact_mod_cast c
  let o (p) (hp : p∈P) : p.Prime := (Ŋ.1 hp).2
  let j (p) (hp : p∈P) : p≤2*r := by
    have := Ō.1 (Ŋ.1 hp).1
    omega
  let b := fF (by omega : 2≤2*r) o j B N ((r:ℝ)^12)
  push_cast at b
  let f : (#F:ℝ) ≤ #G := by gcongr
  let g := (cL f (show 0≤(r:ℝ)^12 by positivity)).trans
    (ň b (Ĉ d (show 0≤(N:ℝ) by positivity)))
  let e : (r:ℝ)^10*(#F:ℝ) ≤ (N:ℝ) := by
    apply (mul_le_mul_iff_left₀ (show 0<(r:ℝ)^2 by positivity)).1
    convert g using 1
    ring
  exact_mod_cast e
lemma fH {r : ℕ} (z : (2:ℝ)^100 ≤ þ (r:ℝ)) :
    (2*(1+4*þ (2*(r:ℝ))))^(2^48-1 : ℕ) ≤ (r:ℝ)^2 := by
  let C : r≠0 := by rintro rfl; norm_num at z
  let a : 0<(r:ℝ) := by positivity
  let t : ℝ := þ (r:ℝ)
  let y : ℝ := √t
  let l : (2:ℝ)^100≤ t := z
  let g : y^2=t := kL (by linarith : 0≤ t)
  let i : 0≤ y := Real.sqrt_nonneg _
  have A : (2:ℝ)^50≤ y := by nlinarith
  let m : 0<y := by linarith
  let c := log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
  let k : þ (2*(r:ℝ))=þ 2+t := log_mul (by norm_num) a.ne'
  let v : ℝ := 2*(1+4*þ (2*(r:ℝ)))
  let j : 0<v := by
    dsimp [v]
    rw [k]
    have := log_nonneg (by norm_num : 1≤(2:ℝ))
    linarith
  let b : v ≤ 20*y^2 := by grind
  let e : þ v ≤ 3*y := by
    calc þ v ≤ þ (20*y^2) := log_le_log j b
      _ = þ 20 + 2*þ y := by rw [log_mul (by norm_num) (by positivity),log_pow]; norm_num
      _ ≤ 3*y := by
        have := log_le_sub_one_of_pos (by norm_num : 0<(20:ℝ))
        linarith [log_le_sub_one_of_pos m]
  let B : ℕ := 2^48-1
  let f : (B:ℝ)*3 ≤ 2*y := by grind
  let d : (B:ℝ)*þ v ≤ 2*t := by
    calc _ ≤ (B:ℝ)*(3*y) := Ĉ e (by positivity)
      _ ≤ 2*y^2 := by nlinarith only [cL f i]
      _ = _ := by rw [g]
  apply (log_le_log_iff (aW j B) (aW a 2)).1
  rw [log_pow,log_pow]
  exact_mod_cast d
lemma fu {r : ℕ} (j : (2:ℝ)^100 ≤ þ (r:ℝ)) (N : ℕ) :
    r^10*((Ñ 0 N).filter (λ a ↦
      r < 2^(4*#(Ę (2*r) a)))).card ≤ N := by
  let k : r ≠ 0 := by rintro rfl; norm_num at j
  exact fU (ag k) (fH j) N
end Φ
end
section
namespace Θ
open Filter Asymptotics
noncomputable def ő (C : ℝ) (r : ℕ) : ℕ := ⌈C*(1+þ (þ (r:ℝ)))⌉₊
lemma jg {a T r : ℕ} (C : ℝ) (I : Ψ ℕ)
    (b : ∀ i ∈ I, 1 ≤ i ∧ i ≤ T ∧ i.Coprime a)
    (c : ∀ i ∈ I, ∀ j ∈ I, i < j → i+40 ≤ j)
    (e : (T:ℝ) ≤ I.card*(C*(1+þ (þ (r:ℝ))))) :
    bK a T (ő C r) := by
  refine ⟨I,b,c,?_⟩
  let d := Ĉ (Nat.le_ceil (C*(1+þ (þ (r:ℝ)))))
    (show (0:ℝ) ≤ I.card by positivity)
  rw [Ĕ]
  exact_mod_cast (ň e d)
lemma j9 {r L : ℕ} (h : 128 ≤ r) (i : 4*þ 256 ≤ þ (r:ℝ))
    (d : 12288*(L) ≤ þ (r:ℝ)) :
    4 ≤ r.sqrt+1 ∧ r ≤ (r.sqrt+1)*(r.sqrt+1) ∧ 128*((r.sqrt+1)*2^(3072*L)) ≤ r := by
  let g : 4 ≤ r.sqrt := Nat.le_sqrt.2 (by omega)
  let b : (256*2^(3072*L))^2 ≤ r := by
    let c : þ 2 ≤ 1 := by linarith only [cI (by norm_num : (0:ℝ)<2)]
    let f := Ĉ c (show (0:ℝ) ≤ 3072*L by positivity)
    let e : ((256:ℝ)*2^(3072*L))^2 ≤ r := by
      apply (Real.log_le_log_iff (by positivity) (by exact_mod_cast (show 0<r by omega))).1
      rw [bE,kM (by norm_num) (by positivity),bE]
      push_cast
      linarith
    exact_mod_cast e
  let a := Õ (128*2^(3072*L)) (show r.sqrt+1 ≤ 2*r.sqrt by omega)
  exact ⟨by omega,(Nat.lt_succ_sqrt r).le,by nlinarith only [(Õ r.sqrt (Nat.le_sqrt'.2 b)),a,Nat.sqrt_le r]⟩
lemma g9 {r : ℕ} (m : 2^48 ≤ r)
    (h : (2:ℝ)^100 ≤ þ (r:ℝ)) :
    128 ≤ r ∧ 0<ő 10000 r ∧ 4 ≤ r.sqrt+1 ∧
      r ≤ (r.sqrt+1)*(r.sqrt+1) ∧ 128*((r.sqrt+1)*2^(3072*ő 10000 r)) ≤ r := by
  let t := þ (r:ℝ)
  let y := Real.sqrt t
  let l : 0<t := lt_of_lt_of_le (by positivity) h
  let j : 0<y := Real.sqrt_pos.2 l
  let k : y^2=t := kL l.le
  let a : (2:ℝ)^50 ≤ y := by nlinarith
  let e : þ t=2*þ y := by rw [← k,bE];norm_num
  let d : þ t≤2*y := by linarith only [e,cI j]
  let p : (1:ℝ)≤ t := (ň (by norm_num : (1:ℝ)≤2^100) h)
  let n := Real.log_nonneg p
  let b : (0:ℝ)<10000*(1+þ t) := by positivity
  let o : 12288*(ő 10000 r:ℝ) ≤ þ (r:ℝ) := by
    change 12288*(⌈10000*(1+þ t)⌉₊:ℝ) ≤ t
    nlinarith only [(Nat.ceil_lt_add_one b.le),d,k,(cN (sub_nonneg.2 a) (le_of_lt j)),a]
  let c : 128 ≤ r := (ň (by norm_num : 128 ≤ (2:ℕ)^48) m)
  let g := cI (by norm_num : (0:ℝ)<256)
  let f : 4*þ 256 ≤ t := by grind
  exact ⟨c,Nat.one_le_ceil_iff.2 b,j9 c f o⟩
lemma gr {M r : ℕ} (i : 48 ≤ M) (f : (2:ℝ)^101 ≤ M)
    (g : 2^M ≤ r) : 2^48 ≤ r ∧ (2:ℝ)^100 ≤ þ (r:ℝ) := by
  let c := eU (by decide : 0<(2:ℕ)) i
  let d : (1:ℝ)/2 ≤ þ 2 := by
    let h := cI (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  let b : ((2:ℝ)^M) ≤ (r:ℝ) := by exact_mod_cast g
  let a := aV (by positivity) b
  rw [bE] at a
  let e := Ĉ d (show (0:ℝ)≤ M by positivity)
  grind
lemma i5 {r : ℕ} (a : 2^(2^102) ≤ r) :
    2^48 ≤ r ∧ (2:ℝ)^100 ≤ þ (r:ℝ) :=
  gr (M:=2^102) (by norm_num) (by norm_num) a
end Θ
end
section
namespace Φ
open Finset Real Θ
lemma i0 (w) : 2*Ć w ≤ (2:ℝ)^(max 12 w) := by
  let e := log_le_sub_one_of_pos (show (0:ℝ)<2*w+2 by positivity)
  let a (j : ℕ) (hj : 12≤ j) : 128*j+144 ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [Nat.pow_succ]
      omega
  let d := le_max_right 12 w
  let h := a (max 12 w) (le_max_left ..)
  let b : 128*w+144 ≤ 2^(max 12 w) := by omega
  let c : 128*(w:ℝ)+144 ≤ (2:ℝ)^max 12 w := by exact_mod_cast b
  dsimp [Ć]; linarith
lemma jL {r w : ℕ} (g : 2^48≤ r) (b : 2^(4*w)≤ r) :
    2*Ć w*2^w ≤ (r.sqrt:ℝ) := by
  let h := max 12 w
  let d : (2:ℕ)^w ≤ 2^h := eU (by norm_num) (le_max_right ..)
  let f : 2^(4*h) ≤ r := by grind
  let a : (2^h*2^h)^2 ≤ r := by
    convert f using 1
    rw [← Nat.pow_add,← Nat.pow_mul]
    congr 1; omega
  let sq := Nat.le_sqrt.2 (by simpa [sq] using a)
  let c : (2:ℝ)^w ≤ (2:ℝ)^h := by exact_mod_cast d
  let prod := mul_le_mul (i0 w) c (by positivity) (by positivity)
  exact (ň prod (by exact_mod_cast sq))
lemma k1 {r w : ℕ} (h : 2^48≤ r) (c : 2^(4*w)≤ r) :
    80*Ć w ≤ 10000*(1+þ (þ (r:ℝ))) := by
  let b : (1:ℝ)/2 ≤ þ 2 := by linarith [Real.log_two_gt_d9]
  let d : þ 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  let g := aV (x:=(2:ℝ)^(4*w)) (y:=(r:ℝ)) (by positivity) (by exact_mod_cast c)
  let f := aV (x:=(2:ℝ)^48) (y:=(r:ℝ)) (by positivity) (by exact_mod_cast h)
  rw [bE] at g f
  push_cast at g f
  let e : 2*(w:ℝ)+2 ≤ 2*þ (r:ℝ) := by
    nlinarith [Ĉ b (cG (α:=ℝ) w)]
  let a := aV (by positivity) e
  rw [kM (by norm_num) (by linarith)] at a
  let j := log_nonneg (x:=þ (r:ℝ)) (by linarith)
  dsimp [Ć]
  linarith
lemma jY (S : Ψ ℕ) :
    ∃ I ⊆ S, (∀ i∈I,∀ j∈I,i<j → i+40≤ j) ∧ #S≤40*#I := by
  let F (b : ℕ) := (Ů (λ n ↦ n%40=b) S)
  let a : #S = ∑ b∈ś 40,#(F b) :=
    card_eq_sum_card_fiberwise (λ x hx ↦ Ō.2 (á x (by decide)))
  let f : ∃ b ∈ ś 40,#S ≤ 40*#(F b) := by
    by_contra! fail
    let h := sum_lt_sum_of_nonempty (s:=ś 40) (show (ř (ś 40)) from ⟨0,by simp⟩) fail
    rw [← ō,← a] at h
    simp at h
  let ⟨b,_,e⟩ := f
  refine ⟨F b,Ä _ _,?_,e⟩
  intro i c j d lt
  grind
lemma eW {r a : ℕ} (q : 2^48≤ r)
    (e : 2^(4*#(Ę (2*r) a))≤ r) :
    ao a r (r.sqrt+1) (ő 10000 r) := by
  let w := #(Ę (2*r) a)
  let c (v L : ℕ) (b : v+L ≤ 2*r) (A : r.sqrt ≤ L) :
      (L:ℝ) ≤ 2*Ć w*#(ľ a v L) :=
    gq _ _ _ _ b (ň (jL q e) (by exact_mod_cast A))
  constructor
  · let v := r+39
    let L := r-39
    let b : v+L=2*r := by omega
    let A : r.sqrt ≤ L := by
      let h := Nat.sqrt_le r
      let lo : 40 ≤ r.sqrt := Nat.le_sqrt.2 (by omega)
      let t := Õ r.sqrt (show 2 ≤ r.sqrt by omega)
      omega
    let n := c v L b.le A
    let pos : 0 < #(ľ a v L) := by
      by_contra! zero
      simp [Nat.le_zero.1 zero] at n
      dsimp [L] at n
      omega
    let ⟨g, s⟩ := card_pos.1 pos
    let ⟨m,j⟩ := Ŋ.1 s
    let ⟨lo,l⟩ := ų.1 m
    exact ⟨g,by dsimp [v] at lo; omega,l.trans_eq b,j⟩
  · intro T lo l
    let n := c 0 T (by omega) (by omega)
    let ⟨I,p,o,k⟩ := jY (ľ a 0 T)
    apply jg 10000 I _ o
    · let f : (#(ľ a 0 T):ℝ) ≤ 40*#I := by exact_mod_cast k
      nlinarith [Ĉ f (em w).le,
        Ĉ (k1 q e) (cG (α:=ℝ) #I)]
    · intro i l
      let ⟨m,j⟩ := Ŋ.1 (p l)
      exact ⟨(ų.1 m).1, by simpa using (ų.1 m).2,j⟩
end Φ
end
section
namespace a3
open Finset Filter Θ Φ
lemma jS {r : ℕ} (g : 2^48 ≤ r)
    (b : 128 ≤ r ∧ 0<ő 10000 r ∧ 4 ≤ r.sqrt+1 ∧
      r ≤ (r.sqrt+1)*(r.sqrt+1) ∧ 128*((r.sqrt+1)*2^(3072*ő 10000 r)) ≤ r)
    (e : ∀ N : ℕ, r^10*((Ñ 0 N).filter (λ a ↦
      r < 2^(4*#(Ę (2*r) a)))).card ≤ N) :
    ∃ C : ℝ, ∀ (N : ℕ) (A : Ψ ℕ), A⊆À 1 N → Δ.è r A →
      (#A : ℝ) ≤ (N : ℝ)/((r : ℝ)+1)+C := by
  let ⟨n,l,m,sq,d⟩ := b
  apply fM (E:=0) n l eN m sq d
  intro N B i f
  let j : B ⊆ (Ů (λ a ↦ r < 2^(4*#(Ę (2*r) a))) (Ñ 0 N)) := by
    intro a k
    let ⟨pos,c⟩ := Ű.1 (i k)
    apply Ŋ.2
    exact ⟨ų.2 ⟨pos,c⟩,lt_of_not_ge (λ h ↦ f a k (eW g h))⟩
  simpa using (ň (È (r^10) (Å j)) (e N))
open Finset Θ Φ
lemma fp (r : ℕ) (c : 2^(2^102 : ℕ) ≤ r) :
    ∃ C : ℝ, ∀ (N : ℕ) (A : Ψ ℕ), A⊆À 1 N → Δ.è r A →
      (#A : ℝ) ≤ (N : ℝ)/((r : ℝ)+1)+C := by
  let ⟨a,b⟩ := i5 c
  exact jS a (g9 a b) (fu b)
end a3
end
open Finset
lemma OMA.a4.gM (A : Ψ ℕ)
    (c : ∀ a ∈ A, ∀ (b : Fin 0 → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) :
    A = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro a d
  exact c a d (λ i ↦ i.elim0) (λ i ↦ i.elim0) (λ i ↦ i.elim0) (by simp)
lemma OMA.a4.fA (N) (A) (k : A ⊆ À 1 N)
    (j : ∀ a ∈ A, ∀ (b : Fin 1 → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) :
    #A ≤ (N + 1) / 2 := by
  let pos : ∀ a ∈ A, a ≠ 0 := λ a d ↦ by
    have := (Ű.1 (k d)).1
    omega
  let f : ∀ a ∈ A, ordCompl[2] a % 2 = 1 := λ a d ↦ by
    let h := Nat.coprime_ordCompl Nat.prime_two (pos a d)
    exact Nat.odd_iff.1 (Nat.coprime_two_left.1 h)
  let le : ∀ a ∈ A, ordCompl[2] a ≤ N := λ a d ↦
    (Nat.ordCompl_le a 2).trans (Ű.1 (k d)).2
  let c : ∀ a ∈ A, ∀ b ∈ A, ordCompl[2] a = ordCompl[2] b →
      a.factorization 2 ≤ b.factorization 2 → a = b := by
    intro a d b g m l
    let e : a ∣ b := by
      rw [← kN a 2, ← kN b 2, m]
      exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 l) _
    by_contra hne
    let n := qc (ag (pos b g)) e
    exact j a d (λ _ ↦ b) (λ _ ↦ g) (λ _ ↦ lt_of_le_of_ne n hne) (by simpa using e)
  calc #A ≤ #(ś ((N + 1) / 2)) := by
        apply qd (λ a ↦ ordCompl[2] a / 2)
        · intro a d
          let o := f a d
          let p := le a d
          simp [coe_range, Set.mem_Iio]
          omega
        · intro a d b g e
          let o := f a d
          let p := f b g
          let m : ordCompl[2] a = ordCompl[2] b := by grind
          rcases le_total (a.factorization 2) (b.factorization 2) with l | l
          · exact c a d b g m l
          · exact (c b g a d m.symm l).symm
    _ = (N + 1) / 2 := bG _
lemma fP (f : ℕ)
(g : ∀ (r : ℕ) (n : f ≤ r), ∃ C : ℝ, ∀ (N : ℕ) (A : Ψ ℕ), A⊆À 1 N → Δ.è r A →
      (#A : ℝ) ≤ (N : ℝ)/((r : ℝ)+1)+C)
    : ∀ r : ℕ, ∃ K : ℕ, ∀ (m : ℕ) (A : Ψ ℕ), A ⊆ À 1 ((r+1)*m) → (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    m+K < #A → 3 ≤ r ∧ r < f ∧ 2*#(Ñ (r*m) ((r+1)*m) ∩ A) ≤ m ∧ (r+1)*#(Ñ (r*m) ((r+1)*m) ∩ A) ≤ 2*m := by
  intro r
  by_cases p : r < 3
  · interval_cases r
    · refine ⟨0, ?_⟩
      intro m A j d c
      let v0 := OMA.a4.gM A d
      simp [v0] at c
    · refine ⟨0, ?_⟩
      intro m A j d c
      let e := OMA.a4.fA (2*m) A j d
      omega
    · let ⟨K, q⟩ := a5.gH
      refine ⟨K, ?_⟩
      intro m A j d c
      let ⟨a, u, b, s, o⟩ := q m A j c
      exact False.elim (d a u b (λ i ↦ (s i).1) (λ i ↦ (s i).2) o)
  let n : 3 ≤ r := by omega
  by_cases k : f ≤ r
  · let ⟨C, e⟩ := g r k
    let ⟨K, v⟩ := exists_nat_gt C
    refine ⟨K, ?_⟩
    intro m A j d c
    let H := e ((r+1)*m) A j d
    let pos : (0:ℝ) < r+1 := by positivity
    push_cast at H
    rw [mul_div_cancel_left₀ _ pos.ne'] at H
    let t : (m:ℝ) + K < #A := by exact_mod_cast c
    exact False.elim (by linarith)
  · let ⟨K, e⟩ := a0.d1 r n
    refine ⟨K, ?_⟩
    intro m A j d c
    let h := le_of_not_gt (λ ht ↦ (kE c) (e m A j d ht))
    let l := Õ #(Ñ (r*m) ((r+1)*m) ∩ A)
      (show 4 ≤ r+1 by omega)
    exact ⟨n,lt_of_not_ge k,by omega,h⟩
theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R2.H1 :=
  fP _ a3.fp
