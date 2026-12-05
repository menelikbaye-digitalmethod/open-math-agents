import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib
/-! -/
open scoped Classical commutatorElement Matrix BigOperators
open Erdos1160 Filter
noncomputable section
open Nat (card)
open Subgroup (center zpowers closure)
open Module (finrank)
open QuadraticMap (polar)
open Finset (Icc univ)
open Multiplicative (ofAdd toAdd)
open Set (range)
open Submodule (span)
lemma ß {a b : ℕ} (h : a ≤ b) : 2^a ≤ 2^b:=Nat.pow_le_pow_right (by decide) h
lemma à {G : Type*} [Group G] {a : G} (h : a ∈ center G) : ∀ g,g*a=a*g:=Subgroup.mem_center_iff.mp h
lemma á {G : Type*} [Group G] {a : G} (h : ∀ g,g*a=a*g) : a ∈ center G:=Subgroup.mem_center_iff.mpr h
lemma ã {a b : ℕ} : 2^a ≤ 2^b ↔ a ≤ b:=Nat.pow_le_pow_iff_right (by decide)
abbrev ä (d : ℕ):=FreeGroup (Fin d)
lemma å : 0 < 2:=by decide
lemma æ : 1 < 2:=by decide
lemma ç : (2 : ZMod 2)=0:=by decide
abbrev è:=@Function.Injective
abbrev é:=@Nat.card_eq_fintype_card
abbrev ê:=Type
abbrev î:=Fin
abbrev ð:=@Group
abbrev ò:=@Finite
abbrev õ:=@Function.Surjective
abbrev ù:=@map_mul
abbrev û:=@pow_add
abbrev ü:=ZMod
abbrev Ā:=@Subgroup
abbrev ą:=@QuotientGroup.mk'
abbrev Ċ:=@Multiplicative
abbrev č:=@Submodule
abbrev Ĕ:=@Matrix
abbrev Ĝ:=@Subtype.val
abbrev ġ:=@Nat.mul_le_mul
abbrev Ĥ:=@Subgroup.subset_closure
abbrev ĥ:=@Nonempty
abbrev Ĩ:=@Nat.card_zmod
abbrev ī:=@QuotientGroup.eq_one_iff
abbrev Ĭ:=@Nat.card_fin
abbrev į:=@Finset
abbrev ı:=@Subgroup.closure_le
abbrev Ķ:=@Nat.card_congr
abbrev ķ:=@FreeGroup
abbrev ĺ:=@AddCommGroup
abbrev ļ:=@Module.Dual
abbrev Ľ:=@Additive
abbrev Ŀ:=@QuotientGroup.ker_mk'
abbrev ŀ:=@pow_mul
abbrev Ł:=@Module
abbrev Ń:=Fintype.ofFinite
abbrev ń:=@MonoidHom.ext
abbrev Ņ:=@Nat.card_fun
abbrev ň:=@zero_add
abbrev Ŋ:=@Submodule.Quotient.mk_surjective
abbrev ŋ:=@map_commutatorElement
abbrev Ō:=@DFunLike.congr_fun
abbrev ŏ:=@commutatorElement_eq_one_iff_mul_comm
abbrev œ:=@add_zero
abbrev ŗ:=@Submodule.Quotient.mk
abbrev Ř:=@Finite.of_injective
abbrev ř:=@Nat.mul_comm
abbrev Ś:=@Prod.ext
abbrev Ŝ:=@Set
abbrev Š:=@Nat.card_prod
abbrev Ť:=@Subtype.ext
abbrev ť:=@le_antisymm
abbrev ū:=@Module.finrank_fin_fun
abbrev Ŭ:=@MonoidHom.map_closure
abbrev ŭ:=@Finite.of_surjective
abbrev Ů:=@LinearMap.ext
abbrev Ű:=@pow_two
abbrev Ŵ:=@Equiv.Perm
abbrev Ź:=@mul_inv_cancel_right
abbrev ź:=Nat.two_pow_pos
abbrev Ż:=@FreeGroup.of
abbrev Α:=@IsPGroup.of_card
abbrev Β:=@Set.range_comp
abbrev Γ:=@mul_nonneg
abbrev Ι:=@Nat.prime_two
abbrev Κ:=@Fintype
abbrev Ω:=@Finset.mem_filter
abbrev τ:=@LinearMap.finrank_range_add_finrank_ker
abbrev υ:=@Module.natCard_eq_pow_finrank
abbrev ω:=@DFunLike.coe_injective
abbrev ϊ:=@pow_succ
abbrev ύ:=@Submodule.Quotient.mk_eq_zero
abbrev ώ:=@QuotientGroup.lift
abbrev Ϗ:=@map_pow
abbrev Ϛ:=@Nat.card_le_card_of_surjective
abbrev ϛ:=@MonoidHom.range_eq_map
abbrev Ϝ:=@PresentedGroup.mk
abbrev ϝ:=@Finset.sum_le_sum
abbrev Ϟ:=@Finset.card_univ
abbrev ϟ:=@Fintype.card_fin
abbrev Ϡ:=@CommGroup
abbrev ϡ:=@zero_smul
abbrev Ϫ:=@Finset.sum_add_distrib
abbrev ϫ:=@MonoidHom.range_eq_top
abbrev Ϭ:=@Subgroup.mem_top
abbrev ϭ:=@Nat.card_sigma
abbrev Ϯ:=@FiniteGrp.of
abbrev ϯ:=@Finset.range
abbrev ϰ:=@IsPGroup
abbrev ἃ:=@MulEquiv.ofBijective
abbrev ἄ:=@Subgroup.zpowers_le
abbrev ἅ:=@FreeGroup.ext_hom
abbrev ἆ:=@Pi.single_apply
abbrev ἇ:=@mul_inv_cancel
abbrev Ἀ:=@inferInstance
abbrev Ἁ:=@DFunLike.coe
abbrev Ἂ:=@top_unique
abbrev Ἃ:=@sq_nonneg
abbrev Ἅ:=@mul_add
abbrev Ἆ:=@if_neg
abbrev Ἐ:=@Submodule.Quotient.eq
abbrev Ἑ:=@Submodule.subset_span
abbrev Ἒ:=@Subgroup.index_ker
abbrev Ἓ:=@Submodule.span_le
abbrev Ἔ:=@Finset.mem_image
abbrev Ἕ:=@Nat.card_zpowers
abbrev ἞:=@smul_eq_mul
abbrev ἟:=@Nat.sub_le
abbrev Ἦ:=@Submodule.Quotient.induction_on
abbrev Ἧ:=@Module.card_eq_pow_finrank
abbrev ἰ:=@Subspace.dual_finrank_eq
abbrev ἱ:=@Subgroup.map_eq_bot_iff
abbrev ἲ:=@LinearMap.ker_eq_bot
abbrev ἳ:=@Nat.mul_le_mul_right
abbrev ἴ:=@Submodule.mem_top
abbrev ἵ:=@FreeGroup.map
abbrev ἶ:=@Nat.mul_assoc
abbrev ἷ:=@sub_eq_zero
abbrev Ἰ:=@ZMod.card
abbrev Ἱ:=@IsEmpty
abbrev Ἳ:=@Option
abbrev ὑ:=@Subgroup.commutator_mem_commutator
abbrev ὒ:=@Subgroup.map_commutator
abbrev ὓ:=@commutatorElement_def
abbrev ὔ:=@Nat.choose_two_right
abbrev ὕ:=@Subgroup.card_top
abbrev ὖ:=@Finset.sum_const
abbrev ὗ:=@Subgroup.mem_bot
abbrev ὘:=@FreeGroup.lift
abbrev Ὓ:=@Nat.zero_le
abbrev ὜:=@mul_comm
abbrev Ὕ:=@mul_zero
abbrev ὺ:=@LinearMap.finrank_le_finrank_of_injective
abbrev ύ:=@Nat.bijective_iff_surjective_and_card
abbrev ὼ:=@Fintype.equivFinOfCardEq
abbrev ώ:=@Subgroup.commutator_mono
abbrev ὾:=@Nat.card_coe_set_eq
abbrev ὿:=@Finset.mem_inter
abbrev ᾀ:=@FiniteGrp.toGrp
abbrev ᾁ:=@Module.finBasis
abbrev ᾂ:=@Finite.of_equiv
abbrev ᾃ:=@Finset.mem_univ
abbrev ᾄ:=@Nat.ne_of_gt
abbrev ᾅ:=@dvd_pow_self
abbrev ᾆ:=@DecidableEq
abbrev ᾇ:=@le_sup_left
abbrev ᾈ:=@mul_inv_rev
abbrev ᾉ:=@sub_nonneg
abbrev ᾊ:=@pow_zero
abbrev ᾋ:=@le_rfl
abbrev ᾌ:=@le_top
abbrev ᾫ:=@QuotientGroup.mk'_surjective
abbrev ᾬ:=@Nat.finite_of_card_ne_zero
abbrev ᾭ:=@inv_eq_of_mul_eq_one_left
abbrev ᾮ:=@Nat.pow_right_injective
abbrev ᾯ:=@commutatorElement_inv
abbrev ᾰ:=@Finset.prod_le_prod'
abbrev ᾱ:=@Nat.add_le_add_right
abbrev ᾲ:=@Submodule.finrank_le
abbrev ᾳ:=@MonoidHom.mem_ker
abbrev ᾴ:=@AddMonoidHom.ext
abbrev ᾵:=@not_nonempty_iff
abbrev ᾷ:=@finSumFinEquiv
abbrev Ᾰ:=@Quotient.sound
abbrev Ᾱ:=@Nat.le_of_dvd
abbrev Ὰ:=@lt_trichotomy
abbrev Ά:=@powMonoidHom
abbrev ᾼ:=@Nat.card_pos
abbrev ᾽:=@Nat.card_sum
abbrev ι:=@Nat.mul_add
abbrev ᾿:=@eq_bot_iff
abbrev ῀:=@le_bot_iff
abbrev ῧ:=@commutatorElement_mul_right_eq_mul_conj
abbrev Ῠ:=@commutatorElement_mul_left_eq_conj_mul
abbrev Ῡ:=@MonoidHom.range_eq_top_of_surjective
abbrev Ὺ:=@LinearMap.finrank_range_of_inj
abbrev Ύ:=@Subgroup.map_top_of_surjective
abbrev Ῥ:=@Nat.card_le_card_of_injective
abbrev ῭:=@Nat.le_of_mul_le_mul_right
abbrev ΅:=@Subgroup.commutator_le
abbrev `:=@Nat.le_div_iff_mul_le
abbrev ῰:=@Subtype.val_injective
abbrev ῱:=@MonoidHom.range_comp
abbrev ῲ:=@Finset.sum_range_id
abbrev ῳ:=@Module.finrank_self
abbrev ῴ:=@Nat.lt_two_pow_self
abbrev ῵:=@Fintype.card_coe
abbrev ῶ:=@Nat.add_assoc
abbrev Ὸ:=@Module.Basis
abbrev Ό:=@Nat.add_comm
abbrev Ὼ:=@le_sup_right
abbrev Ώ:=@Nat.add_mul
abbrev ῼ:=@Nat.card_pi
abbrev ´:=@Fin.ext
abbrev ῾:=@mul_pow
abbrev K:=@frattini_le_comap_frattini_of_surjective
abbrev Å:=@Subgroup.normalClosure_le_normal
abbrev ℬ:=@finrank_le_iff_exists_linearMap
abbrev ℭ:=@Subgroup.card_map_of_injective
abbrev ℮:=@Finset.card_insert_of_notMem
abbrev ℯ:=@PresentedGroup.mk_surjective
abbrev ℰ:=@Subgroup.inclusion_injective
abbrev ℱ:=@Fin.sum_univ_eq_sum_range
abbrev Ⅎ:=@QuadraticMap.polar_comm
abbrev ℳ:=@AddMonoidHom.add_apply
abbrev ℴ:=@LinearMap.range_eq_top
abbrev ℵ:=@MonoidHom.comp_apply
abbrev ℶ:=@Nat.choose_one_right
abbrev ℷ:=@Subgroup.mem_zpowers
abbrev ℸ:=@inv_mul_cancel_right
abbrev ℹ:=@Subgroup.map_mono
abbrev ℺:=@Classical.choice
abbrev ℻:=@Finset.mem_range
abbrev ℼ:=@Nat.succ_ne_zero
abbrev ℽ:=@Subgroup.mul_mem
abbrev ℾ:=@Subgroup.one_mem
abbrev ℿ:=@Quotient.exact
abbrev ⅃:=@Pi.add_apply
abbrev ⅄:=@min_eq_right
abbrev ⅅ:=@nsmul_eq_mul
abbrev ⅆ:=@LinearOrder
abbrev ⅇ:=@finrank_top
abbrev ⅈ:=@min_eq_left
abbrev ⅉ:=@two_nsmul
abbrev ⅍:=@Quotient
abbrev 𝓉:=@Submodule.finrank_quotient_add_finrank
abbrev 𝓊:=@QuotientGroup.quotientMulEquivOfEq
abbrev 𝓋:=@Module.finrank_fintype_fun_eq_card
abbrev 𝓌:=@Subgroup.mem_sup_of_normal_right
abbrev 𝓍:=@Subgroup.map_subtype_commutator
abbrev 𝓎:=@Finset.prod_pow_eq_pow_sum
abbrev 𝓏:=@Fintype.card_subtype_compl
abbrev 𝓐:=@LinearMap.toMatrix'_mulVec
abbrev 𝓑:=@Nat.card_eq_finsetCard
abbrev 𝓒:=@Subgroup.index_eq_card
abbrev 𝓓:=@Subgroup.map_injective
abbrev 𝓔:=@Subgroup.range_subtype
abbrev 𝓕:=@Subgroup.comap_map_eq
abbrev 𝓖:=@Finset.univ_nonempty
abbrev 𝓗:=@Nat.choose_succ_succ
abbrev 𝓘:=@Nat.pow_le_pow_right
abbrev 𝓙:=@Nat.pow_lt_pow_right
abbrev 𝓚:=@LinearMap.add_apply
abbrev 𝓛:=@Nat.mul_div_cancel'
abbrev 𝓜:=@Pi.single_induction
abbrev 𝓝:=@Matrix.add_mulVec
abbrev 𝓞:=@Subsingleton.elim
abbrev 𝓡:=@Subgroup.map_map
abbrev 𝓢:=@Subgroup.map_sup
abbrev 𝓣:=@mul_right_cancel
abbrev 𝓤:=@Nat.div_le_self
abbrev 𝓥:=@Finset.sum_mul
abbrev 𝓦:=@dotProduct_add
abbrev 𝓧:=@sub_add_cancel
abbrev 𝓨:=@Nat.succ_mul
abbrev 𝓩:=@Nat.le_succ
abbrev 𝓪:=@Nat.mul_one
abbrev 𝓼:=@Subspace.finrank_add_finrank_dualCoannihilator_eq
abbrev 𝓽:=@QuotientGroup.quotientKerEquivOfSurjective
abbrev 𝓾:=@Subgroup.characteristic_iff_map_le
abbrev 𝓿:=@Subgroup.Normal.of_commutator_le
abbrev 𝔀:=@PresentedGroup.closure_range_of
abbrev 𝔁:=@Submodule.mem_dualCoannihilator
abbrev 𝔂:=@Subgroup.map_le_iff_le_comap
abbrev 𝔃:=@commutatorElement_one_right
abbrev 𝔄:=@MonoidHom.eq_of_eqOn_dense
abbrev 𝔅:=@Nat.card_eq_one_iff_unique
abbrev 𝔆:=@Subgroup.comap_map_eq_self
abbrev 𝔇:=@Nat.eq_of_mul_eq_mul_left
abbrev 𝔈:=@Finset.sum_le_card_nsmul
abbrev 𝔉:=@Finset.exists_max_image
abbrev 𝔊:=@FreeGroup.lift_apply_of
abbrev 𝔋:=@Finset.prod_range_succ
abbrev 𝔌:=@Multiset.singleton_add
abbrev 𝔍:=@Nat.eq_zero_of_le_zero
abbrev 𝔎:=@Nat.even_mul_pred_self
abbrev 𝔐:=@Fintype.sum_eq_single
abbrev 𝔑:=@Nat.sub_eq_zero_of_le
abbrev 𝔒:=@Subgroup.orderOf_coe
abbrev 𝔓:=@add_sub_cancel_right
abbrev 𝔔:=@Nat.add_le_add_left
abbrev 𝔕:=@Nat.div_mul_le_self
abbrev 𝔖:=@Nat.mul_le_mul_left
abbrev 𝔗:=@Nat.pow_le_pow_left
abbrev 𝔘:=@isEmpty_or_nonempty
abbrev 𝔙:=@Subgroup.inclusion
abbrev 𝔚:=@Finset.card_le_one
abbrev 𝔛:=@Submodule.map_span
abbrev 𝔜:=@Finset.prod_congr
abbrev 𝔝:=@Finset.sum_insert
abbrev 𝔞:=@LinearMap.mem_ker
abbrev 𝔟:=@Nat.succ_le_of_lt
abbrev 𝔡:=@Finset.sum_apply
abbrev 𝔢:=@Finset.sum_congr
abbrev 𝔣:=@Fintype.card_sum
abbrev 𝔤:=@Nat.le_add_right
abbrev 𝔥:=@Nat.le_of_not_gt
abbrev 𝔦:=@Quotient.out_eq'
abbrev 𝔧:=@Subgroup.pow_mem
abbrev 𝔪:=@Nat.cast_nonneg
abbrev 𝔫:=@add_left_cancel
abbrev 𝔭:=@Group.rank_le
abbrev 𝔮:=@MonoidHom.fst
abbrev 𝔯:=@MonoidHom.snd
abbrev 𝔰:=@Pi.smul_apply
abbrev 𝔲:=@Fin.addCases
abbrev 𝔳:=@Nat.succ_pos
abbrev 𝔴:=@MulAut.conj
abbrev 𝔵:=@Nat.log_pow
abbrev 𝔸:=@Group.rank
abbrev 𝕉:=@LinearMap.injective_iff_surjective_of_finrank_eq_finrank
abbrev 𝕊:=@Matrix.linearIndependent_cols_iff_isUnit
abbrev 𝕋:=@Submodule.finrank_sup_add_finrank_inf_eq
abbrev 𝕌:=@Subgroup.relIndex_map_map_of_injective
abbrev 𝕍:=@Submodule.finrank_lt_finrank_of_lt
abbrev 𝕏:=@IsPGroup.card_center_eq_prime_pow
abbrev 𝕐:=@Subgroup.isMulCommutative_closure
abbrev 𝕑:=@Equiv.Perm.exists_extending_pair
abbrev 𝕒:=@Finset.sum_fiberwise_of_maps_to
abbrev 𝕓:=@Subgroup.map_lowerCentralSeries
abbrev 𝕔:=@Submodule.eq_top_of_finrank_eq
abbrev 𝕕:=@LinearMap.range_comp_le_range
abbrev 𝕖:=@Subgroup.eq_of_le_of_card_ge
abbrev 𝕗:=@Subgroup.mem_centralizer_iff
abbrev 𝕘:=@Subgroup.card_le_card_group
abbrev 𝕙:=@FreeGroup.closure_range_of
abbrev 𝕚:=@Nat.eq_of_mul_eq_mul_right
abbrev 𝕛:=@Subgroup.index_map_subtype
abbrev 𝕜:=@commutatorElement_inv_left
abbrev 𝕝:=@commutatorElement_one_left
abbrev 𝕞:=@div_le_div_of_nonneg_right
abbrev 𝕟:=@mul_le_mul_of_nonneg_right
abbrev 𝕣:=@Module.finrank_pi_fintype
abbrev 𝕤:=@injective_iff_map_eq_zero
abbrev 𝕥:=@orderOf_dvd_of_pow_eq_one
abbrev 𝕦:=@Finset.card_erase_of_mem
abbrev 𝕧:=@Module.finrank_linearMap
abbrev 𝕨:=@MulAction.orbitRel_apply
abbrev 𝕩:=@Finset.card_eq_sum_ones
abbrev 𝕪:=@LinearEquiv.ofLinearMap
abbrev 𝕫:=@Nat.le_mul_of_pos_right
abbrev 𝕬:=@QuadraticMap.polar_self
abbrev 𝕭:=@Subgroup.card_mul_index
abbrev 𝕮:=@Subgroup.index_mul_card
abbrev 𝕯:=@Subgroup.map_subtype_le
abbrev 𝕰:=@Submodule.subtype_apply
abbrev 𝕱:=@Function.surjective_id
abbrev 𝕲:=@Nat.even_mul_succ_self
abbrev 𝕳:=@Submodule.finrank_mono
abbrev 𝕴:=@card_linearIndependent
abbrev 𝕵:=@isOfFinOrder_of_finite
abbrev 𝕷:=@Classical.choose_spec
abbrev 𝕸:=@Finset.card_filter_le
abbrev 𝕹:=@Finset.sum_range_succ
abbrev 𝕺:=@Subgroup.relIndex_ker
abbrev 𝕻:=@commutator_eq_closure
abbrev 𝕼:=@finrank_range_le_card
abbrev 𝕽:=@Finset.single_le_sum
abbrev 𝕾:=@Finset.sum_eq_single
abbrev 𝕿:=@Function.LeftInverse
abbrev 𝖀:=@LinearMap.comp_apply
abbrev 𝖁:=@LinearMap.smul_apply
abbrev 𝖂:=@MonoidHom.ker_eq_bot
abbrev 𝖃:=@Nat.choose_le_choose
abbrev 𝖄:=@Nat.sub_le_sub_right
abbrev 𝖅:=@QuadraticMap.map_add
abbrev 𝖇:=@Finset.card_le_card
abbrev 𝖈:=@Module.finrank_prod
abbrev 𝖉:=@MonoidHom.comap_bot
abbrev 𝖊:=@MonoidHom.comap_ker
abbrev 𝖋:=@Nat.mul_left_cancel
abbrev 𝖌:=@Submodule.comap_bot
abbrev 𝖍:=@Finset.card_filter
abbrev 𝖎:=@Finset.insert_comm
abbrev 𝖏:=@Finset.sum_eq_zero
abbrev 𝖐:=@Fintype.card_sigma
abbrev 𝖑:=@LinearMap.ker_comp
abbrev 𝖒:=@Set.ncard_le_ncard
abbrev 𝖓:=@Set.ncard_union_le
abbrev 𝖔:=@Subgroup.index_map
abbrev 𝖕:=@Submodule.zero_mem
abbrev 𝖘:=@ConjAct.toConjAct
abbrev 𝖙:=@MonomialOrder.lex
abbrev 𝖚:=@Nat.add_sub_of_le
abbrev 𝖛:=@Submodule.coe_sum
abbrev 𝖜:=@Submodule.map_top
def ζ : ℕ := 100000000
-- Step Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H3.R1.H2.R1.H1.R1.H1: the hypothesis is the same as that of step Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1; its proof, adapted.
abbrev ĵ := FiniteGrp.{0}
lemma ď {G : Type*} [ð G] (N : Ā G) [N.Normal] : õ (ą N) := ᾫ N
lemma Ę {α β : Type*} [ò β] (f : α → β) (À : è f) : card α ≤ card β := Ῥ f À
lemma ċ (c : ℕ) {a b : ℕ} (h : a ≤ b) : c * a ≤ c * b := 𝔖 c h
lemma đ (c : ℕ) {a b : ℕ} (h : a ≤ b) : a * c ≤ b * c := ἳ c h
lemma ö {α : Sort*} {p : α → Prop} {À Á : { x // p x }} (h : À.1 = Á.1) : À = Á := Ť h
lemma ó {α : Sort*} {β : Sort*} {À Á : α} (f : α → β) (h : À = Á) : f À = f Á := congrArg f h
lemma Ą {α : Sort*} {β : α → Sort*} {f g : (x : α) → β x} (h : f = g) (a : α) : f a = g a := congrFun h a
lemma 𝖖 {n : ℕ} (h : 0 < n) {m k : ℕ} (À : m ≤ k) : n ^ m ≤ n ^ k := 𝓘 h À
lemma ž {n m : ℕ} (h : n ≤ m) (i : ℕ) : n ^ i ≤ m ^ i := 𝔗 h i
section
abbrev ï:=ü 2
lemma Ħ (a : ï) : a+a=0:=(show ∀ a : ï,a+a=0 by decide) a
lemma ϑ (a : ï) : a=0 ∨ a=1:=(show ∀ a : ï,a=0 ∨ a=1 by decide) a
variable {G : Type*} [ð G]
abbrev Ἇ (G : Type*):=G → ï
abbrev Ő (G : Type*):=G → G → ï
abbrev ő (G : Type*):=G → G → G → ï
def ĭ (F : Ő G) (x y z : G) : ï:=F y z+F (x*y) z+F x (y*z)+F x y
structure ì (G : Type*) [ð G] where
 val : Ő G
 Ň : ∀ x,val 1 x=0
 Ŧ : ∀ x,val x 1=0
 ὚ : ∀ x y z,ĭ val x y z=0
namespace ì
variable (c : ì G)
def prod (v w : G × ï) : G × ï:=(v.1*w.1,v.2+w.2+c.1 v.1 w.1)
lemma 𝓠 (u v w : G×ï) : c.prod (c.prod u v) w=c.prod u (c.prod v w):=by
 apply Ś (mul_assoc ..)
 have h:=c.὚ u.1 v.1 w.1
 dsimp [ĭ] at h
 change u.2+v.2+c.1 u.1 v.1+w.2+c.1 (u.1*v.1) w.1 =
   u.2+(v.2+w.2+c.1 v.1 w.1)+c.1 u.1 (v.1*w.1)
 linear_combination h - (Ħ (c.1 v.1 w.1)) - (Ħ (c.1 u.1 (v.1*w.1)))
def ñ (x : G) : G×ï:=(x,0)
def ý : G×ï:=(1,1)
def ĸ : G×ï:=(1,0)
def de₁ (t : Ἇ (G×ï)) (x y : G×ï) : ï:=t x+t y+t (c.prod x y)
def de₂ (F : Ő (G×ï)) (x y z : G×ï) : ï :=
 F y z+F (c.prod x y) z+F x (c.prod y z)+F x y
def Ν (x y z : G) : ï :=
 c.1 x y*c.1 (x*y) z+c.1 y z*c.1 x (y*z)
def Ć (u : Ő G) (À : Ἇ G) (Á : ï) (x y : G×ï) : ï :=
 u x.1 y.1+À x.1*y.2+Á*(x.2*y.2+(x.2+y.2)*c.1 x.1 y.1)
lemma ℆ (u : Ő G) (À : Ἇ G) (Á : ï) (x y z : G×ï) :
   c.de₂ (c.Ć u À Á) x y z =
     ĭ u x.1 y.1 z.1+À x.1*c.1 y.1 z.1+Á*c.Ν x.1 y.1 z.1 +
     (À x.1+À y.1+À (x.1*y.1))*z.2:=by
 have h:=c.὚ x.1 y.1 z.1
 dsimp [ĭ] at h
 dsimp [de₂,Ć,prod,ĭ,Ν]
 linear_combination (norm:=(ring_nf; simp [ç])) (Á*(x.2+y.2+z.2))*h
def Ἴ (F : Ő (G×ï)) : Prop :=
 (∀x,F ĸ x=0) ∧ (∀x,F x ĸ=0)
def ⅂ (F : Ő (G×ï)) : Prop :=
 ∀ x y z,x.1=1 ∨ y.1=1 ∨ z.1=1 → c.de₂ F x y z=0
def ὥ (F : Ő (G×ï)) (x : G×ï) : ï:=x.2*F ý (ñ x.1)
def Λ (F : Ő (G×ï)) (x y : G×ï) : ï:=F x y+c.de₁ (ὥ F) x y
lemma J5 (v : G×ï) : c.prod ĸ v=v:=by
 cases v; simp [prod,ĸ,c.Ň]
lemma Jb (v : G×ï) : c.prod v ĸ=v:=by
 cases v; simp [prod,ĸ,c.Ŧ]
lemma XI {F : Ő (G×ï)} (À : Ἴ F) : Ἴ (c.Λ F):=by
 constructor
 · intro x
   rw [Λ,de₁,c.J5,À.1]
   simp [ὥ,ĸ,Ħ]
 · intro x
   rw [Λ,de₁,c.Jb,À.2]
   simp [ὥ,ĸ,Ħ]
lemma ℇ (F : Ő (G×ï)) (x y z : G×ï) :
   c.de₂ (c.Λ F) x y z=c.de₂ F x y z:=by
 simp only [de₂,Λ,de₁,c.𝓠]
 ring_nf; simp [ç]
lemma yl {F : Ő (G×ï)} (À : Ἴ F) (x : G) : c.Λ F ý (ñ x)=0:=by
 simp [Λ,ὥ,de₁,ý,ñ,prod,c.Ň,show F (1,1) (1,0)=0 from À.2 _,Ħ]
end ì
end
section
namespace ì
variable {G : Type*} [ð G] (c : ì G)
lemma 𝓵 (x : G) : c.prod ý (ñ x)=(x,1):=by simp [ý,ñ,prod,c.Ň]
lemma 𝕢 (x : G) : c.prod (ñ x) ý=(x,1):=by simp [ý,ñ,prod,c.Ŧ]
lemma 𝖝 : c.prod (ý (G:=G)) ý=ĸ:=by simp [ý,ĸ,prod,c.Ň,Ħ]
lemma 𝖞 (x y : G) (j : ï) : c.prod (ñ x) (y,j)=(x*y,j+c.1 x y):=by simp [ñ,prod]
lemma KY {x y : ï} (h : x+y=0) : x=y:=by
 linear_combination h-(Ħ y)
lemma kh (F : Ő (G×ï)) (À : Ἴ F) (Á : c.⅂ F)
   (Â : ∀x,F ý (ñ x)=0) :
   ∃ (u : Ő G) (Ã : Ἇ G) (Ä : ï),F=c.Ć u Ã Ä ∧ (∀x,u 1 x=0) ∧ (∀x,u x 1=0) ∧ (∀x y,Ã (x*y)=Ã x+Ã y):=by
 let Ä:=F ý ý
 let Ã (x : G):=F (ñ x) ý
 let u (x y : G):=F (ñ x) (ñ y)
 have Å (x : G) (i : ï) : F ý (x,i)=Ä*i:=by
   rcases ϑ i with rfl|rfl
   · simpa only [Ὕ,ñ] using Â x
   · rw [mul_one]
     have h:=Á ý ý (ñ x) (Or.inl rfl)
     simp only [de₂,c.𝖝,c.𝓵,À.1,Â,ň,œ] at h
     exact KY h
 have Æ (x y : G) (j : ï) :
     F (x,1) (y,j)=F (ñ x) (y,j)+Ä*(j+c.1 x y):=by
   have h:=Á ý (ñ x) (y,j) (Or.inl rfl)
   simp only [de₂,c.𝓵,c.𝖞,Â,œ,Å] at h
   linear_combination h-(Ħ (F (ñ x) (y,j)))-(Ħ (Ä*(j+c.1 x y)))
 have Ç (x y : G) : F (ñ x) (y,1)=u x y+Ã x+Ä*c.1 x y:=by
   have h:=Á (ñ x) ý (ñ y) (Or.inr (Or.inl rfl))
   simp only [de₂,c.𝕢,c.𝓵,Â,ň] at h
   have È:=Æ x y 0
   simp only [ň] at È
   change F (x,1) (ñ y)=u x y+Ä*c.1 x y at È
   rw [È] at h
   dsimp [Ã]
   linear_combination h-(Ħ (u x y))-(Ħ (F (ñ x) ý))-(Ħ (Ä*c.1 x y))
 have É : F=c.Ć u Ã Ä:=by
   funext x y
   obtain ⟨x,i⟩:=x
   obtain ⟨y,j⟩:=y
   rcases ϑ i with rfl|rfl <;> rcases ϑ j with rfl|rfl
   · simp only [Ć,zero_mul,Ὕ,œ];rfl
   · simpa [Ć,ñ,add_assoc,add_comm,add_left_comm] using Ç x y
   · simpa [Ć,u,ñ] using Æ x y 0
   · rw [Æ,Ç]
     dsimp [Ć]
     ring_nf
 refine ⟨u,Ã,Ä,É,fun x↦À.1 _,fun x↦À.2 _,?_⟩
 intro x y
 have h:=Á (ñ x) (ñ y) ý (Or.inr (Or.inr rfl))
 rw [É,c.℆] at h
 have Ê (x : G) : u x 1=0:=À.2 _
 simp only [ñ,ý,ĭ,Ν,Ê,c.Ŧ,mul_one,zero_mul,Ὕ,œ,ň] at h
 linear_combination h-(Ħ (Ã x))-(Ħ (Ã y))-(Ħ (u x y))
def 𝓶 (u : Ő G) : Prop:=(∀x,u 1 x=0) ∧ (∀x,u x 1=0)
def 𝓷 (z : ő G) : Prop:=(∀x y,z 1 x y=0) ∧ (∀x y,z x 1 y=0) ∧ (∀x y,z x y 1=0)
def 𝓸 (a : Ἇ G) : Prop := ∀ x y,a (x*y)=a x+a y
def 𝓹 (z : ő G) : Prop :=
 ∃ F : Ő (G×ï),Ἴ F ∧ ∀ x y w,c.de₂ F x y w=z x.1 y.1 w.1
lemma KW (z : ő G) (À : 𝓷 z) :
   c.𝓹 z ↔ ∃ (u : Ő G) (Á : Ἇ G) (Â : ï),𝓶 u ∧ 𝓸 Á ∧
     ∀ x y w,z x y w=ĭ u x y w+Á x*c.1 y w+Â*c.Ν x y w:=by
 constructor
 · rintro ⟨F,Å,Æ⟩
   have Ã : c.⅂ F:=by
     intro x y w h
     rw [Æ]
     rcases h with h|h|h
     · rw [h,À.1]
     · rw [h,À.2.1]
     · rw [h,À.2.2]
   obtain ⟨u,Á,Â,É,Ê,Ë,È⟩:=c.kh (c.Λ F) (c.XI Å) (fun x y w h↦(c.ℇ F x y w).trans (Ã _ _ _ h)) (c.yl Å)
   refine ⟨u,Á,Â,⟨Ê,Ë⟩,È,fun x y w↦?_⟩
   have h:=(Æ (ñ x) (ñ y) (ñ w)).symm
   rw [←c.ℇ F,É,c.℆] at h
   simpa [ñ] using h
 · rintro ⟨u,Á,Â,Ç,È,Æ⟩
   have Ä : Á 1=0:=by simpa using È 1 1
   refine ⟨c.Ć u Á Â,⟨?_,?_⟩,?_⟩
   · intro x; simp [Ć,ĸ,Ç.1,Ä,c.Ň]
   · intro x; simp [Ć,ĸ,Ç.2,c.Ŧ]
   · intro x y w
     rw [c.℆,Æ,È]
     simp [Ħ]
end ì
end
section
open ì
variable (G : Type*) [ð G]
def Ξ : č ï (Ἇ G) where
 carrier:={u | u 1=0}
 zero_mem' := rfl
 add_mem' := by intro x y À Á; change x 1+y 1=0; rw [show x 1=0 from À,show y 1=0 from Á,œ]
 smul_mem' := by intro k x À; change k*x 1=0; rw [show x 1=0 from À,Ὕ]
def ῎ : č ï (Ő G) where
 carrier:={u | 𝓶 u}
 zero_mem' := ⟨fun _↦rfl,fun _↦rfl⟩
 add_mem' := by
   rintro x y ⟨À,hx'⟩ ⟨Á,hy'⟩
   exact ⟨fun i↦(congrArg₂ (·+·) (À i) (Á i)).trans (ň _),fun i↦(congrArg₂ (·+·) (hx' i) (hy' i)).trans (ň _)⟩
 smul_mem' := by
   rintro k x ⟨À,hx'⟩
   exact ⟨fun i↦(ó (k*·) (À i)).trans (Ὕ _),fun i↦(ó (k*·) (hx' i)).trans (Ὕ _)⟩
def ē : č ï (Ἇ G) where
 carrier:={u | 𝓸 u}
 zero_mem' := fun _ _↦by change (0:ï)=0+0;simp
 add_mem' := by
   intro a b À Á x y
   change a (x*y)+b (x*y)=(a x+b x)+(a y+b y)
   rw [À x y,Á x y];abel
 smul_mem' := by
   intro k a À x y
   change k*a (x*y)=k*a x+k*a y
   rw [À x y,Ἅ]
def YS : (Ξ G) →ₗ[ï] (῎ G) where
 toFun g:=⟨fun x y↦g.1 y+g.1 (x*y)+g.1 x,by
   have À : g.1 1=0:=g.2
   exact ⟨fun y↦by simp [one_mul,À,Ħ],fun x↦by simp [mul_one,À,Ħ]⟩⟩
 map_add' u v:=by apply Ť;funext x y;change (u.1 y+v.1 y)+(u.1 (x*y)+v.1 (x*y))+(u.1 x+v.1 x)=_;dsimp;abel
 map_smul' k u:=by apply ö;funext x y;change k*_+k*_+k*_=k*(_+_+_);ring
def JJ : (῎ G) →ₗ[ï] ő G where
 toFun:=fun u↦ĭ u.1
 map_add' u v:=by funext x y z;dsimp [ĭ];abel
 map_smul' k u:=by funext x y z;dsimp [ĭ];simp [Ἅ]
abbrev ě:=(JJ G).range
abbrev ğ:=(JJ G).ker
variable {G} (c : ì G)
def 𝓺 : (ē G × ï) →ₗ[ï] ő G where
 toFun:=fun a x y w↦a.1.val x*c.1 y w+a.2*c.Ν x y w
 map_add' a b:=by funext x y w;dsimp;ring
 map_smul' k a:=by funext x y w;dsimp;ring
def Ο : (ē G × ï) →ₗ[ï] ((ő G) ⧸ ě G) :=
 (ě G).mkQ.comp (𝓺 c)
lemma Jc {z : ő G} (À : 𝓷 z) :
   c.𝓹 z ↔ (ě G).mkQ z ∈ (Ο c).range:=by
 rw [c.KW z À]
 constructor
 · rintro ⟨u,a,e,Â,Ã,h⟩
   refine ⟨(⟨a,Ã⟩,e),?_⟩
   apply (Ἐ (ě G)).mpr
   refine ⟨⟨u,Â⟩,?_⟩
   funext x y w
   change ĭ u x y w=(a x*c.1 y w+e*c.Ν x y w)-z x y w
   rw [h]
   linear_combination Ħ (ĭ u x y w)
 · rintro ⟨⟨a,e⟩,Ä⟩
   obtain ⟨u,Â⟩:=(Ἐ (ě G)).mp Ä
   refine ⟨u.1,a.1,e,u.2,a.2,fun x y w↦?_⟩
   have Á:=Ą (Ą (Ą Â x) y) w
   change ĭ u.1 x y w=(a.1 x*c.1 y w+e*c.Ν x y w)-z x y w at Á
   linear_combination (norm:=(ring_nf; simp [ç])) Á
lemma Zi [ò G] :
   finrank ï ((Ο c).range) +
     finrank ï ((Ο c).ker) =
     finrank ï (ē G)+1:=by
 have H:=τ (Ο c)
 rw [𝖈,ῳ] at H
 exact H
end
section
namespace ì
variable {G : Type*} [ð G] (c : ì G)
def ú (_ : ì G):=G × ï
instance : ð c.ú where
 one:=ĸ
 mul:=c.prod
 mul_assoc:=c.𝓠
 one_mul x:=by
   obtain ⟨x,j⟩:=x
   change c.prod ĸ (x,j)=(x,j)
   simp [prod,ĸ,c.Ň]
 mul_one x:=by
   obtain ⟨x,j⟩:=x
   change c.prod (x,j) ĸ=(x,j)
   simp [prod,ĸ,c.Ŧ]
 inv x:=(x.1⁻¹,x.2+c.1 x.1⁻¹ x.1)
 inv_mul_cancel x:=by
   obtain ⟨x,j⟩:=x
   change (x⁻¹*x,j+c.1 x⁻¹ x+j+c.1 x⁻¹ x)=ĸ
   rw [inv_mul_cancel]
   apply ó (fun b:ï↦((1:G),b))
   ring_nf
   simp [ç]
instance [ò G] : ò c.ú:=inferInstanceAs (ò (G×ï))
def İ : c.ú →* G where
 toFun:=Prod.fst
 map_one' := rfl
 map_mul' _ _:=rfl
lemma ῏ : õ c.İ:=fun x↦⟨ñ x,rfl⟩
lemma 𝒥 : c.İ.ker ≤ center c.ú:=by
 rintro ⟨x,j⟩ (hx : x=1)
 subst x
 apply á
 rintro ⟨y,k⟩
 change c.prod (y,k) (1,j)=c.prod (1,j) (y,k)
 simp [prod,c.Ň,c.Ŧ,add_comm]
lemma 𝓻 [ò G] : card c.ú=2*card G:=by
 change card (G×ï)=_
 rw [Š,Ĩ,ř]
def ἐ (F : Ő (G×ï)) (x : G) : ï:=F (ñ x) ý+F ý (ñ x)
def Ἵ (F : Ő (G×ï)) : ï:=F ý ý
def ὦ (F : Ő (G×ï)) (x y : G) : ï:=c.Λ F (ñ x) (ñ y)
lemma VO {F : Ő (G×ï)} (À : Ἴ F) (Á : c.⅂ F) :
   𝓸 (ἐ F) ∧ 𝓶 (c.ὦ F) ∧
     c.Λ F=c.Ć (c.ὦ F) (ἐ F) (Ἵ F):=by
 obtain ⟨u,Ç,È,É,Ê,Ë,Ì⟩:=c.kh (c.Λ F)
   (c.XI À) (fun x y z h↦(c.ℇ F x y z).trans (Á _ _ _ h)) (c.yl À)
 have Â : Ç 1=0:=by simpa using Ì 1 1
 have Ã : c.ὦ F=u:=by
   funext x y
   change c.Λ F (ñ x) (ñ y)=u x y
   rw [É]
   simp [Ć,ñ]
 have Ä : ἐ F=Ç:=by
   funext x
   have h:=Ą (Ą É (ñ x)) ý
   have Å : F ((1,1) : G×ï) (1,0)=0:=À.2 _
   simpa [Λ,ὥ,de₁,ý,ñ,prod,Ć,ἐ,Å,c.Ŧ,Ë] using h
 have Æ : Ἵ F=È:=by
   have h:=Ą (Ą É ý) ý
   have Å : F ((1,1) : G×ï) (1,0)=0:=À.2 _
   simpa [Λ,ὥ,de₁,ý,ñ,prod,Ć,Ἵ,Å,c.Ň,Ê,Â,Ħ] using h
 rw [Ã,Ä,Æ]
 exact ⟨Ì,⟨Ê,Ë⟩,É⟩
lemma wf (v : ğ c.ú) : c.⅂ v.1.val:=by
 intro x y z _
 exact Ą (Ą (Ą v.2 x) y) z
lemma jS (v : ğ c.ú) : Ἴ v.1.val:=v.1.2
def 𝒦 : (ğ c.ú) →ₗ[ï] (ē G × ï) where
 toFun v:=(⟨ἐ v.1.val,(c.VO (c.jS v) (c.wf v)).1⟩,Ἵ v.1.val)
 map_add' v w:=by
   apply Ś
   · apply ö
     funext x
     change (v.1.val (ñ x) ý+w.1.val (ñ x) ý)+(v.1.val ý (ñ x)+w.1.val ý (ñ x))=_
     dsimp [ἐ];abel
   · rfl
 map_smul' k v:=by
   apply Ś
   · apply ö
     funext x
     change k*v.1.val (ñ x) ý+k*v.1.val ý (ñ x)=k*(v.1.val (ñ x) ý+v.1.val ý (ñ x))
     ring
   · rfl
lemma Y0 : (c.𝒦).range=(Ο c).ker:=by
 ext p
 constructor
 · rintro ⟨v,rfl⟩
   obtain ⟨h2,Å,Æ⟩:=c.VO (c.jS v) (c.wf v)
   apply (ύ _).mpr
   refine ⟨⟨c.ὦ v.1.val,Å⟩,?_⟩
   funext x y z
   have h : c.de₂ v.1.val (ñ x) (ñ y) (ñ z)=0 :=
     Ą (Ą (Ą v.2 (ñ x)) (ñ y)) (ñ z)
   rw [←c.ℇ v.1.val,Æ,c.℆] at h
   simp only [ñ,Ὕ,œ] at h
   change ĭ _ x y z=ἐ v.1.val x*c.1 y z+Ἵ v.1.val*c.Ν x y z
   linear_combination h-(Ħ (ἐ v.1.val x*c.1 y z))-(Ħ (Ἵ v.1.val*c.Ν x y z))
 · intro Ä
   have À:=(ύ (ě G)).mp (show (ŗ (p:=ě G) (𝓺 c p))=0 from Ä)
   obtain ⟨u,Å⟩:=À
   have Á : p.1.val 1=0:=by simpa using p.1.2 1 1
   have Â : Ἴ (c.Ć u.1 p.1.val p.2):=by
     exact ⟨fun x↦by simp [Ć,ĸ,u.2.1,Á,c.Ň],
            fun x↦by simp [Ć,ĸ,u.2.2,c.Ŧ]⟩
   let Ã : ğ c.ú:=⟨⟨c.Ć u.1 p.1.val p.2,Â⟩,by
     funext x y z
     change G×ï at x y z
     change c.de₂ (c.Ć u.1 p.1.val p.2) x y z=0
     rw [c.℆,p.1.2]
     have h:=Ą (Ą (Ą Å x.1) y.1) z.1
     change ĭ u.1 x.1 y.1 z.1=p.1.val x.1*c.1 y.1 z.1+p.2*c.Ν x.1 y.1 z.1 at h
     rw [h]
     ring_nf; simp [ç]⟩
   refine ⟨Ã,?_⟩
   apply Ś
   · apply ö
     funext x
     change ἐ (c.Ć u.1 p.1.val p.2) x=p.1.val x
     simp [ἐ,Ć,ñ,ý,u.2.1,u.2.2,c.Ň,c.Ŧ,Á]
   · change Ἵ (c.Ć u.1 p.1.val p.2)=p.2
     simp [Ἵ,Ć,ý,u.2.1,c.Ň,Á,Ħ]
def Ἶ (g : Ξ G) (x : G×ï):=x.2*g.1 x.1
def Œ (u : ğ G) (g : Ξ G) (x y : G×ï) : ï :=
 u.1.val x.1 y.1+c.de₁ (Ἶ g) x y
lemma KN (u : ğ G) (g : Ξ G) : Ἴ (c.Œ u g):=by
 have À : g.1 1=0:=g.2
 exact ⟨fun x↦by simp [Œ,de₁,ĸ,prod,Ἶ,c.Ň,u.1.2.1,À,Ħ],
   fun x↦by simp [Œ,de₁,ĸ,prod,Ἶ,c.Ŧ,u.1.2.2,À,Ħ]⟩
lemma Jo (u : ğ G) (g : Ξ G) :
   ∀ x y z,c.de₂ (c.Œ u g) x y z=0:=by
 intro x y z
 have h:=Ą (Ą (Ą u.2 x.1) y.1) z.1
 change ĭ u.1.val x.1 y.1 z.1=0 at h
 simp only [de₂,Œ,de₁,c.𝓠]
 dsimp [prod] at *
 dsimp [ĭ] at h
 linear_combination (norm:=(ring_nf; simp [ç])) h
def Qb : (ğ G × Ξ G) →ₗ[ï] ğ c.ú where
 toFun a:=⟨⟨c.Œ a.1 a.2,c.KN ..⟩,by
   funext x y z;exact c.Jo a.1 a.2 x y z⟩
 map_add' a b:=by
   apply ö;apply ö
   funext x y
   change c.Œ (a.1+b.1) (a.2+b.2) x y=c.Œ a.1 a.2 x y+c.Œ b.1 b.2 x y
   dsimp [Œ,de₁,Ἶ];ring
 map_smul' k a:=by
   apply ö;apply ö
   funext x y
   change c.Œ (k•a.1) (k•a.2) x y=k*c.Œ a.1 a.2 x y
   dsimp [Œ,de₁,Ἶ];ring
lemma jt (u : ğ G) (g : Ξ G) (x : G) :
   c.Œ u g ý (ñ x)=g.1 x:=by
 simp [Œ,de₁,ý,ñ,prod,Ἶ,u.1.2.1,show g.1 1=0 from g.2,c.Ň]
lemma XR (u : ğ G) (g : Ξ G) (x : G) :
   c.Œ u g (ñ x) ý=g.1 x:=by
 simp [Œ,de₁,ý,ñ,prod,Ἶ,u.1.2.2,show g.1 1=0 from g.2,c.Ŧ]
lemma wg (u : ğ G) (g : Ξ G) (x y : G) :
   c.Œ u g (ñ x) (ñ y)=u.1.val x y+c.1 x y*g.1 (x*y):=by
 simp [Œ,de₁,ñ,prod,Ἶ]
lemma Xn : è (c.Qb):=by
 rintro ⟨u,g⟩ ⟨v,h⟩ Á
 have À (x y : G×ï) : c.Œ u g x y=c.Œ v h x y :=
   ó (fun a : ğ c.ú↦a.1.val x y) Á
 have hh : g=h:=by
   apply ö
   funext x
   exact (c.jt u g x).symm.trans ((À ý (ñ x)).trans (c.jt v h x))
 subst h
 apply ó (fun a : ğ G↦(a,g))
 apply ö;apply ö
 funext x y
 have e:=À (ñ x) (ñ y)
 rwa [c.wg,c.wg,add_left_inj] at e
lemma Kv : (c.Qb).range=(c.𝒦).ker:=by
 ext v
 constructor
 · rintro ⟨⟨u,g⟩,rfl⟩
   apply Ś
   · apply ö;funext x
     change c.Œ u g (ñ x) ý+c.Œ u g ý (ñ x)=0
     rw [c.XR,c.jt,Ħ]
   · change c.Œ u g ý ý=0
     simp [Œ,de₁,ý,prod,Ἶ,c.Ň,show g.1 1=0 from g.2,u.1.2.1]
 · intro h
   have À : ἐ v.1.val=0:=ó (fun a : ē G × ï↦a.1.val) h
   have Á : Ἵ v.1.val=0:=ó Prod.snd (show c.𝒦 v=0 from h)
   obtain ⟨_,Ä,Å⟩:=c.VO (c.jS v) (c.wf v)
   rw [À,Á] at Å
   have Â (x y : G×ï) : c.Λ v.1.val x y=c.ὦ v.1.val x.1 y.1:=by
     simpa [Ć] using congrFun (congrFun Å x) y
   let g : Ξ G:=⟨fun x↦v.1.val ý (ñ x),v.1.2.2 _⟩
   let u : ğ G:=⟨⟨c.ὦ v.1.val,Ä⟩,by
     funext x y z
     have h:=(c.ℇ v.1.val (ñ x) (ñ y) (ñ z)).trans (Ą (Ą (Ą v.2 (ñ x)) (ñ y)) (ñ z))
     change c.de₂ (c.Λ v.1.val) (ñ x) (ñ y) (ñ z)=0 at h
     change ĭ (c.ὦ v.1.val) x y z=0
     simpa only [de₂,Â,ñ,prod,ĭ] using h⟩
   refine ⟨(u,g),?_⟩
   apply ö;apply ö;funext x y
   change c.ὦ v.1.val x.1 y.1+c.de₁ (ὥ v.1.val) x y=v.1.val x y
   have Ã:=Â x y
   dsimp [Λ] at Ã
   linear_combination (Ħ (c.de₁ (ὥ v.1.val) x y))-Ã
lemma Z7 [ò G] :
   finrank ï (ğ c.ú)=finrank ï (ğ G) +
     finrank ï (Ξ G)+finrank ï ((Ο c).ker):=by
 have h:=τ (c.𝒦)
 rw [c.Y0,←c.Kv,Ὺ c.Xn,𝖈] at h
 omega
end ì
end
open ì
section
variable (G : Type*) [ð G]
def ŕ : Ξ G →ₗ[ï] ğ G :=
 (YS G).codRestrict _ (fun g↦by
   funext x y z
   change (g.1 z+g.1 (y*z)+g.1 y)+(g.1 z+g.1 ((x*y)*z)+g.1 (x*y))+
     (g.1 (y*z)+g.1 (x*(y*z))+g.1 x)+(g.1 y+g.1 (x*y)+g.1 x)=0
   rw [mul_assoc]
   ring_nf; simp [ç])
abbrev ÿ:=(ğ G) ⧸ (ŕ G).range
abbrev Đ:=finrank ï (ÿ G)
abbrev Ρ:=finrank ï (ē G)
def XE : ((ŕ G).ker) ≃ₗ[ï] (ē G) where
 toFun g:=⟨g.1.val,fun x y↦by
   have h:=ó (fun a : ğ G↦a.1.val x y) g.2
   change g.1.val y+g.1.val (x*y)+g.1.val x=0 at h
   linear_combination h-(Ħ (g.1.val y))-(Ħ (g.1.val x))⟩
 invFun a:=⟨⟨a.1,by change a.1 1=0; simpa using a.2 1 1⟩,by
   apply ö;apply ö;funext x y
   change a.1 y+a.1 (x*y)+a.1 x=0
   rw [a.2];ring_nf; simp [ç]⟩
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma 𝒧 [ò G] :
   Đ G+finrank ï (Ξ G)=finrank ï (ğ G)+Ρ G:=by
 have À:=((ŕ G).range).finrank_quotient_add_finrank
 have Á:=τ (ŕ G)
 rw [(XE G).finrank_eq] at Á
 change finrank ï (ÿ G)+finrank ï ((ŕ G).range)=finrank ï (ğ G) at À
 change finrank ï (ÿ G)+_=_+finrank ï (ē G)
 omega
lemma 𝒨 [ò G] : finrank ï (Ξ G)+1=card G:=by
 let _:=Ń G
 let f : (G→ï) →ₗ[ï] ï:=LinearMap.proj (1:G)
 have À : õ f:=fun x↦⟨fun _↦x,rfl⟩
 have Á : f.ker=Ξ G:=rfl
 have h:=τ f
 rw [Á,ℴ.mpr À,ⅇ,ῳ,𝓋] at h
 rw [é]
 exact (Ό ..).trans h
variable {G} (c : ì G)
def k1 : ē G →ₗ[ï] ē c.ú where
 toFun a:=⟨fun x↦a.1 x.1,fun x y↦a.2 x.1 y.1⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma Xh : è (k1 c):=by
 intro a b h;apply ö;funext x
 exact ó (fun f : ē c.ú↦f.1 (ñ x)) h
def ᾍ : Prop := ∀a : ē c.ú,a.1 ý=0
lemma QF (À : ᾍ c) : õ (k1 c):=by
 intro a
 have Á (x : G) (j : ï) : a.1 ((x,j) : G×ï)=a.1 (ñ x):=by
   rcases ϑ j with rfl|rfl
   · rfl
   · have h:=a.2 (ý : c.ú) (ñ x)
     have Â : c.prod ý (ñ x)=(x,1):=by simp [prod,ý,ñ,c.Ň]
     change a.1 (c.prod ý (ñ x))=_ at h
     rwa [Â,À,ň] at h
 have Ã (x y : G) : a.1 (ñ (x*y))=a.1 (ñ x)+a.1 (ñ y):=by
   have h:=a.2 (ñ x) (ñ y)
   change a.1 (c.prod (ñ x) (ñ y))=_ at h
   simpa only [ñ,prod,ň,Á] using h
 refine ⟨⟨fun x↦a.1 (ñ x),Ã⟩,?_⟩
 apply ö;funext x
 exact (Á x.1 x.2).symm
lemma Km (À : ᾍ c) : Ρ c.ú=Ρ G :=
 (LinearEquiv.ofBijective (k1 c) ⟨Xh c,QF c À⟩).finrank_eq.symm
end
section
variable {V W : Type*} [ĺ V] [ĺ W]
structure ë (B : V →+ V →+ W) where
 ñ : V
 ă : W
namespace ë
variable {B : V →+ V →+ W}
lemma ext {x y : ë B} (hb : x.ñ=y.ñ) (hf : x.ă=y.ă) : x=y:=by
 cases x
 cases y
 congr
instance : Mul (ë B) :=
 ⟨fun x y↦⟨x.ñ+y.ñ,x.ă+y.ă+B x.ñ y.ñ⟩⟩
instance : One (ë B):=⟨⟨0,0⟩⟩
instance : Inv (ë B) :=
 ⟨fun x↦⟨-x.ñ,-x.ă+B x.ñ x.ñ⟩⟩
@[simp] theorem Yc (x y : ë B) :
 (x*y).ñ=x.ñ+y.ñ:=rfl
@[simp] theorem Vy (x y : ë B) :
 (x*y).ă=x.ă+y.ă+B x.ñ y.ñ:=rfl
@[simp] theorem inv_base (x : ë B) : (x⁻¹).ñ = -x.ñ:=rfl
@[simp] theorem zcq (x : ë B) :
 (x⁻¹).ă = -x.ă+B x.ñ x.ñ:=rfl
@[simp] theorem zbo : (1 : ë B).ñ=0:=rfl
@[simp] theorem zaE : (1 : ë B).ă=0:=rfl
instance : ð (ë B) where
 mul_assoc x y z:=by
   apply ë.ext <;> simp [map_add] <;> abel
 one_mul x:=by
   apply ë.ext <;> simp
 mul_one x:=by
   apply ë.ext <;> simp
 inv_mul_cancel x:=by
   apply ë.ext <;> simp
def ϶ (B : V →+ V →+ W) : ë B →* Ċ V where
 toFun x:=ofAdd x.ñ
 map_mul' _ _:=rfl
 map_one' := rfl
def ℈ (B : V →+ V →+ W) : ë B ≃ V × W where
 toFun x:=(x.ñ,x.ă)
 invFun x:=⟨x.1,x.2⟩
 left_inv _:=rfl
 right_inv _:=rfl
lemma ῄ (B : V →+ V →+ W) :
   card (ë B)=card V*card W:=by
 rw [Ķ (℈ B),Š]
lemma ℉ (x y : ë B) :
   ⁅x,y⁆ = ⟨0,B x.ñ y.ñ - B y.ñ x.ñ⟩:=by
 rw [ὓ]
 apply ë.ext <;> simp [map_add,map_neg]
 abel
lemma wR (w : W) :
   (⟨0,w⟩ : ë B) ∈ center (ë B):=by
 rw [Subgroup.mem_center_iff]
 intro y
 apply ë.ext <;> simp
 abel
variable {V' W' : Type*} [ĺ V'] [ĺ W'] {C : V' →+ V' →+ W'}
end ë
end
lemma ῐ (d : ℕ) :
   card ((i : î d) × î i.1)=d*(d - 1) / 2:=by
 rw [ϭ]
 simp only [Ĭ]
 exact (ℱ (fun i : ℕ ↦ i) d).trans (ῲ d)
section
open CategoryTheory
abbrev V (d : ℕ):=î d → ü 2
abbrev Ζ (d : ℕ):=(Σ i : î d,î i.1) ⊕ î d
abbrev P (d s : ℕ):=Ζ d → V s
variable {d s : ℕ}
def row : Ζ d → î d:=Sum.elim Sigma.fst id
def col : Ζ d → î d :=
 Sum.elim (fun h↦⟨h.2.val,h.2.isLt.trans h.1.isLt⟩) id
def Ć (a : P d s) : V d →+ V d →+ V s where
 toFun x :=
   { toFun:=fun y ↦ ∑ l,(x (row l)*y (col l)) • a l
     map_zero' := by simp
     map_add' := by
       intro y z
       simp only [⅃,Ἅ,add_smul,Ϫ] }
 map_zero' := by ext y; simp
 map_add' := by
   intro x y
   ext z
   simp [add_mul,add_smul,Ϫ]
abbrev G (a : P d s):=ë (Ć a)
instance (a : P d s) : ò (G a):=ᾂ _ (ë.℈ _).symm
end
section
variable {d s : ℕ}
lemma Kb (a b : P d s) : Ć (a+b)=Ć a+Ć b:=by
 apply ᾴ
 intro x
 apply ᾴ
 intro y
 change (∑ l,(x (row l)*y (col l)) • (a l+b l)) =
   (∑ l,(x (row l)*y (col l)) • a l) + ∑ l,(x (row l)*y (col l)) • b l
 simp only [smul_add,Ϫ]
lemma ὧ (v : V s) : v+v=0:=by
 ext i
 exact (show ∀ z : ü 2,z+z=0 by decide) (v i)
def KR (A B : V d →+ V d →+ V s) :
   ë (A+B.flip) ≃* ë (A+B) where
 toFun x:=⟨x.ñ,x.ă+B x.ñ x.ñ⟩
 invFun x:=⟨x.ñ,x.ă - B x.ñ x.ñ⟩
 left_inv x:=by
                  apply ë.ext; · rfl
                  exact 𝔓 _ _
 right_inv x:=by
                   apply ë.ext; · rfl
                   exact 𝓧 _ _
 map_mul' x y:=by
   apply ë.ext
   · rfl
   · change (x.ă+y.ă+(A x.ñ y.ñ+B y.ñ x.ñ)) +
       B (x.ñ+y.ñ) (x.ñ+y.ñ) =
       (x.ă+B x.ñ x.ñ)+(y.ă+B y.ñ y.ñ) +
         (A x.ñ y.ñ+B x.ñ y.ñ)
     simp only [map_add,ℳ]
     nth_rewrite 2 [← œ (B x.ñ y.ñ)]
     rw [← ὧ (B y.ñ x.ñ)]
     abel
def Vv (a b : P d s) :
   ë (Ć a+(Ć b).flip) ≃* G (a+b):=by
 unfold G
 rw [Kb]
 exact KR (Ć a) (Ć b)
def Ă (i : î d) : V d:=Pi.single i 1
lemma YW (l : Ζ d) : col l ≤ row l:=by
 rcases l with ⟨i,j⟩|i
 · exact j.isLt.le
 · exact ᾋ
lemma ß0 : è (fun l : Ζ d↦(row l,col l)):=by
 rintro (⟨i,j⟩|i) (⟨k,n⟩|k) h
 · obtain rfl : i=k:=ó Prod.fst h
   have À:=ó (fun p↦(p.2 : î d).val) h
   obtain rfl : j=n:=´ À
   rfl
 · have Á : i=k:=ó Prod.fst h
   have Â : j.1=k.1:=ó (fun p↦(p.2 : î d).val) h
   have hj:=j.isLt
   subst k
   omega
 · have Á : i=k:=ó Prod.fst h
   have Â : i.1=n.1:=ó (fun p↦(p.2 : î d).val) h
   have hn:=n.isLt
   subst i
   omega
 · obtain rfl : i=k:=ó Prod.fst h
   rfl
lemma ἑ (a : P d s) (l : Ζ d) :
   Ć a (Ă (row l)) (Ă (col l))=a l:=by
 change (∑ k,(Ă (row l) (row k)*Ă (col l) (col k)) • a k)=a l
 rw [𝔐 l]
 · simp [Ă]
 · intro k Á
   by_cases hr : row k=row l
   · have À : col k ≠ col l:=fun À↦Á (ß0 <| Ś hr À)
     simp [Ă,ἆ,À]
   · simp [Ă,ἆ,hr]
lemma ῑ (a : P d s) (i j : î d) (h : i < j) :
   Ć a (Ă i) (Ă j)=0:=by
 apply 𝖏
 intro l _
 by_cases hr : row l=i
 · have À : col l ≠ j:=by
     intro À
     have Á:=YW l
     rw [hr,À] at Á
     exact h.not_ge Á
   simp [Ă,ἆ,À]
 · simp [Ă,ἆ,hr]
lemma ZG {W : Type*} [ĺ W] (b c : V d →+ W)
   (h : ∀ i,b (Ă i)=c (Ă i)) : b=c:=by
 apply ᾴ
 intro x
 induction x using 𝓜 with
 | zero=>simp
 | add x y hx hy=>simp [hx,hy]
 | single i a =>
   have À : ∀ b : ü 2,b=0 ∨ b=1:=by decide
   rcases À a with rfl|rfl
   · simp
   · exact h i
def Ϸ (B : V d →+ V d →+ V s) : P d s:=fun l↦B (Ă (row l)) (Ă (col l))
def ϸ (B : V d →+ V d →+ V s) : P d s:=fun l ↦
 if row l=col l then 0 else B (Ă (col l)) (Ă (row l))
lemma XA (B : V d →+ V d →+ V s) :
   B=Ć (Ϸ B)+(Ć (ϸ B)).flip:=by
 apply ZG
 intro i
 apply ZG
 intro j
 change B (Ă i) (Ă j)=Ć (Ϸ B) (Ă i) (Ă j) +
   Ć (ϸ B) (Ă j) (Ă i)
 rcases Ὰ i j with ű | rfl | À
 · let l : Ζ d := .inl ⟨j,⟨i.1,ű⟩⟩
   rw [ῑ _ _ _ ű,ň]
   change _=Ć (ϸ B) (Ă (row l)) (Ă (col l))
   rw [ἑ]
   simp [ϸ,l,row,col,ne_of_gt ű]
 · let l : Ζ d := .inr i
   change _=Ć (Ϸ B) (Ă (row l)) (Ă (col l)) +
     Ć (ϸ B) (Ă (row l)) (Ă (col l))
   rw [ἑ,ἑ]
   simp [l,row,col,Ϸ,ϸ]
 · let l : Ζ d := .inl ⟨i,⟨j.1,À⟩⟩
   rw [ῑ _ _ _ À,œ]
   change _=Ć (Ϸ B) (Ă (row l)) (Ă (col l))
   rw [ἑ]
   rfl
def jg (B : V d →+ V d →+ V s) :
   ë B ≃* G (Ϸ B+ϸ B):=by
 let À {b c : V d →+ V d →+ V s} (h : b=c) : ë b ≃* ë c:=h ▸ MulEquiv.refl _
 apply (À (XA B)).trans
 exact Vv _ _
end
section
structure í (E : Type*) [ð E] (d s : ℕ) where
 Ē : Ċ (V s) →* E
 proj : E →* Ċ (V d)
 ῌ : è Ē
 VP : õ proj
 ℄ : proj.ker=Ē.range
 ż : ∀ v : Ċ (V s),∀ x : E,Commute (Ē v) x
namespace í
variable {E : Type*} [ð E] {d s : ℕ} (S : í E d s)
def Ģ (w : V s) : E:=S.Ē (ofAdd w)
def ñ (x : E) : V d:=(S.proj x).toAdd
@[simp] lemma ß1 : S.Ģ 0=1:=S.Ē.map_one
@[simp] lemma Wm (a b : V s) : S.Ģ (a+b)=S.Ģ a*S.Ģ b:=S.Ē.map_mul ..
@[simp] lemma 𝖟 : S.ñ 1=0:=congrArg toAdd S.proj.map_one
@[simp] lemma Ks (x y : E) : S.ñ (x*y)=S.ñ x+S.ñ y :=
 ó toAdd (S.proj.map_mul ..)
lemma 𝒩 (v : V s) (x : E) : Commute (S.Ģ v) x:=S.ż _ _
lemma ß2 : è S.Ģ:=fun _ _ h↦ó toAdd (S.ῌ h)
lemma ß3 (v : V s) : S.ñ (S.Ģ v)=0:=by
 change S.Ģ v ∈ S.proj.ker
 rw [S.℄]
 exact ⟨_,rfl⟩
lemma 𝔏 {x : E} (À : S.ñ x=0) : ∃ w : V s,S.Ģ w=x:=by
 change x ∈ S.proj.ker at À
 rw [S.℄] at À
 exact À
lemma ὤ : õ S.ñ:=fun w↦S.VP (ofAdd w)
lemma QV (x : E) : ∃ w,S.Ģ w=x*x:=by
 apply S.𝔏
 rw [Ks,ὧ]
end í
end
lemma ϣ {G : Type*} [ð G] [ò G] {d : ℕ}
   (h : ∀ x : G,x*x=1) (À : card G=2^d) :
   ĥ (G ≃* Ċ (V d)):=by
 have Á (x : G) : x⁻¹=x:=ᾭ (h x)
 let _ : Ϡ G:={ ‹ð G› with
   mul_comm:=fun x y↦by
     calc x*y=(x*y)⁻¹ := (Á _).symm
          _=y*x:=by rw [ᾈ,Á,Á] }
 let _ : Ł (ü 2) (Ľ G):=AddCommGroup.zmodModule (fun x↦by
   rw [ⅉ]
   exact h x.toMul)
 let _ : Κ (Ľ G):=Ń _
 have Â:=Ἧ (K:=ü 2) (V:=Ľ G)
 rw [← é,Ἰ] at Â
 change card G=2^finrank (ü 2) (Ľ G) at Â
 rw [À] at Â
 have Ã : finrank (ü 2) (Ľ G)=d :=
   ᾮ (by decide : 2 ≤ 2) Â.symm
 let e:=(Module.finBasisOfFinrankEq (ü 2) (Ľ G) Ã).equivFun
 exact ⟨e.toAddEquiv.toMultiplicativeRight⟩
def Kp {G : Type*} [ð G] (H : Ā G) [H.Normal] {d s : ℕ}
   (À : H ≤ center G) (h : H ≃* Ċ (V s))
   (q : G ⧸ H ≃* Ċ (V d)) : í G d s where
 Ē:=H.subtype.comp h.symm.toMonoidHom
 proj:=q.toMonoidHom.comp (ą H)
 ῌ:=῰.comp h.symm.injective
 VP:=q.surjective.comp (ď H)
 ℄:=by
   ext x
   constructor
   · intro Ã
     change q ((ą H) x)=1 at Ã
     have Á : x ∈ H:=(ī x).mp (q.injective (Ã.trans q.map_one.symm))
     exact ⟨h ⟨x,Á⟩,by simp⟩
   · rintro ⟨w,rfl⟩
     simp
 ż v x:=by
   have Â:=à (À (h.symm v).2) x
   exact Â.symm
section
namespace í
open CategoryTheory
variable {E : Type*} [ð E] {d s : ℕ}
variable (S : í E d s) (σ : V d → E) (B : V d →+ V d →+ V s)
variable (hπ : ∀ x,S.ñ (σ x)=x)
variable (hmul : ∀ x y,σ x * σ y=S.Ģ (B x y) * σ (x+y))
include hmul in
lemma X0 : σ 0=1:=by
 have À:=hmul 0 0
 simp only [map_zero,S.ß1,one_mul,ň] at À
 exact 𝓣 (b := σ 0) (À.trans (one_mul _).symm)
include hπ in
lemma Ku (z : E) : ∃ w,S.Ģ w * σ (S.ñ z)=z:=by
 have À : S.ñ (z*(σ (S.ñ z))⁻¹)=0:=by
   change (S.proj (z*(σ (S.ñ z))⁻¹)).toAdd=0
   rw [ù,map_inv]
   change S.ñ z + -S.ñ (σ (S.ñ z))=0
   rw [hπ,add_neg_cancel]
 obtain ⟨w,Á⟩:=S.𝔏 À
 exact ⟨w,by rw [Á,mul_assoc,inv_mul_cancel,mul_one]⟩
def ß4 : ë B →* E where
 toFun z:=S.Ģ z.ă * σ z.ñ
 map_one' := by simp [X0 S σ B hmul]
 map_mul' x y:=by
   change S.Ģ (x.ă+y.ă+B x.ñ y.ñ)*σ (x.ñ+y.ñ)=_
   rw [S.Wm,S.Wm,mul_assoc,mul_assoc,← hmul]
   rw [mul_assoc,(S.𝒩 y.ă (σ x.ñ)).symm.left_comm]
def Wy : ë B ≃* E:=by
 apply ἃ (ß4 S σ B hmul)
 constructor
 · rintro ⟨u,w⟩ ⟨v,t⟩ h
   change S.Ģ w * σ u=S.Ģ t * σ v at h
   have À:=ó S.ñ h
   simp only [S.Ks,S.ß3,ň,hπ] at À
   subst v
   obtain rfl:=S.ß2 (𝓣 h)
   rfl
 · intro z
   obtain ⟨w,Á⟩:=S.Ku σ hπ z
   exact ⟨⟨S.ñ z,w⟩,Á⟩
end í
end
namespace í
lemma Zd {E : Type*} [ð E] {d s : ℕ} (S : í E d s) (g : E) :
   ∃ h : E →* Ċ (V s),(∀ x,g*x=S.Ģ (h x).toAdd*x*g) ∧
     (∀ w,h (S.Ģ w)=1):=by
 have À (x : E) : ⁅g,x⁆ ∈ S.Ē.range:=by
   rw [← S.℄]
   change S.proj ⁅g,x⁆ = 1
   simpa only [ŋ] using
     (ŏ.mpr (὜ (S.proj g) (S.proj x)))
 choose c he using À
 have ż (x y : E) : Commute ⁅g,x⁆ y:=he x ▸ S.ż (c x) y
 let h : E →* Ċ (V s):={
   toFun:=c
   map_one' := S.ῌ (by rw [he,𝔃,S.Ē.map_one])
   map_mul' := fun x y↦S.ῌ (by
     rw [he,S.Ē.map_mul,he,he,ῧ]
     rw [mul_assoc ⁅g,x⁆ x,(ż y x).symm.eq,← mul_assoc,Ź]) }
 refine ⟨h,?_,?_⟩
 · intro x
   change g*x=S.Ē (c x)*x*g
   rw [he,ὓ]
   group
 · intro w
   apply S.ῌ
   change S.Ē (c (S.Ģ w))=S.Ē 1
   rw [he,S.Ē.map_one]
   exact (S.𝒩 w g).symm.commutator_eq
end í
section
namespace í
variable {E : Type*} [ð E] {d s : ℕ} (S : í E d s)
structure ℊ where
 ϳ : V d → E
 ῆ : V d →+ V d →+ V s
 𝒢 : ϳ 0=1
 ℅ : ∀ x y,ϳ x*ϳ y=S.Ģ (ῆ x y)*ϳ (x+y)
lemma J2 (b : ü 2) : b=0 ∨ b=1 :=
 (show ∀ b : ü 2,b=0 ∨ b=1 by decide) b
def Ϲ (g : E) (b : ü 2) : E:=if b=1 then g else 1
lemma WV (g : E) (z : V s) (À : S.Ģ z=g*g) (a b : ü 2) :
   Ϲ g a*Ϲ g b=S.Ģ ((a*b) • z)*Ϲ g (a+b):=by
 rcases J2 a with rfl|rfl <;> rcases J2 b with rfl|rfl <;>
   simp [Ϲ,show (1+1 : ü 2)=0 by decide,À]
lemma ß5 (g y : E) (v : V s) (h : g*y=S.Ģ v*y*g) (u : ü 2) :
   Ϲ g u*y=S.Ģ (u • v)*y*Ϲ g u:=by
 rcases J2 u with rfl|rfl <;> simp [Ϲ,h]
lemma Jd (x b y b' X B : E) (a c z : V s)
   (À : x*y=S.Ģ a*X)
   (Á : b*y=S.Ģ c*y*b)
   (Â : b*b' = S.Ģ z*B) :
   (x*b)*(y*b')=S.Ģ (a+c+z)*(X*B):=by
 calc
   _=x*(b*y)*b' := by group
   _=(x*S.Ģ c)*(y*(b*b')):=by rw [Á]; group
   _=S.Ģ c*((x*y)*(b*b')):=by rw [←(S.𝒩 c x).eq]; group
   _=S.Ģ c*((S.Ģ a*X)*(S.Ģ z*B)):=by rw [À,Â]
   _=S.Ģ c*(S.Ģ a*(X*S.Ģ z)*B):=by group
   _=S.Ģ (c+a+z)*(X*B):=by rw [←(S.𝒩 z X).eq]; simp [mul_assoc]
   _=_:=by rw [add_comm c a]
def KQ (i : î d) (L : V d →+ V s) (z : V s) : V d →+ V d →+ V s where
 toFun x :=
   { toFun:=fun y↦x i • L y+(x i*y i) • z
     map_zero' := by simp
     map_add' := by intro a b; simp [map_add,smul_add,Ἅ,add_smul]; abel }
 map_zero' := by apply ᾴ; intro x; simp
 map_add' := by
   intro x y
   apply ᾴ
   intro v
   simp [add_mul,add_smul]
   abel
def Y4 (C : ℊ S) (h : E →* Ċ (V s))
   (À : ∀ w,h (S.Ģ w)=1) : V d →+ V s where
 toFun x:=(h (C.ϳ x)).toAdd
 map_zero' := by rw [C.𝒢,map_one]; rfl
 map_add' x y:=by
   have Á:=ó h (C.℅ x y)
   rw [ù,ù,À,one_mul] at Á
   exact ó toAdd Á.symm
def 𝕶 (C : ℊ S) (g : E) (i : î d) : ℊ S:=by
 let z:=Classical.choose (S.QV g)
 have À : S.Ģ z=g*g:=𝕷 (S.QV g)
 let h:=Classical.choose (S.Zd g)
 have Á:=𝕷 (S.Zd g)
 let L:=S.Y4 C h Á.2
 exact
   { ϳ:=fun x↦C.ϳ x*Ϲ g (x i)
     ῆ:=C.ῆ+KQ i L z
     𝒢:=by simp [C.𝒢,Ϲ]
     ℅:=by
       intro x y
       exact S.Jd _ _ _ _ _ _ (C.ῆ x y) (x i • L y) ((x i*y i) • z)
         (C.℅ x y) (S.ß5 g (C.ϳ y) (L y) (Á.1 _) (x i))
         (S.WV g z À (x i) (y i)) |>.trans (by
           congr 2
           exact add_assoc _ _ _) }
def ZO : ℊ S where
 ϳ _:=1
 ῆ:=0
 𝒢:=rfl
 ℅ x y:=by change 1*1=S.Ģ 0*1; simp
lemma Yl (g : E) (i : î d) (À : S.ñ g=Ă i) (b : ü 2) :
   S.ñ (Ϲ g b)=Pi.single i b:=by
 rcases (show ∀ z : ü 2,z=0 ∨ z=1 by decide) b with rfl|rfl <;>
   simp [Ϲ,Ă,À]
lemma WE (I : į (î d)) :
   ∃ C : ℊ S,∀ x,S.ñ (C.ϳ x) = ∑ i ∈ I,Pi.single i (x i):=by
 induction I using Finset.induction_on with
 | empty=>exact ⟨S.ZO,fun x↦by simp [ZO]⟩
 | insert i I hi ih =>
   obtain ⟨C,À⟩:=ih
   obtain ⟨g,Á⟩:=S.ὤ (Ă i)
   refine ⟨S.𝕶 C g i,?_⟩
   intro x
   change S.ñ (C.ϳ x*Ϲ g (x i))=_
   rw [S.Ks,À,S.Yl g i Á,𝔝 hi,add_comm]
lemma jm :
   ∃ (σ : V d → E) (B : V d →+ V d →+ V s),
     (∀ x,S.ñ (σ x)=x) ∧ (∀ x y,σ x * σ y=S.Ģ (B x y) * σ (x+y)):=by
 obtain ⟨C,À⟩:=S.WE univ
 refine ⟨C.ϳ,C.ῆ,?_,C.℅⟩
 intro x
 exact (À x).trans (Finset.univ_sum_single x)
end í
end
section
open CategoryTheory
def ô (E : Type*) [ð E] : Ā E :=
 closure (range fun x : E↦x*x)
end
lemma YD : frattini (Ċ (ü 2)) = ⊥ := by
 let _ : Fact (card (Ċ (ü 2))).Prime:=⟨by
   change (card (ü 2)).Prime
   rw [Ĩ]
   decide⟩
 apply ť _ bot_le
 apply frattini_le_coatom
 refine ⟨bot_ne_top,?_⟩
 intro H h
 exact H.eq_bot_or_eq_top_of_prime_card.resolve_left (ne_of_gt h)
instance zat {E : Type*} [ð E] : (ô E).Normal:=by
 apply Subgroup.normalizer_eq_top_iff.mp
 apply Ἂ
 apply Subgroup.le_normalizer_closure_iff.mpr
 rintro h _ _ ⟨g,rfl⟩
 apply Ĥ
 exact ⟨h*g*h⁻¹,by group⟩
lemma 𝒪 {E : Type*} [ð E] [ò E] : frattini E ≤ ô E:=by
 let K:=ô E
 let π := ą K
 have À (x : E ⧸ K) : x*x=1:=by
   obtain ⟨y,rfl⟩:=ď K x
   rw [← ù]
   exact (ī _).mpr (Ĥ ⟨y,rfl⟩)
 have Á : ϰ 2 (E ⧸ K):=fun x↦⟨1,by rw [pow_one,Ű]; exact À x⟩
 obtain ⟨n,Æ⟩:=Á.exists_card_eq
 obtain ⟨e⟩:=ϣ À Æ
 intro x Å
 apply (ī x).mp
 apply e.injective
 rw [map_one]
 have Â (i : î n) :
     ((e (π x)).toAdd i)=0:=by
   let f : Ċ (V n) →* Ċ (ü 2) :=
     { toFun:=fun v↦ofAdd (v.toAdd i)
       map_mul' := fun _ _↦rfl
       map_one' := rfl }
   have Ã : õ f:=fun v↦⟨ofAdd (fun _↦v.toAdd),rfl⟩
   let ψ := f.comp (e.toMonoidHom.comp π)
   have hφ : õ ψ := Ã.comp (e.surjective.comp (ď K))
   have Ä:=(K hφ) Å
   rw [YD] at Ä
   exact ó toAdd (ὗ.mp Ä)
 exact ó ofAdd (funext Â)
lemma y8 {G : Type*} [ð G] [ò G] {p m : ℕ} [Fact p.Prime]
   (À : card G=p^m) (H : Ā G) (Á : IsCoatom H) : H.index=p:=by
 let Â:=(Fact.out : p.Prime)
 have Ã:=Α À
 obtain ⟨h,È⟩:=(Ã.to_subgroup H).exists_card_eq
 have h4 : h < m:=by
   have Ä:=lt_of_le_of_ne (H.card_le_card_group) (fun Ç↦Á.1 (H.eq_top_of_card_eq Ç))
   rw [È,À] at Ä
   exact lt_of_not_ge (fun Ë↦Ä.not_ge (𝖖 Â.pos Ë))
 obtain ⟨J,É,Ê⟩:=Sylow.exists_subgroup_card_pow_succ (G:=G)
   (À ▸ pow_dvd_pow p (show h+1 ≤ m by omega)) È
 have Å : H ≠ J:=by
   intro Ç
   rw [← Ç,È] at É
   exact (𝓙 Â.one_lt (Nat.lt_succ_self h)).ne É
 have Æ:=H.index_mul_card
 rw [(Á.2 J (lt_of_le_of_ne Ê Å)),ὕ] at É
 rw [É,È,ϊ,ř (p^h) p] at Æ
 exact 𝕚 (Nat.pow_pos Â.pos) Æ
lemma ᾎ {G : Type*} [ð G] [ò G] {m : ℕ}
   (À : card G=2^m) :
   closure (range (fun z : G↦z*z)) ≤ frattini G:=by
 simp only [frattini,Order.radical,le_iInf_iff]
 intro H Á
 apply (ı _).mpr
 rintro _ ⟨z,rfl⟩
 exact H.mul_self_mem_of_index_two (y8 À H Á) z
section
open CategoryTheory
lemma ϒ {G : Type*} [ð G] [ò G] {m : ℕ}
   (h : card G=2^m) : frattini G=ô G :=
 ť 𝒪 (ᾎ h)
end
section
variable {G : Type*} [ð G] (c : ì G)
def ῒ : (ē G) →ₗ[ï] (ő G ⧸ ě G) :=
 (Ο c).comp (LinearMap.inl ï _ _)
abbrev ᾏ:=(ῒ c).ker
def ᾐ : (Ο c).ker →ₗ[ï] ï :=
 (LinearMap.snd ï _ _).comp ((Ο c).ker).subtype
def ἠ:=finrank ï ((ᾐ c).range)
lemma J4 : ἠ c ≤ 1 :=
 (ᾲ ((ᾐ c).range)).trans_eq (ῳ ..)
def ß6 : ᾏ c ≃ₗ[ï] ((ᾐ c).ker) where
 toFun a:=⟨⟨(a.1,0),a.2⟩,rfl⟩
 invFun p:=⟨p.1.val.1,by
   have À : p.1.val.2=0:=p.2
   change Ο c (p.1.val.1,0)=0
   rw [←À];exact p.1.2⟩
 left_inv _:=rfl
 right_inv p:=by
   apply ö;apply ö
   exact Ś rfl (show p.1.val.2=0 from p.2).symm
 map_add' _ _:=by rfl
 map_smul' _ _:=by rfl
lemma QA [ò G] :
   finrank ï ((Ο c).ker) =
     finrank ï (ᾏ c)+ἠ c:=by
 have h:=τ (ᾐ c)
 rw [←(ß6 c).finrank_eq] at h
 exact h.symm.trans (Ό ..)
lemma YU [ò G] (À : ᾍ c) :
   Đ c.ú+1=Đ G+finrank ï ((Ο c).ker):=by
 have Á := 𝒧 c.ú
 have h2 := 𝒧 G
 have h4 := c.Z7
 have Â := 𝒨 c.ú
 have h3 := 𝒨 G
 rw [c.𝓻] at Â
 rw [Km c À] at Á
 omega
lemma wc [ò G] (À : ᾍ c) :
   Đ c.ú+1=Đ G+finrank ï (ᾏ c)+ἠ c ∧
     finrank ï ((Ο c).range)+Đ c.ú=Ρ G+Đ G:=by
 have h:=YU c À
 have h' := Zi c
 refine ⟨by rw [h,QA,ῶ],?_⟩
 change _=finrank ï (ē G)+Đ G
 omega
lemma Zq [ò G] (h : (ý : c.ú) ∈ frattini c.ú) : ᾍ c:=by
 intro a
 let f : c.ú →* Ċ ï:={
   toFun:=fun x↦ofAdd (a.1 x)
   map_one' := by change a.1 1=0; simpa using a.2 1 1
   map_mul' := fun x y↦a.2 x y }
 have À : ô c.ú ≤ f.ker:=by
   apply (ı _).mpr
   rintro _ ⟨x,rfl⟩
   change a.1 (x*x)=0
   rw [a.2,Ħ]
 exact À (𝒪 h)
end
section
variable {G H J : Type*} [ð G] [ð H] [ð J]
def Kh (f : H→*G) : ő G →ₗ[ï] ő H where
 toFun θ x y z := θ (f x) (f y) (f z)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def QX (f : H→*G) : ῎ G →ₗ[ï] ῎ H where
 toFun u:=⟨fun x y↦u.1 (f x) (f y),⟨fun x↦by change u.1 (f 1) (f x)=0;rw [map_one]; exact u.2.1 _,fun y↦by change u.1 (f y) (f 1)=0;rw [map_one];exact u.2.2 _⟩⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def Į (f : H→*G) : (ő G ⧸ ě G) →ₗ[ï] (ő H ⧸ ě H) :=
 (ě G).mapQ (ě H) (Kh f) (by
   rintro _ ⟨u,rfl⟩
   refine ⟨QX f u,?_⟩
   funext x y z
   change u.1 (f y) (f z)+u.1 (f (x*y)) (f z)+u.1 (f x) (f (y*z))+u.1 (f x) (f y)=_
   simp only [ù];rfl)
lemma kz (f : H→*G) (g : J→*H) : Į (f.comp g)=(Į g).comp (Į f):=by
 apply Ů
 intro θ
 induction θ using Ἦ with
 | _ θ => rfl
lemma jb (c : ì G) :
   (Ο c).range=(Į c.İ).ker:=by
 ext v
 induction v using Ἦ with
 | _ θ =>
   have À : ŗ (p:=ě G) θ ∈ (Į c.İ).ker ↔ c.𝓹 θ := by
     change ŗ (p:=ě c.ú) (Kh c.İ θ)=0 ↔ _
     rw [ύ]
     constructor
     · rintro ⟨F,h⟩
       exact ⟨F.val,F.property,fun x y z↦Ą (Ą (Ą h x) y) z⟩
     · rintro ⟨F,Å,h⟩
       exact ⟨⟨F,Å⟩,funext (fun x↦funext (fun y↦funext (fun z↦h x y z)))⟩
   rw [À]
   apply Iff.symm
   by_cases hn : 𝓷 θ
   · exact Jc c hn
   · apply iff_of_false
     · rintro ⟨F,Å,Æ⟩
       have Á (g:G×ï) : F (1,0) g=0:=Å.1 _
       have Â (g:G×ï) : F g (1,0)=0:=Å.2 _
       apply hn
       refine ⟨fun x y↦?_,fun x y↦?_,fun x y↦?_⟩
       · have h:=(Æ ĸ (ñ x) (ñ y)).symm
         simpa [de₂,prod,ĸ,ñ,c.Ň,Á,Ħ] using h
       · have h:=(Æ (ñ x) ĸ (ñ y)).symm
         simpa [de₂,prod,ĸ,ñ,c.Ň,c.Ŧ,Á,Â,Ħ] using h
       · have h:=(Æ (ñ x) (ñ y) ĸ).symm
         simpa [de₂,prod,ĸ,ñ,c.Ŧ,Â,Ħ] using h
     · rintro ⟨p,Ç⟩
       change ŗ (p:=ě G) (𝓺 c p)=ŗ θ at Ç
       obtain ⟨u,È⟩:=(Ἐ (ě G)).mp Ç
       have Ã (x y z : G) : θ x y z=ĭ u.1 x y z+p.1.val x*c.1 y z+p.2*c.Ν x y z:=by
         have h:=Ą (Ą (Ą È x) y) z
         change ĭ u.1 x y z=p.1.val x*c.1 y z+p.2*c.Ν x y z-θ x y z at h
         linear_combination (norm:=(ring_nf; simp [ç])) h
       have Ä : p.1.val 1=0:=by simpa using p.1.2 1 1
       apply hn
       refine ⟨fun x y↦?_,fun x y↦?_,fun x y↦?_⟩ <;>
         rw [Ã] <;> simp [ĭ,Ν,c.Ŧ,c.Ň,Ä,u.2.1,u.2.2,Ħ]
lemma Qt [ò G] (c : ì G) (À : ᾍ c) :
   finrank ï ((Į c.İ).ker)+Đ c.ú=Ρ G+Đ G:=by
 rw [←jb c]
 exact (wc c À).2
end
section
variable {A : Type*} [Ϡ A]
def Ὠ (θ : ő A) (x y z : A) : ï :=
 θ x y z+θ x z y+θ y x z+θ y z x+θ z x y+θ z y x
lemma kF (u : Ő A) (x y z : A) : Ὠ (ĭ u) x y z=0:=by
 simp only [Ὠ,ĭ,὜ y x,὜ z x,὜ z y]
 ring_nf; simp [ç]
def yB {I : Type*} (e : I → A) : (ő A ⧸ ě A) →ₗ[ï] (I→I→I→ï) :=
 (ě A).liftQ ({
   toFun:=fun θ i j k↦Ὠ θ (e i) (e j) (e k)
   map_add' := by intro θ σ;funext i j k;dsimp [Ὠ];abel
   map_smul' := by intro r θ;funext i j k;dsimp [Ὠ];ring
   } : ő A →ₗ[ï] (I→I→I→ï)) (by
   rintro _ ⟨u,rfl⟩
   funext i j k
   exact kF u.1 _ _ _)
def ᾑ {X : Type*} (À : Ἇ X) (u : Ő X) (x y z : X) : ï:=À x*u y z
def 𝒬 {I : Type*} (À : I→ï) (B : I→I→ï) (i j k : I) : ï :=
 À i*B j k+À j*B i k+À k*B i j
def ΐ {X : Type*} (u : Ő X) (x y : X):=u x y+u y x
lemma Vo {I : Type*} (e : I→A) (À : Ἇ A) (u : Ő A) :
   yB e ((ě A).mkQ (ᾑ À u)) =
     𝒬 (fun i↦À (e i)) (fun i j↦ΐ u (e i) (e j)):=by
 funext i j k
 change Ὠ (ᾑ À u) (e i) (e j) (e k)=_
 dsimp [Ὠ,ΐ,ᾑ,𝒬]
 ring
variable {Y : Type*} [ð Y]
end
section
variable {E G : Type*} [ð E] [ð G]
lemma wy (F : E →* G) (Ĳ : õ F)
   (ż : F.ker ≤ center E) (À : card F.ker=2) :
   ∃ c : ì G,∃ e : E ≃* c.ú,∀ x,c.İ (e x)=F x:=by
 let i : Ċ ï ≃* F.ker:=mulEquivOfPrimeCardEq
   (by change card (ü 2)=2; simp) À
 let k (b : ï) : E:=i (.ofAdd b)
 have Á : k 0=1:=ó Ĝ i.map_one
 have Â (b d : ï) : k (b+d)=k b*k d:=ó Ĝ (i.map_mul (.ofAdd b) (.ofAdd d))
 have Ã : è k:=fun _ _ e↦ó toAdd (i.injective (ö e))
 have Ä (x : E) (b : ï) : x*k b=k b*x:=à (ż (i (.ofAdd b)).2) x
 let s (x : G) : E:=if x=1 then 1 else (Ĳ x).choose
 have Å : s 1=1:=if_pos rfl
 have Æ (x : G) : F (s x)=x:=by
   grind
 let X (x : G) (b : ï):=k b*s x
 have Ç (x : G) (b : ï) : F (X x b)=x:=by
   rw [F.map_mul,(show F (k b)=1 from (i (.ofAdd b)).2),Æ,one_mul]
 have È (x : G) : è (X x):=fun _ _ e↦Ã (𝓣 e)
 have É (u : E) : ∃ b,X (F u) b=u:=by
   let n : F.ker:=⟨u*(s (F u))⁻¹,by change F (_*_)=1; rw [F.map_mul,F.map_inv,Æ,ἇ]⟩
   refine ⟨(i.symm n).toAdd,?_⟩
   change (i (i.symm n) : E)*s (F u)=u
   rw [i.apply_symm_apply]
   exact ℸ u _
 have Ê (x y : G) : ∃ b,X (x*y) b=s x*s y:=by
   obtain ⟨b,Ñ⟩:=É (s x*s y)
   rw [F.map_mul,Æ,Æ] at Ñ
   exact ⟨b,Ñ⟩
 let f (x y : G):=(Ê x y).choose
 have Ë (x y : G) : X (x*y) (f x y)=s x*s y:=(Ê x y).choose_spec
 have Ì (x y : G) (b d : ï) : X x b*X y d=X (x*y) (b+d+f x y):=by
   change (k b*s x)*(k d*s y)=k (b+d+f x y)*s (x*y)
   rw [Â,Â,mul_assoc (k b*k d) (k (f x y)),← show X (x*y) (f x y)=k (f x y)*s (x*y) from rfl,Ë]
   rw [mul_assoc (k b) (s x),←mul_assoc (s x),Ä,mul_assoc,mul_assoc]
 have Í (x : G) : X x 0=s x:=by change k 0*s x=_;rw [Á,one_mul]
 let c : ì G:={
   val:=f
   Ň:=fun x↦È x (by simpa only [one_mul,Å,Í] using (Ë 1 x))
   Ŧ:=fun x↦È x (by simpa only [mul_one,Å,Í] using (Ë x 1))
   ὚:=fun x y z↦by
     have eq:=mul_assoc (X x 0) (X y 0) (X z 0)
     simp only [Ì,ň,œ,mul_assoc] at eq
     have Î:=È _ eq
     dsimp [ĭ]
     linear_combination (norm:=(ring_nf; simp [ç])) Î
 }
 let Ï : c.ú →* E:={
   toFun:=fun z↦X z.1 z.2
   map_one' := (Í 1).trans Å
   map_mul' := fun x y↦(Ì _ _ _ _).symm
 }
 have Ð : Function.Bijective Ï:=by
   constructor
   · rintro ⟨x,b⟩ ⟨y,d⟩ h
     have he:=(Ç x b).symm.trans ((ó F h).trans (Ç y d))
     subst y
     exact Ś rfl (È x h)
   · intro u
     obtain ⟨b,Ñ⟩:=É u
     exact ⟨((F u,b) : G×ï),Ñ⟩
 let e:=ἃ Ï Ð
 refine ⟨c,e.symm,fun x ↦ ?_⟩
 obtain ⟨u,rfl⟩:=e.surjective x
 rw [e.symm_apply_apply]
 exact (Ç u.1 u.2).symm
end
section
variable {E G H : Type*} [ð E] [ð G] [ð H]
def ŵ (f : E→*G) : ē G →ₗ[ï] ē E where
 toFun a:=⟨fun x↦a.1 (f x),fun x y↦by
   change a.1 (f (x*y))=a.1 (f x)+a.1 (f y)
   rw [ù,a.2]⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def ῔ (f : E→*G) : ğ G →ₗ[ï] ğ E where
 toFun u:=⟨QX f u.1,by
   funext x y z
   have h:=Ą (Ą (Ą u.2 (f x)) (f y)) (f z)
   change ĭ u.1.val (f x) (f y) (f z)=0 at h
   change u.1.val (f y) (f z)+u.1.val (f (x*y)) (f z)+u.1.val (f x) (f (y*z))+u.1.val (f x) (f y)=0
   simpa only [ù,ĭ] using h⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def ZK (i : E≃*G) : ē G ≃ₗ[ï] ē E :=
 𝕪 (ŵ i.toMonoidHom) (ŵ i.symm.toMonoidHom)
   (by ext a x;change a.1 (i.symm (i x))=a.1 x;rw [i.symm_apply_apply])
   (by ext a x;change a.1 (i (i.symm x))=a.1 x;rw [i.apply_symm_apply])
def YO (i : E≃*G) : ğ G ≃ₗ[ï] ğ E :=
 𝕪 (῔ i.toMonoidHom) (῔ i.symm.toMonoidHom)
   (by
       apply Ů; intro a;apply ö;apply ö;funext x y
       change a.1.val (i.symm (i x)) (i.symm (i y))=a.1.val x y
       rw [i.symm_apply_apply,i.symm_apply_apply])
   (by
       apply Ů; intro a;apply ö;apply ö;funext x y
       change a.1.val (i (i.symm x)) (i (i.symm y))=a.1.val x y
       rw [i.apply_symm_apply,i.apply_symm_apply])
lemma Q9 (i : E≃*G) : Ρ E=Ρ G:=(ZK i).finrank_eq.symm
lemma J1 [ò E] [ò G] (i : E≃*G) : Đ E=Đ G:=by
 have À := 𝒧 E
 have h3 := 𝒧 G
 have Á := 𝒨 E
 have h2 := 𝒨 G
 rw [Ķ i.toEquiv] at Á
 rw [Q9 i,←(YO i).finrank_eq] at À
 omega
lemma v3 (i : E≃*G) : è (Į i.toMonoidHom):=by
 have À : 𝕿 (Į i.symm.toMonoidHom) (Į i.toMonoidHom):=by
   intro x
   induction x using Ἦ with
   | _ x =>
     apply congrArg (ŗ (p:=ě G))
     funext a b c
     change x (i (i.symm a)) (i (i.symm b)) (i (i.symm c))=x a b c
     rw [i.apply_symm_apply,i.apply_symm_apply,i.apply_symm_apply]
 exact À.injective
lemma Vh [ò E] [ò G] (f : E→*G) (À : õ f)
   (ż : f.ker ≤ center E) (Á : card f.ker=2) (hΦ : f.ker ≤ frattini E) :
   finrank ï ((Į f).ker)+Đ E=Ρ G+Đ G ∧ Ρ E=Ρ G:=by
 obtain ⟨c,⟨i,Ç⟩⟩:=wy f À ż Á
 have Â : c.İ.comp i.toMonoidHom=f:=ń Ç
 have Ã : (ý:c.ú) ∈ frattini c.ú:=by
   obtain ⟨u,È⟩:=i.surjective (ý:c.ú)
   have Ä : u ∈ f.ker:=by
     rw [ᾳ,←Ç u,È];rfl
   have Å : i u∈frattini c.ú:=K (φ:=i.toMonoidHom) i.surjective (hΦ Ä)
   rwa [È] at Å
 have Æ:=Zq c Ã
 refine ⟨?_,(Q9 i).trans (Km c Æ)⟩
 rw [J1 i,←Â,kz,𝖑,ἲ.mpr (v3 i),𝖌]
 exact Qt c Æ
end
section
variable {E G : Type*} [ð E] [ð G]
def ĉ (f : E→*G) : ÿ G →ₗ[ï] ÿ E :=
 ((ŕ G).range).mapQ ((ŕ E).range) (῔ f) (by
   rintro _ ⟨u,rfl⟩
   refine ⟨⟨fun x↦u.1 (f x),by change u.1 (f 1)=0;rw [map_one];exact u.2⟩,?_⟩
   apply ö;apply ö
   funext x y
   change u.1 (f y)+u.1 (f (x*y))+u.1 (f x)=u.1 (f y)+u.1 (f x*f y)+u.1 (f x)
   rw [ù])
def ß7 (a : ē G) : ğ G →ₗ[ï] ő G where
 toFun u:=ᾑ a.1 u.1.val
 map_add' u v:=by funext x y z;change a.1 x*(u.1.val y z+v.1.val y z)=_;rw [Ἅ];rfl
 map_smul' k u:=by funext x y z;change a.1 x*(k*u.1.val y z)=k*(a.1 x*u.1.val y z);ring
def ō (a : ē G) : ÿ G →ₗ[ï] (ő G ⧸ ě G) :=
 ((ŕ G).range).mapQ (ě G) (ß7 a) (by
   rintro _ ⟨t,rfl⟩
   have À : a.1 1=0:=by simpa using a.2 1 1
   have Á : t.1 1=0:=t.2
   let u (x y : G) : ï:=a.1 x*t.1 y
   refine ⟨⟨u,⟨fun x↦by simp [u,À],fun x↦by simp [u,Á]⟩⟩,?_⟩
   funext x y z
   change ĭ u x y z=a.1 x*(t.1 z+t.1 (y*z)+t.1 y)
   dsimp [ĭ,u]
   rw [a.2]
   ring_nf; simp [ç])
lemma 𝒭 (f : E→*G) (a : ē G) (v : ÿ G) :
   Į f (ō a v)=ō (ŵ f a) (ĉ f v):=by
 induction v using Ἦ with
 | _ u=>rfl
lemma xZ (c : ì G) (a : ē G) :
   ō a (ŗ (⟨⟨c.1,⟨c.Ň,c.Ŧ⟩⟩,
     funext fun x↦funext fun y↦funext fun z↦c.὚ x y z⟩ : ğ G))=ῒ c a:=by
 apply congrArg (ŗ (p:=ě G))
 funext x y z
 change a.1 x*c.1 y z=a.1 x*c.1 y z+0*_
 simp
end
section
variable {G : Type*} [ð G] (c : ì G)
def ΢ : ÿ G:=ŗ (⟨⟨c.1,⟨c.Ň,c.Ŧ⟩⟩,
 funext fun x↦funext fun y↦funext fun z↦c.὚ x y z⟩ : ğ G)
lemma Zw (h : ΢ c≠0) : ᾍ c:=by
 intro a
 by_contra hn
 have À (x : G) (i : ï) : a.1 ((x,i) : G×ï)=a.1 (ñ x)+i:=by
   rcases ϑ i with rfl|rfl
   · simp [ñ]
   · have Á : c.prod (ñ x) ý=(x,1):=by simp [prod,ý,ñ,c.Ŧ]
     have À:=a.2 (ñ x) ý
     change a.1 (c.prod (ñ x) ý)=_ at À
     rwa [Á,((ϑ _).resolve_left hn)] at À
 apply h
 apply (ύ _).mpr
 let t : Ξ G:=⟨fun x↦a.1 (ñ x),by
   change a.1 (1:c.ú)=0
   simpa using a.2 1 1⟩
 refine ⟨t,?_⟩
 apply ö;apply ö;funext x y
 have Â:=a.2 (ñ x) (ñ y)
 change a.1 (c.prod (ñ x) (ñ y))=a.1 (ñ x)+a.1 (ñ y) at Â
 change a.1 ((x*y,0+0+c.1 x y) : G×ï)=a.1 (ñ x)+a.1 (ñ y) at Â
 rw [ň,ň,À] at Â
 change a.1 (ñ y)+a.1 (ñ (x*y))+a.1 (ñ x)=c.1 x y
 linear_combination (norm:=(ring_nf; simp [ç])) Â
def Ἷ : ő G ⧸ ě G:=(ě G).mkQ c.Ν
lemma k9 (a : ē G) (e : ï) :
   Ο c (a,e)=ῒ c a+e • Ἷ c:=by
 change (ě G).mkQ _=(ě G).mkQ _+e • (ě G).mkQ _
 rw [←map_smul,←map_add]
 congr 1
 funext x y z
 change a.1 x*c.1 y z+e*c.Ν x y z=(a.1 x*c.1 y z+0*c.Ν x y z)+e*c.Ν x y z
 simp
lemma Vn :
   ἠ c=1 ↔ Ἷ c ∈ (ῒ c).range:=by
 have À : (ᾐ c).range=⊤ ↔ (1:ï) ∈ (ᾐ c).range:=by
   constructor
   · intro h;rw [h];trivial
   · intro h;apply Ἂ;intro x _
     rcases ϑ x with rfl|rfl
     · exact 𝖕 _
     · exact h
 have Á : ἠ c=1 ↔ (ᾐ c).range=⊤ := by
   constructor
   · intro h;exact 𝕔 (h.trans (ῳ ..).symm)
   · intro h;rw [ἠ,h,ⅇ,ῳ]
 rw [Á,À]
 constructor
 · rintro ⟨p,Å⟩
   have Â : p.1.2=1:=Å
   refine ⟨p.1.1,?_⟩
   have Ã : Ο c (p.1.1,p.1.2)=0:=p.2
   rw [k9,Â,one_smul] at Ã
   have Ä : Ἷ c+Ἷ c=0:=by rw [←two_smul ï,show (2:ï)=0 by decide,ϡ]
   exact add_right_cancel (Ã.trans Ä.symm)
 · rintro ⟨a,Æ⟩
   refine ⟨⟨(a,1),?_⟩,rfl⟩
   change Ο c (a,1)=0
   rw [k9,one_smul,Æ,←two_smul ï,show (2:ï)=0 by decide,ϡ]
end
section
variable {G : Type*} [ð G]
def ì.JE (c : ì G) : ğ G :=
 ⟨⟨c.1,c.Ň,c.Ŧ⟩,by funext x y z; exact c.὚ x y z⟩
def ϋ (z : ğ G) : ì G :=
 ⟨z.1.val,z.1.2.1,z.1.2.2,
   fun x y w↦Ą (Ą (Ą z.2 x) y) w⟩
def YY (c h : ì G) (t : G → ï)
   (eq : ∀ x y,t y+t (x*y)+t x=c.1 x y - h.1 x y) : c.ú ≃* h.ú where
 toFun x:=(x.1,x.2+t x.1)
 invFun x:=(x.1,x.2+t x.1)
 left_inv x:=Ś rfl (by change x.2+t x.1+t x.1=x.2; rw [add_assoc,Ħ,œ])
 right_inv x:=Ś rfl (by change x.2+t x.1+t x.1=x.2; rw [add_assoc,Ħ,œ])
 map_mul' x y:=by
   change ((x.1*y.1,x.2+y.2+c.1 x.1 y.1+t (x.1*y.1)) : G × ï) =
     (x.1*y.1,(x.2+t x.1)+(y.2+t y.1)+h.1 x.1 y.1)
   congr 1
   linear_combination (norm:=(ring_nf; simp [ç])) -(eq x.1 y.1)
def ſ (x : ÿ G) : ì G :=
 ϋ ((Ŋ ((ŕ G).range)) x).choose
lemma wj (c : ì G) :
   ∃ x : ÿ G,∃ e : c.ú ≃* (ſ x).ú,
     ∀ g : c.ú,(ſ x).İ (e g)=c.İ g:=by
 let x : ÿ G:=ŗ c.JE
 let a:=((Ŋ ((ŕ G).range)) x).choose
 have h : (ŗ c.JE : ÿ G)=ŗ a :=
   ((Ŋ ((ŕ G).range)) x).choose_spec.symm
 obtain ⟨t,À⟩:=(Ἐ _).mp h
 have eq (y z : G) : t.1 z+t.1 (y*z)+t.1 y=c.1 y z - (ſ x).val y z :=
   ó (fun j : ğ G↦j.1.val y z) À
 exact ⟨x,YY c (ſ x) t.1 eq,fun _↦rfl⟩
end
section
variable {G E : Type*} [ð G] [ð E]
lemma Wt :
 ∀ a b c d A B C D : ï,a+b+c+d=0 → A+B+C+D=0 →
 a*A+b*B+c*C+d*D =
   (d+D)*(b+B)+(a+A)*(c+C)-(d*b+a*c+(D*B+A*C)):=by decide
def Ϥ (u v w : ï):=w+u*v+u*w+v*w
lemma JY :
 ∀ x y z xy yz xyz : ï,
   Ϥ y z yz+Ϥ xy z xyz+Ϥ x yz xyz+Ϥ x y xy =
   (y+xy+x)*(z+xyz+xy)+(z+yz+y)*(yz+xyz+x):=by decide
lemma VW (u : ï) : Ϥ 0 u u=0 ∧ Ϥ u 0 u=0 :=
 (show ∀u : ï,Ϥ 0 u u=0 ∧ Ϥ u 0 u=0 by decide) u
def Y9 (G : Type*) [ð G] : ğ G →ₗ[ï] (ő G ⧸ ě G) where
 toFun u:=Ἷ (ϋ u)
 map_add' u v:=by
   change ŗ _=ŗ _+ŗ _
   rw [←Submodule.Quotient.mk_add]
   apply (Ἐ _).mpr
   let F (x y : G):=u.1.val x y*v.1.val x y
   refine ⟨⟨F,⟨fun y↦by simp [F,u.1.2.1],fun x↦by simp [F,u.1.2.2]⟩⟩,?_⟩
   funext x y z
   have À:=(ϋ u).὚ x y z
   have Á:=(ϋ v).὚ x y z
   exact Wt _ _ _ _ _ _ _ _ À Á
 map_smul' k u:=by
   change Ἷ (ϋ (k • u))=k • Ἷ (ϋ u)
   rcases ϑ k with rfl|rfl
   · rw [ϡ,ϡ]
     apply (ύ _).mpr
     exact ⟨0,by funext x y z; change (0:ï)=0*0+0*0;simp⟩
   · rw [one_smul,one_smul]
def 𝓫 (G : Type*) [ð G] : ÿ G →ₗ[ï] (ő G ⧸ ě G) :=
 ((ŕ G).range).liftQ (Y9 G) (by
   rintro _ ⟨t,rfl⟩
   apply (ύ _).mpr
   let F (x y : G):=Ϥ (t.1 x) (t.1 y) (t.1 (x*y))
   have À : t.1 1=0:=t.2
   refine ⟨⟨F,⟨fun y↦by simpa only [F,À,one_mul] using (VW (t.1 y)).1,
     fun x↦by simpa only [F,À,mul_one] using (VW (t.1 x)).2⟩⟩,?_⟩
   funext x y z
   change Ϥ _ _ _+Ϥ _ _ (t.1 ((x*y)*z)) +
     Ϥ _ _ _+Ϥ _ _ _ =
     (t.1 y+t.1 (x*y)+t.1 x)*(t.1 z+t.1 ((x*y)*z)+t.1 (x*y))+
     (t.1 z+t.1 (y*z)+t.1 y)*(t.1 (y*z)+t.1 (x*(y*z))+t.1 x)
   rw [mul_assoc]
   exact JY ..)
lemma w7 (c : ì G) : 𝓫 G (΢ c)=Ἷ c:=rfl
end
abbrev ā (d : ℕ):=Ċ (î d → ï)
abbrev ℋ (d : ℕ):=Ζ d → ï
def ϓ {d : ℕ} (u : ℋ d) : P d 1:=fun l _↦u l
def ß8 {d : ℕ} (B : V d →+ V d →+ V 1) : ğ (ā d) :=
 ⟨⟨fun x y↦B x.toAdd y.toAdd 0,
   fun y↦by change B 0 y.toAdd 0=0; simp,
   fun x↦by change B x.toAdd 0 0=0; simp⟩,by
   funext x y z
   change B y.toAdd z.toAdd 0+B (x.toAdd+y.toAdd) z.toAdd 0+
     B x.toAdd (y.toAdd+z.toAdd) 0+B x.toAdd y.toAdd 0=0
   simp only [map_add,ℳ,⅃]
   ring_nf; simp [ç]⟩
def ᾒ (d : ℕ) : ℋ d →ₗ[ï] ğ (ā d) where
 toFun u:=ß8 (Ć (ϓ u))
 map_add' u v:=by
   apply ö;apply ö;funext x y
   change Ć (ϓ u+ϓ v) x.toAdd y.toAdd 0=_
   rw [Kb];rfl
 map_smul' a u:=by
   rcases ϑ a with rfl|rfl
   · simp only [ϡ,map_zero]
     apply ö; apply ö; funext x y
     change _root_.Ć (0: P d 1) x.toAdd y.toAdd 0=0
     simp [_root_.Ć]
   · simp
def ῕ (d : ℕ) : ℋ d →ₗ[ï] ÿ (ā d) :=
 ((ŕ (ā d)).range).mkQ.comp (ᾒ d)
lemma WR (d : ℕ) : è (῕ d):=by
 apply ἲ.mp
 apply ῀.mp
 intro u Â
 obtain ⟨g,Ã⟩:=(ύ _).mp (show ῕ d u=0 from Â)
 let C (x y : V d) : ï:=Ć (ϓ u) x y 0
 have eq (x y : V d) : g.1 (.ofAdd y)+g.1 (.ofAdd (x+y))+g.1 (.ofAdd x)=C x y :=
   ó (fun z : ğ (ā d)↦z.1.val (.ofAdd x) (.ofAdd y)) Ã
 have À (x y : V d) : C x y=C y x:=by
   rw [←eq,←eq y x,add_comm y x]
   abel
 have Á (x : V d) : C x x=0:=by
   rw [←eq,ὧ]
   rw [show g.1 (.ofAdd 0)=0 from g.2,œ,Ħ]
 funext l
 rcases l with p | i
 · let k:=(Sum.inl p : Ζ d)
   calc
     u (.inl p)=C (Ă (row k)) (Ă (col k)):=(Ą (ἑ (ϓ u) k) 0).symm
     _=C (Ă (col k)) (Ă (row k)):=À _ _
     _=0:=Ą (ῑ (ϓ u) _ _ p.2.isLt) 0
 · exact (Ą (ἑ (ϓ u) (.inr i)) 0).symm.trans (Á (Ă i))
def Wo {d : ℕ} (c : ì (ā d)) : Ċ (V 1) →* c.ú where
 toFun w:=(1,w.toAdd 0)
 map_one' := rfl
 map_mul' u v:=by
   change ((1 : ā d),u.toAdd 0+v.toAdd 0)=c.prod (1,u.toAdd 0) (1,v.toAdd 0)
   simp [prod,c.Ň]
def 𝔺 {d : ℕ} (c : ì (ā d)) : í c.ú d 1 where
 Ē:=Wo c
 proj:=c.İ
 ῌ:=by
   intro w z h
   have eq : w.toAdd 0=z.toAdd 0:=ó Prod.snd h
   apply Multiplicative.toAdd.injective; funext j
   exact (𝓞 j (0:î 1)) ▸ eq
 VP:=c.῏
 ℄:=by
   ext z
   constructor
   · intro h
     refine ⟨.ofAdd (fun _↦z.2),?_⟩
     exact Ś (show 1=z.1 from h.symm) rfl
   · rintro ⟨w,rfl⟩; rfl
 ż w x:=(à (c.𝒥 (show Wo c w ∈ c.İ.ker from rfl)) x).symm
lemma Jx {d : ℕ} (c : ì (ā d)) :
   ∃ (B : V d →+ V d →+ V 1) (u : Ἇ (ā d)),u 1=0 ∧
     ∀ x y : ā d,u x+u y+c.1 x y=B x.toAdd y.toAdd 0+u (x*y):=by
 obtain ⟨σ,B,hπ,Á⟩:=(𝔺 c).jm
 refine ⟨B,fun x↦(σ x.toAdd).2,ó Prod.snd (í.X0 (𝔺 c) σ B Á),?_⟩
 intro x y
 have h:=ó Prod.snd (Á x.toAdd y.toAdd)
 have À (a : ā d) : (σ a.toAdd).1=a:=ó ofAdd (hπ a.toAdd)
 change (σ x.toAdd).2+(σ y.toAdd).2+c.1 (σ x.toAdd).1 (σ y.toAdd).1 =
   B x.toAdd y.toAdd 0+(σ (x.toAdd+y.toAdd)).2+c.1 1 (σ (x.toAdd+y.toAdd)).1 at h
 rw [À,À,c.Ň,œ] at h
 exact h
lemma QK (d : ℕ) : õ (῕ d):=by
 intro z
 obtain ⟨b,rfl⟩:=Ŋ ((ŕ (ā d)).range) z
 let c:=ϋ b
 obtain ⟨B,u,Â,Ã⟩:=Jx c
 let U:=Ć (ϸ B)
 let T:=Ϸ B+ϸ B
 let t:=fun l↦T l 0
 have À : ϓ t=T:=by
   funext l i
   exact ó (T l) (𝓞 (0:î 1) i)
 refine ⟨t,(Ἐ _).mpr ?_⟩
 let f : Ξ (ā d):=⟨fun x↦u x+U x.toAdd x.toAdd 0,by
   change u 1+U 0 0 0=0; rw [Â,U.map_zero];rfl⟩
 refine ⟨f,ö (ö (funext (fun x↦funext (fun y ↦ ?_))))⟩
 have Á:=ó (fun Z : V d →+ V d →+ V 1↦Z x.toAdd y.toAdd 0) (XA B)
 change B x.toAdd y.toAdd 0=Ć (Ϸ B) x.toAdd y.toAdd 0+U y.toAdd x.toAdd 0 at Á
 change (u y+U y.toAdd y.toAdd 0)+(u (x*y)+U (x.toAdd+y.toAdd) (x.toAdd+y.toAdd) 0)+
   (u x+U x.toAdd x.toAdd 0)=Ć (ϓ t) x.toAdd y.toAdd 0 - c.1 x y
 rw [À,show Ć T=Ć (Ϸ B)+U from Kb ..]
 simp only [map_add,ℳ,⅃]
 linear_combination (norm:=(ring_nf; simp [ç])) (Ã x y)+Á
def ß9 (d : ℕ) : ℋ d ≃ₗ[ï] ÿ (ā d) :=
 LinearEquiv.ofBijective (῕ d) ⟨WR d,QK d⟩
lemma ℌ (d : ℕ) : Đ (ā d)=d*(d-1)/2+d:=by
 change finrank ï (ÿ (ā d))=_
 rw [←(ß9 d).finrank_eq]
 rw [𝓋,←é]
 simp only [Ζ,᾽,ῐ,Ĭ]
def 𝒜 (d : ℕ) : ē (ā d) ≃ₗ[ï] ļ ï (V d) where
 toFun a :=
   let h : V d →+ ï:={
     toFun:=fun x↦a.1 (.ofAdd x)
     map_zero' := by have h:=a.2 1 1; change a.1 1=0; simpa using h
     map_add' x y:=a.2 (.ofAdd x) (.ofAdd y)
   }
   h.toZModLinearMap 2
 invFun f:=⟨fun x↦f x.toAdd,fun x y↦f.map_add x.toAdd y.toAdd⟩
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma Xs {d r : ℕ} (a : î r → ē (ā d)) (h : LinearIndependent ï a) :
   ∃ (χ : Ὸ (î d) ï (ē (ā d))) (e : î d → ā d)
     (À : î r ↪ î d),(∀ i,χ (À i)=a i) ∧
       ∀ i j,(χ i).val (e j)=if i=j then 1 else 0:=by
 let J:=h.linearIndepOn_id.extend (Set.subset_univ (range a))
 let B:=Module.Basis.extend h.linearIndepOn_id
 let _ : Κ J:=Ń _
 let H:=𝒜 d
 have Á : Fintype.card J=d:=by
   rw [← Module.finrank_eq_card_basis B,H.finrank_eq,ἰ,ū]
 let j:=ὼ Á
 let χ := B.reindex j
 let D := χ.map H
 let e (i : î d) : ā d := .ofAdd ((Module.evalEquiv ï (V d)).symm (D.dualBasis i))
 let Â (i : î r) : J:=⟨a i,h.linearIndepOn_id.subset_extend _ ⟨i,rfl⟩⟩
 let Ã : î r ↪ î d:=⟨j ∘ Â,j.injective.comp (fun _ _ h' ↦ h.injective (ó Ĝ h'))⟩
 refine ⟨χ,e,Ã,fun i↦?_,fun i k↦?_⟩
 · change B.reindex j (j (Â i))=a i
   rw [Module.Basis.reindex_apply,j.symm_apply_apply]
   exact Module.Basis.extend_apply_self h.linearIndepOn_id _
 · change D i ((Module.evalEquiv ï (V d)).symm (D.dualBasis k))=_
   rw [Module.apply_evalEquiv_symm_apply,D.dualBasis_apply_self]
lemma jx {d r : ℕ} (a : î r → ē (ā d))
   (h : LinearIndependent ï a) :
   ∃ (φ : ā d ≃* ā d) (À : î r ↪ î d),
     ∀ i (x : ā d),(a i).val (φ x)=x.toAdd (À i):=by
 obtain ⟨χ,_,À,Á,_⟩:=Xs a h
 let D := χ.map (𝒜 d)
 let L:=(Module.evalEquiv ï (V d)).trans D.dualBasis.equivFun
 let φ := L.symm.toAddEquiv.toMultiplicative
 refine ⟨φ,À,fun i x↦?_⟩
 rw [←Á i]
 change D (À i) (L.symm x.toAdd)=_
 simpa only [L,LinearEquiv.trans_apply,Module.Basis.dualBasis_equivFun,
   Module.evalEquiv_apply,Module.Dual.eval_apply] using (Ą (L.apply_symm_apply x.toAdd) (À i))
section
open scoped BigOperators Matrix
abbrev K:=ü 2
abbrev Q (d s : ℕ):=QuadraticMap K (V d) (V s)
abbrev L (d : ℕ):=V d ≃ₗ[K] V d
def Ġ {d : ℕ} (i : î d) : V d:=Pi.single i 1
lemma ßa {d : ℕ} (w : V d) : w+w=0:=by
 funext i
 have h : ∀ z : K,z+z=0:=by decide
 exact h (w i)
lemma j1 {d s : ℕ} {f g : V d → V s} (À : f 0=g 0)
   (Á : ∀ x y,f x=g x → f y=g y → f (x+y)=g (x+y))
   (Â : ∀ i,f (Ġ i)=g (Ġ i)) (x : V d) : f x=g x:=by
 induction x using 𝓜 with
 | zero=>exact À
 | add a b ha hb' => exact Á a b ha hb'
 | single i x =>
   have h : ∀ b : K,b=0 ∨ b=1:=by decide
   rcases h x with rfl | rfl
   · simpa only [Pi.single_zero] using À
   · exact Â i
abbrev XX (d : ℕ):=î d ⊕ ((i : î d) × î i.1)
def yZ {d s : ℕ} (q : Q d s) : XX d → V s :=
 Sum.elim (fun i↦q (Ġ i))
   (fun z↦polar q (Ġ z.1) (Ġ ⟨z.2.val,z.2.isLt.trans z.1.isLt⟩))
lemma xm {d s : ℕ} : è (@yZ d s):=by
 intro q r Ä
 have À (i : î d) : q (Ġ i)=r (Ġ i):=Ą Ä (.inl i)
 have Á (i j : î d) (h : j < i) : polar q (Ġ i) (Ġ j) =
     polar r (Ġ i) (Ġ j):=Ą Ä (.inr ⟨i,⟨j.1,h⟩⟩)
 have Â (i j : î d) : polar q (Ġ i) (Ġ j) =
     polar r (Ġ i) (Ġ j):=by
   rcases Ὰ i j with h | rfl | h
   · rw [Ⅎ q,Ⅎ r]
     exact Á j i h
   · simp only [𝕬,ⅉ,ßa]
   · exact Á i j h
 have Ã (x y : V d) : polar q x y=polar r x y:=by
   apply j1 _ _ _ x
   · simp
   · intro u v Å Æ
     simp only [QuadraticMap.polar_add_left,Å,Æ]
   · intro i
     apply j1 _ _ (Â i) y
     · simp
     · intro u v Å Æ
       simp only [QuadraticMap.polar_add_right,Å,Æ]
 apply QuadraticMap.ext
 intro x
 apply j1 _ _ À x
 · simp
 · intro u v Å Æ
   rw [𝖅 q,𝖅 r,Å,Æ,Ã]
end
abbrev ᾓ (d s : ℕ):=L d × L s
def change {d s : ℕ} (g : ᾓ d s) (q : Q d s) : Q d s :=
 g.2.toLinearMap.compQuadraticMap (q.comp g.1.symm.toLinearMap)
instance {d s : ℕ} : MulAction (ᾓ d s) (Q d s) where
 smul:=change
 one_smul q:=by ext x; rfl
 mul_smul g h q:=by ext x; rfl
instance zbT (d s : ℕ) : ò (Q d s) :=
 Ř (@yZ d s) xm
instance zbE (d : ℕ) : ò (L d) :=
 Ř (fun e : L d↦(e : V d → V d)) (by intro f g h; exact LinearEquiv.ext (fun v↦Ą h v))
abbrev ῖ (d s : ℕ):=MulAction.orbitRel.Quotient (ᾓ d s) (Q d s)
lemma vL (d t r : ℕ) :
   card {A : Ĕ (î d) (î t) K // A.rank ≤ r} ≤ 2^(r*(d+t)):=by
 let _ (p q : ℕ) : ò (V p →ₗ[K] V q) :=
   ᾂ (Ĕ (î q) (î p) K) LinearMap.toMatrix'.symm.toEquiv
 have À (p q : ℕ) : card (V p →ₗ[K] V q)=2^(p*q):=by
   rw [Ķ (LinearMap.toMatrix' : (V p →ₗ[K] V q) ≃ₗ[K] Ĕ (î q) (î p) K).toEquiv]
   change card (î q → î p → ü 2)=_
   simp only [Ņ,Ĭ,Ĩ,ŀ]
 let S:={A : Ĕ (î d) (î t) K // A.rank ≤ r}
 let f (A : S):=A.val.mulVecLin
 have Á (A : S) : ∃ z : (V t →ₗ[K] V r) × (V r →ₗ[K] V d),z.2.comp z.1=f A:=by
   have Â : finrank K ((f A).range) ≤ finrank K (V r):=by
     rw [ū]; exact A.property
   obtain ⟨i,Ä⟩:=ℬ.mp Â
   obtain ⟨p,Æ⟩:=i.exists_leftInverse_of_injective (ἲ.mpr Ä)
   refine ⟨⟨i.comp (f A).rangeRestrict,(f A).range.subtype.comp p⟩,?_⟩
   apply Ů
   intro x
   exact ó Ĝ (Ō Æ ((f A).rangeRestrict x))
 let Ã (A : S):=(Á A).choose
 have Ä : è Ã:=by
   intro A B h
   have Å:=(Á A).choose_spec.symm.trans
     ((ó (fun z : (V t →ₗ[K] V r) × (V r →ₗ[K] V d)↦z.2.comp z.1) h).trans (Á B).choose_spec)
   apply ö
   exact Matrix.toLin'.injective (by simpa only [Matrix.toLin'_apply'] using Å)
 calc
   _ ≤ card ((V t →ₗ[K] V r) × (V r →ₗ[K] V d)):=Ę Ã Ä
   _=_:=by rw [Š,À,À,←û]; congr 1; ring
lemma v5 {ι M : ê} [ĺ M] [Ł K M] [Module.Finite K M]
   (f : ι → M) (k : ℕ) (À : k ≤ finrank K (span K (range f))) :
   ∃ e : î k ↪ ι,LinearIndependent K (f ∘ e):=by
 obtain ⟨T,Ä,Å,_,Æ⟩:=Submodule.exists_finset_span_eq_linearIndepOn K (range f)
 let j:=(Fin.castLEEmb (À.trans_eq Å.symm)).trans T.equivFin.symm.toEmbedding
 have Á (i : î k) : ∃ z : ι,f z=(j i).val:=Ä (j i).2
 choose z hz using Á
 have Â : (f ∘ z)=fun i↦(j i).val:=funext hz
 have Ã : LinearIndependent K (f ∘ z):=by
   rw [Â]
   exact Æ.comp j j.injective
 exact ⟨⟨z,fun i l h↦Ã.injective (ó f h)⟩,Ã⟩
lemma XD {d t k : ℕ} (A : Ĕ (î d) (î t) K) (À : k ≤ A.rank) :
   ∃ ὣ : î k ↪ î d,∃ cols : î k ↪ î t,IsUnit (A.submatrix ὣ cols):=by
 obtain ⟨ὣ,Ã⟩:=v5 A.row k (A.rank_eq_finrank_span_row ▸ À)
 let B:=A.submatrix ὣ id
 have Á : LinearIndependent K B.row:=Ã
 have Â : k ≤ finrank K (span K (range B.col)):=by
   rw [← B.rank_eq_finrank_span_cols,Á.rank_matrix,ϟ]
 obtain ⟨cols,Ä⟩:=v5 B.col k Â
 exact ⟨ὣ,cols,𝕊.mp Ä⟩
lemma ye {J : ê} [Κ J] (W : č K (J→K)) :
   ∃p : î (finrank K W) ↪ J,è (fun w : W↦fun i↦w.1 (p i)):=by
 let B:=ᾁ K W
 let r:=finrank K W
 let A : Ĕ (î r) J K:=fun i j↦(B i).val j
 have À : LinearIndependent K A.row:=B.linearIndependent.map' W.subtype W.ker_subtype
 have Á : r ≤ finrank K (span K (range A.col)):=by
   rw [← A.rank_eq_finrank_span_cols,À.rank_matrix,ϟ]
 obtain ⟨p,Ã⟩:=v5 A.col r Á
 let M:=A.submatrix id p
 have ĸ : IsUnit M:=𝕊.mp Ã
 have Â (w : W) : Matrix.vecMul (fun i↦B.repr w i) M=fun i↦w.1 (p i):=by
   funext j
   have h:=ó (fun z : W↦z.1 (p j)) (B.sum_repr w)
   change (∑ i,(B.repr w) i*(B i).val (p j))=w.1 (p j)
   simpa only [𝖛,SetLike.val_smul,𝔡,𝔰,἞] using h
 refine ⟨p,?_⟩
 intro w z eq
 have h:=Matrix.vecMul_injective_iff_isUnit.mpr ĸ ((Â w).trans (eq.trans (Â z).symm))
 exact B.repr.injective (Finsupp.ext (fun i↦Ą h i))
lemma jO {I J : ê} [Κ I] [Κ J] (W : č K (J→K))
   (U : I→č K (J→K)) (Ē : ∀i,U i ≤ W) (À : J→į I) (h : ℕ)
   (Á : ∀j,(À j).card ≤ h)
   (Ἄ : ∀i (w:U i) j,i∉À j→w.1 j=0) :
   (∑i,finrank K (U i)) ≤ h*finrank K W:=by
 obtain ⟨p,Ç⟩:=ye W
 let r:=finrank K W
 have Â (i : I) : finrank K (U i) ≤ (univ.filter (fun j:î r↦i∈À (p j))).card:=by
   let S:={j : î r // i∈À (p j)}
   let f : U i →ₗ[K] (S→K) :=
     { toFun:=fun v j↦v.1 (p j.1),map_add' := fun _ _↦rfl,map_smul' := fun _ _↦rfl }
   have Ã : è f:=by
     intro x y eq
     let Ä (v : U i) : W:=⟨v.1,Ē i v.2⟩
     have Å : Ä x=Ä y:=Ç (funext (fun j↦by
       by_cases hj : i∈À (p j)
       · exact Ą eq ⟨j,hj⟩
       · exact (Ἄ i x (p j) hj).trans (Ἄ i y (p j) hj).symm))
     exact ö (ó (fun o : W↦o.1) Å)
   have Æ:=ὺ Ã
   simpa only [Module.finrank_pi,ῳ,ὖ,Ϟ,἞,mul_one,
     S,Fintype.card_subtype,𝖍] using Æ
 calc
   _ ≤ ∑i,(univ.filter (fun j:î r↦i∈À (p j))).card:=ϝ (fun i _↦Â i)
   _ = ∑j : î r,(À (p j)).card:=by
     simp only [𝖍]
     rw [Finset.sum_comm]
     apply 𝔢 rfl
     intro j _
     simp
   _ ≤ ∑_j : î r,h:=ϝ (fun j _↦Á _)
   _=_:=by simp [r,ř]
abbrev ģ (J : ê) (p : ℕ):={s : į J // s.card=p}
def Ŷ {J : ê} [ᾆ J] (i : J) : (ģ J 2→K) →ₗ[K] (ģ J 3→K) where
 toFun v s:=if hi:i∈s.1 then v ⟨s.1.erase i,by rw [𝕦 hi,s.2]⟩ else 0
 map_add' x y:=by funext s;by_cases h : i∈s.1 <;> simp [h]
 map_smul' c x:=by funext s;by_cases h : i∈s.1 <;> simp [h]
lemma 𝒮 {J : ê} [ᾆ J] (i : J) (w : ģ J 2→K) (s : ģ J 3) (h : i∉s.1) :
 Ŷ i w s=0:=by simp [Ŷ,h]
lemma ᾔ {J : ê} [ᾆ J] (i : J) (w : ģ J 2→K) (s : ģ J 2) (h : i∉s.1) :
   Ŷ i w ⟨insert i s.1,by rw [℮ h,s.2]⟩=w s:=by
 simp [Ŷ,h]
lemma y3 {I J : ê} [Κ I] [Κ J] [ᾆ J] (À : I↪J)
   (F : č K (ģ J 2→K)) (W : č K (ģ J 3→K))
   (Á : ∀i,(F.map (Ŷ (À i))) ≤ W) :
   Fintype.card I*finrank K F ≤ 2*finrank K F+3*finrank K W:=by
 let T (i : I):=(Ŷ (À i)).comp F.subtype
 let R (i : I):=(T i).range
 let N (i : I):=((T i).ker).map F.subtype
 let Â {p : ℕ} (s : ģ J p):=univ.filter (fun i : I↦À i∈s.1)
 have Ã {p : ℕ} (s : ģ J p) : (Â s).card ≤ p:=by
   let f (i : ↥(Â s)) : ↥s.1:=⟨À i.1,(Ω.mp i.2).2⟩
   simpa only [῵,s.2] using Fintype.card_le_of_injective f (fun x y h↦ö (À.injective (ó Ĝ h)))
 have Ä (i) : R i ≤ W:=by
   rintro _ ⟨f,rfl⟩
   exact Á i ⟨f.1,f.2,rfl⟩
 have h7:=jO W R Ä (Â (p:=3)) 3 Ã (by
   intro i v s È
   obtain ⟨f,É⟩:=v.2
   rw [←É]
   exact 𝒮 _ _ _ (by simpa [Â] using È))
 have Å (i) : N i ≤ F:=by rintro _ ⟨x,_,rfl⟩;exact x.2
 have h3:=jO F N Å (Â (p:=2)) 2 Ã (by
   intro i v s È
   obtain ⟨x,Ê,eq⟩:=v.2
   have Æ : À i∉s.1:=by simpa [Â] using È
   let t : ģ J 3:=⟨insert (À i) s.1,by rw [℮ Æ,s.2]⟩
   rw [← eq]
   exact (ᾔ _ _ _ Æ).symm.trans (Ą (show T i x=0 from Ê) t))
 have Ç (i : I) : finrank K (R i)+finrank K (N i)=finrank K F:=by
   have f:=Submodule.equivMapOfInjective F.subtype F.subtype_injective ((T i).ker)
   rw [←f.finrank_eq]
   exact τ _
 have h6 : (∑i,finrank K (R i))+(∑i,finrank K (N i))=Fintype.card I*finrank K F:=by
   rw [←Ϫ];simp [Ç]
 omega
abbrev ἡ (d : ℕ):=ģ (î d) 2 → ï
abbrev 𝔻 (d : ℕ):=ģ (î d) 3 → ï
def ŉ {d : ℕ} (i j : î d) (h : i ≠ j) : ģ (î d) 2:=⟨{i,j},Finset.card_pair h⟩
def Ὡ (d : ℕ) : ἡ d →ₗ[ï] ℋ d where
 toFun w l:=match l with
   | .inl ⟨i,j⟩=>w (ŉ i ⟨j.1,lt_trans j.isLt i.isLt⟩ (Fin.ne_of_gt j.isLt))
   | .inr _=>0
 map_add' x y:=by funext l;cases l <;> rfl
 map_smul' c x:=by funext l;cases l <;> rfl
def Ὢ (d : ℕ) : ἡ d →ₗ[ï] ÿ (ā d):=(῕ d).comp (Ὡ d)
def ħ {d : ℕ} (i : î d) : ā d:=ofAdd (Ă i)
lemma QU {d : ℕ} (w : ἡ d) {i j : î d} (h : j < i) :
   (ᾒ d (Ὡ d w)).val.1 (ħ i) (ħ j)=w (ŉ i j h.ne'):=by
 let l : Ζ d := .inl ⟨i,⟨j.1,h⟩⟩
 exact Ą (ἑ (ϓ (Ὡ d w)) l) 0
lemma Qe {d : ℕ} (w : ἡ d) {i j : î d} (h : i < j) :
   (ᾒ d (Ὡ d w)).val.1 (ħ i) (ħ j)=0 :=
 Ą (ῑ (ϓ (Ὡ d w)) _ _ h) 0
lemma y4 {d : ℕ} (w : ἡ d) (i j : î d) (h : i≠j) :
   ΐ ((ᾒ d (Ὡ d w)).val.1) (ħ i) (ħ j)=w (ŉ i j h):=by
 rcases lt_or_gt_of_ne h with ű|À
 · rw [ΐ,Qe _ ű,QU _ ű,ň]
   congr 1
   exact ö (Finset.pair_comm _ _)
 · rw [ΐ,Qe _ À,QU _ À,œ]
structure Vu {d : ℕ} (s : ģ (î d) 3) where
 i : î d
 j : î d
 k : î d
 ű : i≠j
 ϱ : i≠k
 ϲ : j≠k
 Ἄ : s.1={i,j,k}
def ℍ {d : ℕ} (s : ģ (î d) 3) : Vu s :=
 ℺ (by
                      obtain ⟨i,j,k,À,Á,Â,Ã⟩:=Finset.card_eq_three.mp s.2
                      exact ⟨⟨i,j,k,À,Á,Â,Ã⟩⟩)
def V4 (d : ℕ) : (î d→î d→î d→ï) →ₗ[ï] 𝔻 d where
 toFun θ s := θ (ℍ s).i (ℍ s).j (ℍ s).k
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def Xq (d : ℕ) : (ő (ā d) ⧸ ě (ā d)) →ₗ[ï] 𝔻 d :=
 (V4 d).comp (yB ħ)
set_option maxHeartbeats 3000000 in
lemma Jq {d : ℕ} (a : ē (ā d)) (i : î d)
   (À : ∀j,a.1 (ħ j)=if j=i then 1 else 0) (w : ἡ d) :
   Xq d (ō a (Ὢ d w))=Ŷ i w:=by
 change V4 d (yB ħ ((ě (ā d)).mkQ (ᾑ a.1 ((ᾒ d (Ὡ d w)).val.1))))=_
 rw [Vo]
 funext s
 let t:=ℍ s
 change 𝒬 (fun j↦(a.1 (ħ j))) (fun j k↦ΐ ((ᾒ d (Ὡ d w)).val.1) (ħ j) (ħ k)) t.i t.j t.k=Ŷ i w s
 rw [𝒬,y4 _ _ _ t.ϲ,y4 _ _ _ t.ϱ,y4 _ _ _ t.ű,À,À,À]
 rcases eq_or_ne t.i i with h|h
 · subst i
   simp only [if_true,Ἆ t.ű.symm,Ἆ t.ϱ.symm,one_mul,zero_mul,œ]
   have e : s.1=insert t.i (ŉ t.j t.k t.ϲ).val:=t.Ἄ
   have Á : s=⟨insert t.i (ŉ t.j t.k t.ϲ).val,by rw [← e];exact s.2⟩:=Ť e
   exact ((ᾔ t.i w (ŉ t.j t.k t.ϲ) (by simp [ŉ,t.ű,t.ϱ])).symm).trans (congrArg ((Ŷ t.i) w) Á.symm)
 rcases eq_or_ne t.j i with h'|h'
 · subst i
   simp only [if_true,Ἆ h,Ἆ t.ϲ.symm,one_mul,zero_mul,ň,œ]
   have e : s.1=insert t.j (ŉ t.i t.k t.ϱ).val:=t.Ἄ.trans (𝖎 ..)
   have Á : s=⟨insert t.j (ŉ t.i t.k t.ϱ).val,by rw [← e];exact s.2⟩:=Ť e
   exact ((ᾔ t.j w (ŉ t.i t.k t.ϱ) (by simp [ŉ,t.ű.symm,t.ϲ])).symm).trans (congrArg ((Ŷ t.j) w) Á.symm)
 rcases eq_or_ne t.k i with h''|h''
 · subst i
   simp only [if_true,Ἆ h,Ἆ h',one_mul,zero_mul,ň]
   have e : s.1=insert t.k (ŉ t.i t.j t.ű).val:=by rw [t.Ἄ];ext; simp [ŉ];tauto
   have Á : s=⟨insert t.k (ŉ t.i t.j t.ű).val,by rw [← e];exact s.2⟩:=Ť e
   exact ((ᾔ t.k w (ŉ t.i t.j t.ű) (by simp [ŉ,t.ϱ.symm,t.ϲ.symm])).symm).trans (congrArg ((Ŷ t.k) w) Á.symm)
 simp only [Ἆ h,Ἆ h',Ἆ h'',zero_mul,ň]
 exact (𝒮 _ _ _ (by rw [t.Ἄ];simp [Ne.symm h,Ne.symm h',Ne.symm h''])).symm
section
variable {Y : ê} [ð Y] [ò Y] {d r : ℕ}
def Kw (a : î r→ē Y) :
   ÿ Y →ₗ[ï] (î r→ő Y ⧸ ě Y) :=
 LinearMap.pi (fun i↦ō (a i))
omit [ò Y] in
lemma Xj (f : Y→*ā d) (À : î r↪î d)
   (a : î r→ē (ā d)) (Á : ∀i j,(a i).val (ħ j)=if j=À i then 1 else 0) :
   let H:=(Kw (fun i↦ŵ f (a i))).comp ((ĉ f).comp (Ὢ d))
   (r-2)*finrank ï (H.ker) ≤ 3*finrank ï ((Į f).ker):=by
 dsimp
 let H:=(Kw (fun i↦ŵ f (a i))).comp ((ĉ f).comp (Ὢ d))
 let F:=H.ker
 let W:=((Į f).ker).map (Xq d)
 have Â (i : î r) : F.map (Ŷ (À i)) ≤ W:=by
   rintro _ ⟨w,Ã,rfl⟩
   refine ⟨ō (a i) (Ὢ d w),?_,Jq _ _ (Á i) _⟩
   change Į f (ō (a i) (Ὢ d w))=0
   rw [𝒭]
   exact Ą (show H w=0 from Ã) i
 have h:=y3 À F W Â
 rw [ϟ] at h
 change r*finrank ï F ≤ 2*finrank ï F+3*finrank ï W at h
 have z:=Submodule.finrank_map_le (Xq d) ((Į f).ker)
 change finrank ï W ≤ _ at z
 change (r-2)*finrank ï F ≤ _
 by_cases hr : 2 ≤ r
 · have eq:=Nat.sub_mul r 2 (finrank ï F)
   omega
 · simp [𝔑 (by omega : r ≤ 2)]
omit [ò Y] in
lemma wS {S : ê} [ĺ S] [Ł ï S] [ò S]
   (f : Y→*ā d) (À : î r↪î d) (a : î r→ē (ā d))
   (Á : ∀i j,(a i).val (ħ j)=if j=À i then 1 else 0)
   (Â : S→ₗ[ï] ÿ Y) (Ã : ἡ d→ₗ[ï] S)
   (Ä : Â.comp Ã=(ĉ f).comp (Ὢ d))
   (Å : ÿ Y) (hr : 2 < r) (Æ : ℕ)
   (Ç : finrank ï ((Į f).ker) ≤ Æ) :
   card {x : S // ∀i,ō (ŵ f (a i)) (Å+Â x)=0}*2^(d.choose 2)
    ≤ card S*2^(3*Æ/(r-2)):=by
 let C:=Kw (fun i↦ŵ f (a i))
 let T:=C.comp Â
 let U:=T.comp Ã
 let P:={x : S // ∀i,ō (ŵ f (a i)) (Å+Â x)=0}
 have È:=Xj f À a Á
 rw [←Ä] at È
 have hk : finrank ï (U.ker)≤ 3*Æ/(r-2):=by
   apply (` (by omega : 0 < r-2)).2
   rw [ř]
   exact È.trans (ċ _ Ç)
 have É:=τ U
 have ht:=τ T
 have h5 : finrank ï (U.range) ≤ finrank ï (T.range) :=
   𝕳 (𝕕 _ _)
 have Ê : finrank ï (ἡ d)=d.choose 2:=by
   simp
 rw [Ê] at É
 have Ë : finrank ï (T.ker)+d.choose 2 ≤ finrank ï S+3*Æ/(r-2):=by omega
 have Ì : card P ≤ card (T.ker):=by
   by_cases non : ĥ P
   · let y:=℺ non
     have Í (x : P) : C (Å+Â x.1)=0:=funext x.2
     let Î (x : P) : T.ker:=⟨x.1-y.1,by
       rw [𝔞,map_sub,ἷ]
       exact 𝔫 (a:=C Å) ((map_add C _ _).symm.trans
         ((Í x).trans ((Í y).symm.trans (map_add C _ _))))⟩
     exact Ę Î (fun x z h↦ö (sub_left_inj.mp (ó Ĝ h)))
   · have : Ἱ P:=᾵.mp non
     simp
 apply (đ _ Ì).trans
 rw [υ (K:=ï) (V:=T.ker),υ (K:=ï) (V:=S),Ĩ,←û,←û]
 exact ß Ë
lemma VF (f : Y→*ā d) (a : î r→ē (ā d))
   (À : LinearIndependent ï a) (Á : ÿ Y) (Â : 2 < r) (Ã : ℕ)
   (Ä : finrank ï ((Į f).ker) ≤ Ã) :
   card {x : (ĉ f).range //
     ∀i,ō (ŵ f (a i)) (Á+x.1)=0}*2^(d.choose 2)
     ≤ card ((ĉ f).range)*2^(3*Ã/(r-2)):=by
 obtain ⟨φ,Í,hφ⟩:=jx a À
 let g := φ.symm.toMonoidHom.comp f
 let b (i : î r):=ŵ φ.toMonoidHom (a i)
 have Å (i : î r) (j : î d) : (b i).val (ħ j)=if j=Í i then 1 else 0:=by
   change (a i).val (φ (ħ j))=_
   rw [hφ]
   simp only [ħ,Ă]
   split <;> rename_i h <;> simp_all
 have Æ (i : î r) : ŵ g (b i)=ŵ f (a i):=by
   apply ö;funext x
   change (a i).val (φ (φ.symm (f x)))=_
   rw [φ.apply_symm_apply]
   rfl
 let I:=(ĉ f).range
 let Ç:=(ĉ φ.symm.toMonoidHom).comp (Ὢ d)
 let È : ἡ d→ₗ[ï] I:=(ĉ f).rangeRestrict.comp Ç
 have É : I.subtype.comp È=(ĉ g).comp (Ὢ d):=by
   have eq : ĉ g=(ĉ f).comp (ĉ φ.symm.toMonoidHom):=by
     apply Ů;intro z
     induction z using Ἦ with
     | _ v=>rfl
   rw [eq];rfl
 have Ê : finrank ï ((Į g).ker) ≤ Ã := by
   rw [show Į g=(Į f).comp (Į φ.symm.toMonoidHom) from kz ..]
   let A:=Į f
   let B:=Į φ.symm.toMonoidHom
   let X:=(A.comp B).ker
   let t : X →ₗ[ï] A.ker:=(B.comp X.subtype).codRestrict _ (fun x↦x.2)
   have Ë : è t:=fun _ _ eq↦ö (v3 φ.symm (ó Ĝ eq))
   exact (ὺ Ë).trans Ä
 let : ò (ÿ Y):=ŭ _ (Ŋ _)
 have Ì:=wS g Í b Å I.subtype È É Á Â Ã Ê
 simpa only [Æ,𝕰] using Ì
end
def wN {G : Type*} (θ : ő G) (x y : G) : ï := θ x x y+θ x y x+θ y x x
lemma yE {G : Type*} [Ϡ G] (g : ῎ G) (x y : G) (À : x*x=1) :
   wN (ĭ g.1) x y=0:=by
 dsimp [wN,ĭ]
 rw [À,g.2.1,g.2.2,὜ y x]
 ring_nf; simp [ç]
lemma Vc {G : Type*} [ð G] (g : ῎ G) (x : G) (À : x*x=1) :
 ĭ g.1 x x x=0:=by simp [ĭ,À,g.2.1,g.2.2,Ħ]
lemma 𝔾 {d : ℕ} (i : î d) : ħ i*ħ i=1 :=
 ó ofAdd (ὧ (Ă i))
lemma wQ {d : ℕ} (a : ē (ā d)) (k : î d)
   (À : ∀i,(a.1 (ħ i))=if i=k then 1 else 0) : è (ō a):=by
 apply ἲ.mp
 apply ῀.mp
 intro v Ê
 obtain ⟨w,rfl⟩:=QK d v
 let z:=ᾒ d w
 let u (i j : î d):=z.1.val (ħ i) (ħ j)
 let θ := ᾑ a.1 z.1.val
 obtain ⟨g,Ë⟩:=(ύ (ě (ā d))).mp
   (show (ě (ā d)).mkQ θ=0 from Ê)
 have eq : ĭ g.1=θ := Ë
 have Á (i j : î d) : a.1 (ħ i)*u i j+a.1 (ħ i)*u j i+a.1 (ħ j)*u i i=0:=by
   change wN θ (ħ i) (ħ j)=0
   rw [←eq]
   exact yE _ _ _ (𝔾 i)
 have Â (i j l : î d) : a.1 (ħ i)*(u j l+u l j)+a.1 (ħ j)*(u i l+u l i)+
     a.1 (ħ l)*(u i j+u j i)=0:=by
   have h:=kF g.1 (ħ i) (ħ j) (ħ l)
   rw [eq] at h
   dsimp [Ὠ,θ,ᾑ] at h
   simpa only [u,Ἅ,add_assoc] using h
 have Ã : a.1 (ħ k)=1:=by simp [À]
 have Ä (i : î d) : u i i=0:=by
   by_cases h : i=k
   · subst i
     have h:=Vc g (ħ k) (𝔾 k)
     rw [eq] at h
     change a.1 (ħ k)*u k k=0 at h
     simpa only [Ã,one_mul] using h
   · simpa [À,h] using Á i k
 have Å (i j : î d) (ne : i≠j) : u i j+u j i=0:=by
   by_cases hi : i=k
   · subst i
     simpa [Ã,Ä] using Á k j
   by_cases hj : j=k
   · subst j
     simpa [Ã,Ä,add_comm] using Á k i
   simpa [À,hi,hj] using Â k i j
 have Æ : w=0:=by
   funext slot
   rcases slot with p|i
   · let l : Ζ d := .inl p
     have Ç : col l < row l:=p.2.isLt
     have h:=Å (row l) (col l) Ç.ne'
     have È : u (row l) (col l)=w l:=Ą (ἑ (ϓ w) l) 0
     have É : u (col l) (row l)=0:=Ą (ῑ (ϓ w) _ _ Ç) 0
     simpa [È,É,l] using h
   · exact (Ą (ἑ (ϓ w) (.inr i)) 0).symm.trans (Ä i)
 change ῕ d w=0
 rw [Æ,map_zero]
lemma vf {S : Type*} [ĺ S] [Ł ï S] [ò S]
   (L : č ï S) (P : S→Prop) (m n : ℕ)
   (À : ∀s : S,card {x : L // P (s+x.1)}*m ≤ card L*n) :
   card {x : S // x∉L ∧ P x}*m ≤ card {x : S // x∉L}*n:=by
 let X:={s : S // s∉L}
 let G:={s : S // s∉L ∧ P s}
 let W:=(s : X) × {x : L // P (s.1+x.1)}
 let:=Ń X
 let:=Ń L
 let e : W ≃ G×L:={
   toFun z:=(⟨z.1.val+z.2.val.1,fun h↦z.1.2 ((L.add_mem_iff_left z.2.val.2).mp h),z.2.2⟩,z.2.val)
   invFun z:=⟨⟨z.1.val-z.2.val,fun h↦z.1.2.1 (by simpa only [𝓧] using L.add_mem h z.2.2)⟩,
     ⟨z.2,by simpa only [𝓧] using z.1.2.2⟩⟩
   left_inv:=by
     rintro ⟨⟨x,h⟩,⟨l,Ã⟩⟩
     apply Sigma.ext (ö (𝔓 x l.1))
     apply (Subtype.heq_iff_coe_eq (by intro u;change P (x+l.1-l.1+u.1) ↔ _;rw [𝔓])).2
     rfl
   right_inv:=by rintro ⟨⟨x,h⟩,⟨l,Ã⟩⟩;simp only [𝓧] }
 have h:=ϝ (s:=univ) (fun x (_ : x∈univ)↦À (x : X).val)
 rw [←𝓥] at h
 have Á : (∑x:X,card {l : L // P (x.1+l.1)})=card G*card L:=by
   rw [←Š,←Ķ e]
   rw [ϭ]
 rw [Á,ὖ,Ϟ,←é,἞] at h
 have Â : (card G*m)*card L≤(card X*n)*card L:=by
   convert h using 1 <;> ac_rfl
 exact ῭ Â ᾼ
lemma K6 {d : ℕ} (a : ē (ā d)) (À : a≠0) : è (ō a):=by
 obtain ⟨φ,i,Ä⟩:=jx (fun _ : î 1↦a) (linearIndependent_unique_iff.mpr À)
 let b:=ŵ φ.toMonoidHom a
 have Á (j : î d) : b.1 (ħ j)=if j=i 0 then 1 else 0:=by
   change a.1 (φ (ħ j))=_
   rw [Ä (0:î 1)]
   simp [ħ,Ă,ἆ,eq_comm]
 intro x y h
 have eq:=ó (Į φ.toMonoidHom) h
 rw [𝒭,𝒭] at eq
 have Â:=ó (ĉ φ.symm.toMonoidHom) ((wQ b (i 0) Á) eq)
 have Ã (z : ÿ (ā d)) : ĉ φ.symm.toMonoidHom (ĉ φ.toMonoidHom z)=z:=by
   induction z using Ἦ with
   | _ u =>
     apply congrArg (ŗ (p:=(ŕ (ā d)).range))
     apply ö;apply ö;funext x y
     change u.1.val (φ (φ.symm x)) (φ (φ.symm y))=_
     rw [φ.apply_symm_apply,φ.apply_symm_apply]
 exact (Ã x).symm.trans (Â.trans (Ã y))
lemma Vd {S T : Type*} [ĺ S] [Ł ï S] [ò S]
   [ĺ T] [Ł ï T] (f : S→ₗ[ï] T) (c : T) :
   card {x : S // c+f x=0}≤card (f.ker):=by
 let P:={x : S // c+f x=0}
 by_cases h : ĥ P
 · let b:=℺ h
   let m (x : P) : f.ker:=⟨x.1-b.1,by
     rw [𝔞,map_sub,ἷ]
     exact 𝔫 (x.2.trans b.2.symm)⟩
   exact Ę m (fun x y h↦ö (sub_left_inj.mp (ó Ĝ h)))
 · have : Ἱ P:=᾵.mp h
   simp
lemma Q4 {Y : ê} [ð Y] [ò Y] {d : ℕ} (f : Y→*ā d)
   (a : ē (ā d)) (À : a≠0) (Á : ÿ Y) (Â : ℕ)
   (Ã : finrank ï ((Į f).ker) ≤ Â) :
   card {x : (ĉ f).range // ō (ŵ f a) (Á+x.1)=0} *
     2^(Đ (ā d)) ≤ card ((ĉ f).range)*2^Â := by
 let : ò (ÿ Y):=ŭ _ (Ŋ _)
 let : ò (ÿ (ā d)):=ŭ _ (Ŋ _)
 let S:=(ĉ f).range
 let T:=(ō (ŵ f a)).comp S.subtype
 let W:=T.comp (ĉ f).rangeRestrict
 let Ä : W.ker →ₗ[ï] (Į f).ker :=
   ((ō a).comp (W.ker).subtype).codRestrict _ (fun x↦by
     change Į f (ō a x.1)=0
     rw [𝒭]
     exact x.2)
 have h : finrank ï (W.ker) ≤ Â :=
   (ὺ (f:=Ä) (fun _ _ eq↦Ť (K6 a À (congrArg (fun t:(Į f).ker↦t.1) eq)))).trans Ã
 have h1 := τ W
 have h2 := τ T
 have h0 : finrank ï (W.range) ≤ finrank ï (T.range) :=
   𝕳 (𝕕 _ _)
 have e : finrank ï (T.ker)+Đ (ā d) ≤ finrank ï S+Â := by
   unfold Đ;omega
 simp only [map_add]
 apply (đ _ (Vd T (ō (ŵ f a) Á))).trans
 rw [υ (K:=ï) (V:=S),υ (K:=ï) (V:=T.ker),Ĩ,←û,←û]
 exact ß e
section
open CategoryTheory
def y5 (n : ℕ) : Ŝ (⅍ (isIsomorphicSetoid ĵ)) :=
 Quotient.mk _ '' {G : ĵ | card G=n}
def ῗ (n : ℕ) :=
 { t : î n → î n → î n // ∃ s : ð (î n),s.mul=t }
instance {n : ℕ} : ò (ῗ n):=by
 unfold ῗ
 infer_instance
abbrev Ὗ {n : ℕ} (t : ῗ n) : ĵ :=
 @Ϯ (î n) t.2.choose Ἀ
def WB (G : FiniteGrp) (a b : G) : G:=a*b
lemma ßb {n : ℕ} (t : ῗ n) (a b : î n) :
   WB (Ὗ t) a b=t.1 a b :=
 Ą (Ą t.2.choose_spec a) b
def YQ {n : ℕ} (t : ῗ n) :
   ⅍ (isIsomorphicSetoid ĵ) :=
 Quotient.mk _ (Ὗ t)
lemma Vr {G H : FiniteGrp} (e : G ≃ H)
   (h : ∀ a b,e (WB G a b)=WB H (e a) (e b)) : ĥ (G ≅ H):=by
 let f : G ≃* H:={ e with map_mul' := h }
 exact ⟨InducedCategory.isoMk (F:=ᾀ) f.toGrpIso⟩
lemma VR (n : ℕ) : range (@YQ n)=y5 n:=by
 ext c
 constructor
 · rintro ⟨t,rfl⟩
   exact ⟨Ὗ t,Ĭ n,rfl⟩
 · rintro ⟨G,Á,rfl⟩
   let e:=((Nat.equivFinOfCardPos (α := G) ᾼ.ne').trans
     (finCongr Á)).symm
   let À:=e.group
   let t : ῗ n:=⟨À.mul,À,rfl⟩
   refine ⟨t,Ᾰ ?_⟩
   apply Vr e
   intro a b
   exact (ó (fun z↦e z) (ßb t a b)).trans (e.apply_symm_apply (e a*e b))
lemma vN (n : ℕ) : (y5 n).Finite:=by
 rw [← VR]
 exact Set.finite_range _
end
section
variable {I J : ê} {p : ℕ}
abbrev Ď (R : J → ķ I):=PresentedGroup (range R)
def Ų (R : J → ķ I) (c : J → î p) : Unit ⊕ (I ⊕ J) → ķ (Ἳ I)
 | .inl _=>Ż none^p
 | .inr (.inl i) => ⁅Ż (none : Ἳ I),Ż (some i)⁆
 | .inr (.inr j)=>ἵ some (R j)*(Ż none^(c j).val)⁻¹
abbrev ϥ (R : J → ķ I) (c : J → î p):=Ď (Ų R c)
def z (R : J → ķ I) (c : J → î p) : ϥ R c:=PresentedGroup.of none
def 𝓬 (R : J → ķ I) (c : J → î p) (i : I) : ϥ R c:=PresentedGroup.of (some i)
lemma Ῐ {A B : ê} (S : B → ķ A) (j : B) :
   Ϝ (range S) (S j)=1 :=
 PresentedGroup.one_of_mem ⟨j,rfl⟩
lemma 𝓭 (R : J → ķ I) (c : J → î p) : z R c^p=1:=by
 simpa only [Ų,Ϗ,z,PresentedGroup.of] using Ῐ (Ų R c) (.inl ())
lemma Ky (R : J → ķ I) (c : J → î p) (i : I) :
   Commute (z R c) (𝓬 R c i):=by
 apply commutatorElement_eq_one_iff_commute.mp
 simpa only [Ų,ŋ,z,𝓬,PresentedGroup.of] using
   Ῐ (Ų R c) (.inr (.inl i))
lemma Wk (R : J → ķ I) (c : J → î p) :
   z R c ∈ center (ϥ R c):=by
 rw [Subgroup.center_eq_iInf (𝔀 (range (Ų R c)))]
 simp only [Subgroup.mem_iInf,Subgroup.mem_centralizer_singleton_iff]
 rintro _ ⟨_ | i,rfl⟩
 · rfl
 · exact (Ky R c i).eq
instance zct (R : J → ķ I) (c : J → î p) :
   (zpowers (z R c)).Normal where
 conj_mem n hn g:=by
   have hcenter : n ∈ center (ϥ R c):=(ἄ.mpr (Wk R c)) hn
   have hc:=à hcenter g
   rwa [hc,Ź]
def ῇ (R : J → ķ I) (c : J → î p) : ķ I →* ϥ R c :=
 (Ϝ (range (Ų R c))).comp (ἵ some)
lemma ßc (R : J → ķ I) (c : J → î p) (j : J) :
   ῇ R c (R j)=z R c^(c j).val:=by
 apply eq_of_mul_inv_eq_one
 simpa only [Ų,ù,map_inv,Ϗ,ῇ,ℵ,z,PresentedGroup.of]
   using Ῐ (Ų R c) (.inr (.inr j))
def Ὣ (R : J → ķ I) (c : J → î p) :
   Ď R →* (ϥ R c ⧸ zpowers (z R c)) :=
 ώ _ ((ą _).comp (ῇ R c)) (by
   apply Å
   rintro _ ⟨j,rfl⟩
   change (ą _) (ῇ R c (R j))=1
   rw [ßc,QuotientGroup.mk'_apply,ī]
   exact 𝔧 _ (ℷ _) _)
lemma Jn (R : J → ķ I) (c : J → î p) (i : I) :
 Ὣ R c (PresentedGroup.of i)=(ą _) (𝓬 R c i):=by rfl
lemma x8 (R : J → ķ I) (c : J → î p) :
   õ (Ὣ R c):=by
 intro y
 obtain ⟨x,rfl⟩:=ď (zpowers (z R c)) y
 have h : (Ὣ R c).range.comap (ą (zpowers (z R c))) = ⊤ := by
   apply Ἂ
   rw [← 𝔀 (range (Ų R c))]
   apply (ı _).mpr
   rintro _ ⟨_ | i,rfl⟩
   · change (ą (zpowers (z R c))) (z R c) ∈ (Ὣ R c).range
     have À : (ą (zpowers (z R c))) (z R c)=1 :=
       (ī _).mpr (ℷ _)
     rw [À]
     exact ℾ _
   · exact ⟨PresentedGroup.of i,Jn R c i⟩
 exact (show x ∈ (Ὣ R c).range.comap (ą _) by rw [h]; trivial)
lemma Wj (R : J → ķ I) (c : J → î p) [ò (Ď R)] (À : 0 < p) :
   card (ϥ R c) ≤ card (Ď R)*p:=by
 let N:=zpowers (z R c)
 have Á : card N ≤ p:=by
   rw [show card N=orderOf (z R c) from Ἕ _]
   exact Ᾱ À (orderOf_dvd_iff_pow_eq_one.mpr (𝓭 R c))
 rw [Ķ (Subgroup.groupEquivQuotientProdSubgroup (s:=N)),Š]
 exact ġ (Ϛ (Ὣ R c) (x8 R c)) Á
lemma ZI (R : J → ķ I) (c : J → î p) [ò (Ď R)] (hp : 0 < p) :
   ò (ϥ R c):=by
 let N:=zpowers (z R c)
 have À:=orderOf_dvd_iff_pow_eq_one.mpr (𝓭 R c)
 let : ò N:=ᾬ (by rw [show card N=orderOf (z R c) from Ἕ _]; exact fun e↦by simp [e] at À; omega)
 let : ò (ϥ R c ⧸ N):=ŭ (Ὣ R c) (x8 R c)
 exact ᾂ _ (Subgroup.groupEquivQuotientProdSubgroup (s:=N)).symm
lemma Jk {U Q : ê} [ð U] [ð Q] [ò U]
   (R : J → ķ I) (q : U →* Q) (À : õ q)
   (u : U) (Á : orderOf u=p) (Â : u ∈ center U)
   (Ã : q.ker=zpowers u) (e : Ď R →* Q) (Ä : õ e) :
   ∃ c : J → î p,∃ f : ϥ R c →* U,õ f:=by
 choose x hx using (fun i : I↦À (e (PresentedGroup.of i)))
 let X:=὘ x
 have Å : q.comp X=e.comp (Ϝ (range R)) :=
   ἅ _ _ (fun i↦by simpa [X,PresentedGroup.of] using hx i)
 have Æ (j : J) : X (R j) ∈ zpowers u:=by
   rw [← Ã,ᾳ]
   change (q.comp X) (R j)=1
   rw [Å,ℵ,Ῐ,map_one]
 have Ç (j : J) : ∃ t : î p,X (R j)=u^t.1:=by
   have h:=(𝕵 u).mem_zpowers_iff_mem_range_orderOf.mp (Æ j)
   obtain ⟨k,Ò,Ó⟩:=Ἔ.mp h
   exact ⟨⟨k,Á ▸ ℻.mp Ò⟩,Ó.symm⟩
 choose c hc using Ç
 let y : Ἳ I → U:=fun o↦o.elim u x
 let Y:=὘ y
 have È : Y (Ż none)=u:=by simp [Y,y]
 have É (i : I) : Y (Ż (some i))=x i:=by simp [Y,y]
 have Ê : Y.comp (ἵ some)=X:=ἅ _ _ (fun i↦by simp [Y,X,y])
 have Ë : ∀ w ∈ range (Ų R c),Y w=1:=by
   rintro w ⟨(_ | (i | j)),rfl⟩
   · simpa only [Ų,Ϗ,È,← Á] using pow_orderOf_eq_one u
   · rw [Ų,ŋ,È,É,ŏ]
     exact (à Â _).symm
   · simp only [Ų,ù,map_inv,Ϗ,È]
     change (Y.comp (ἵ some)) (R j)*(u^(c j).val)⁻¹ = 1
     rw [Ê,hc,ἇ]
 let f : ϥ R c →* U:=PresentedGroup.toGroup Ë
 have Ì (i : Ἳ I) : f (PresentedGroup.of i)=y i:=PresentedGroup.toGroup.of Ë
 have Í : (q.comp f).comp (ῇ R c)=e.comp (Ϝ (range R)):=by
   apply ἅ
   intro i
   change q (f (PresentedGroup.of (some i)))=e (PresentedGroup.of i)
   rw [Ì]
   exact hx i
 refine ⟨c,f,?_⟩
 have Î : u ∈ f.range:=⟨PresentedGroup.of none,Ì none⟩
 have Ï : q.ker ≤ f.range:=Ã ▸ (ἄ.mpr Î)
 intro a
 obtain ⟨b,Ô⟩:=Ä (q a)
 obtain ⟨w,rfl⟩:=ℯ (range R) b
 let v:=ῇ R c w
 have Ð : q (f v)=q a:=(Ō Í w).trans Ô
 have Ñ : a*(f v)⁻¹ ∈ q.ker:=by rw [ᾳ,ù,map_inv,Ð,ἇ]
 obtain ⟨r,Õ⟩:=Ï Ñ
 exact ⟨r*v,by rw [ù,Õ,ℸ]⟩
lemma Qh {p k : ℕ} [Fact p.Prime] {G : ê} [ð G] [ò G]
   (h : card G=p^(k+1)) :
   ∃ u : G,u ∈ center G ∧ orderOf u=p:=by
 obtain ⟨j,À,Á⟩:=𝕏 h (by omega)
 obtain ⟨t,Â⟩:=exists_prime_orderOf_dvd_card' (G:=center G) p
   (Á ▸ (ᾅ _ (ᾄ À)))
 exact ⟨t.1,t.2,(𝔒 t).trans Â⟩
lemma ᾕ {G : ê} [ð G] (u : G) (À : u ∈ center G) :
   (zpowers u).Normal where
 conj_mem n hn g:=by
   rwa [(à ((ἄ.mpr À) hn) g),Ź]
lemma Ῑ {G : ê} [ð G] {u : G}
   [_n : (zpowers u).Normal] {p k : ℕ} (À : 0 < p)
   (Á : orderOf u=p) (h : card G=p^(k+1)) :
   card (G ⧸ zpowers u)=p^k:=by
 apply 𝖋 À
 calc
   p*card (G ⧸ zpowers u)=card (zpowers u)*(zpowers u).index:=by
     rw [Ἕ,Á,𝓒]
   _=card G:=𝕭 _
   _=p*p^k:=by rw [h,ϊ,὜]
end
def Μ : ℕ → ê
 | 0=>Empty
 | k+1=>Ἳ (Μ k)
def ϴ : ℕ → ê
 | 0=>Empty
 | k+1=>Unit ⊕ (Μ k ⊕ ϴ k)
def ὀ (p : ℕ) : ℕ → ê
 | 0=>Unit
 | k+1=>ὀ p k × (ϴ k → î p)
def ὁ {p : ℕ} : {k : ℕ} → ὀ p k → ϴ k → ķ (Μ k)
 | 0,_,r=>nomatch r
 | k+1,c,r=>Ų (ὁ (k:=k) c.1) c.2 r
instance zcr (k : ℕ) : ò (Μ k):=by
 induction k with
 | zero=>exact inferInstanceAs (ò Empty)
 | succ k ih=>exact inferInstanceAs (ò (Ἳ (Μ k)))
instance zcs (k : ℕ) : ò (ϴ k):=by
 induction k with
 | zero=>exact inferInstanceAs (ò Empty)
 | succ k ih=>exact inferInstanceAs (ò (Unit ⊕ (Μ k ⊕ ϴ k)))
lemma J8 (k : ℕ) : card (Μ k)=k:=by
 induction k with
 | zero=>simp [Μ]
 | succ k À =>
   change card (Ἳ (Μ k))=k+1
   let:=Ń (Μ k)
   simpa only [Nat.card_eq_fintype_card,Fintype.card_option] using congrArg (· + 1) À
lemma ZS (k : ℕ) : 2*card (ϴ k)=k*(k+1):=by
 induction k with
 | zero=>simp [ϴ]
 | succ k À =>
   change 2*card (Unit ⊕ (Μ k ⊕ ϴ k))=(k+1)*(k+1+1)
   simp only [᾽,Nat.card_unique,J8]
   nlinarith only [À]
section
open CategoryTheory
abbrev ἒ {p k : ℕ} (c : ὀ p k):=Ď (ὁ c)
lemma XK {p : ℕ} (c : ὀ p 0) : Subsingleton (ἒ c):=by
 let : Ἱ (Μ 0):=inferInstanceAs (Ἱ Empty)
 have h:=𝔀 (range (ὁ c))
 rw [Set.range_eq_empty (PresentedGroup.of : Μ 0 → ἒ c),Subgroup.closure_empty] at h
 exact (subsingleton_iff_forall_eq (1 : ἒ c)).2 (fun g ↦
   ((Subgroup.eq_bot_iff_forall _).mp h.symm) g trivial)
lemma XS {p : ℕ} (À : 0 < p) (k : ℕ) (c : ὀ p k) : ò (ἒ c):=by
 induction k with
 | zero=>let:=XK c; infer_instance
 | succ k Á =>
   let : ò (ἒ c.1):=Á c.1
   exact ZI (ὁ c.1) c.2 À
lemma YI {p : ℕ} (À : 0 < p) (k : ℕ) (c : ὀ p k) : card (ἒ c) ≤ p^k:=by
 induction k with
 | zero =>
   let:=XK c
   rw [Nat.card_unique,ᾊ]
 | succ k Á =>
   let : ò (ἒ c.1):=XS À _ _
   exact (Wj (ὁ c.1) c.2 À).trans (by
     rw [ϊ]; exact ἳ _ (Á c.1))
lemma JF {p : ℕ} (À : p.Prime) (k : ℕ) (G : ê) [ð G] [ò G]
   (Á : card G=p^k) :
   ∃ c : ὀ p k,∃ f : ἒ c →* G,õ f:=by
 let : Fact p.Prime:=⟨À⟩
 induction k generalizing G with
 | zero =>
   let : Subsingleton G:=(𝔅.mp (Á.trans (ᾊ _))).1
   exact ⟨(),1,fun g↦⟨1,𝓞 _ _⟩⟩
 | succ k Æ =>
   obtain ⟨u,Â,Ã⟩:=Qh Á
   let N:=zpowers u
   let : N.Normal:=ᾕ u Â
   obtain ⟨c,f,Ä⟩:=Æ (G ⧸ N) (Ῑ À.pos Ã Á)
   obtain ⟨j,v,Å⟩:=Jk (ὁ c) (ą N) (ď N)
     u Ã Â (Ŀ N) f Ä
   exact ⟨(c,j),v,Å⟩
end
section
open CategoryTheory
variable {p m : ℕ} {G Q : ê} [ð G] [ð Q] [ò G] [ò Q]
lemma ℎ (À : p.Prime) (Á : ϰ p G)
   (N : Ā G) [N.Normal] (Â : p ∣ card N) :
   ∃ u : G,u ∈ N ∧ u ∈ center G ∧ orderOf u=p:=by
 let _ : Fact p.Prime:=⟨À⟩
 have hp' := Á.of_equiv 𝖘
 have Ã : (1 : N) ∈ MulAction.fixedPoints (ConjAct G) N:=fun _↦smul_one _
 obtain ⟨b,Æ,Ç⟩:=hp'.exists_fixed_point_of_prime_dvd_card_of_fixed_point N Â Ã
 let C:=N ⊓ center G
 have Ä : (b : G) ∈ center G:=by
   apply á
   intro g
   have h:=ó ((↑) : N → G) (Æ (𝖘 g))
   exact mul_inv_eq_iff_eq_mul.mp h
 have Å:=(Subgroup.nontrivial_iff_exists_ne_one C).mpr
   ⟨b,⟨b.2,Ä⟩,fun e↦Ç (ö e.symm)⟩
 obtain ⟨k,È,É⟩:=(Á.to_subgroup C).nontrivial_iff_card.mp Å
 obtain ⟨u,Ê⟩:=exists_prime_orderOf_dvd_card' (G:=C) p (É ▸ ᾅ _ (ᾄ È))
 exact ⟨u,u.2.1,u.2.2,(𝔒 u).trans Ê⟩
omit [ò G] [ò Q] in
lemma ἢ (À : p.Prime) {e : ℕ} (Á : card G=p^(m+e))
   (Â : card Q=p^m) (f : G →* Q) (Ã : õ f) :
   card f.ker=p^e:=by
 apply 𝖋 (n:=p^m) (pow_pos À.pos _)
 calc
   p^m*card f.ker=f.ker.index*card f.ker:=by
     rw [Ἒ,Ῡ f Ã]
     simp [Â]
   _=card G:=f.ker.index_mul_card
   _=p^m*p^e:=Á.trans (û _ _ _)
end
lemma JL {U V W : Type*} [ĺ U] [ĺ V] [ĺ W]
   [Ł ï U] [Ł ï V] [Ł ï W] [ò U] [ò V]
   (f : U →ₗ[ï] V) (g : V →ₗ[ï] W) :
   finrank ï ((g.comp f).ker) ≤
     finrank ï (g.ker)+finrank ï (f.ker):=by
 let h : ((g.comp f).ker) →ₗ[ï] (g.ker) :=
   (f.comp ((g.comp f).ker).subtype).codRestrict _ (fun u↦u.2)
 let k : (h.ker) →ₗ[ï] (f.ker):={
   toFun:=fun x↦⟨x.1.val,ó Ĝ x.2⟩
   map_add' := fun _ _↦rfl
   map_smul' := fun _ _↦rfl }
 have h1 := τ h
 have h2 := ᾲ (h.range)
 have h0 := ὺ (f:=k)
   (show è k from fun _ _ h↦ö (ö (ó (fun z : f.ker↦z.1) h)))
 omega
lemma ℏ {Q Y : ê} [ð Q] [ò Q] [ð Y] [ò Y] {m : ℕ}
   (À : card Q=2^m) (j : ℕ) (Á : card Y=2^(m+j))
   (f : Y→*Q) (Â : õ f) (hΦ : f.ker ≤ frattini Y) :
   finrank ï ((Į f).ker)+Đ Y ≤ j*Ρ Q+Đ Q ∧ Ρ Y=Ρ Q:=by
 induction j generalizing Y with
 | zero =>
   let i:=ἃ f ((ύ f).2 ⟨Â,Á.trans À.symm⟩)
   have Ã : (Į i.toMonoidHom).ker=⊥ := ἲ.mpr (v3 i)
   change finrank ï ((Į i.toMonoidHom).ker)+_≤_ ∧ _
   have Ä : finrank ï ((Į i.toMonoidHom).ker)=0:=by rw [Ã];exact finrank_bot ..
   exact ⟨by rw [Ä,ň,zero_mul,ň];exact (J1 i).le,Q9 i⟩
 | succ j Ù =>
   have Å:=ἢ Ι Á À f Â
   obtain ⟨u,Ñ,Ò,Ó⟩:=ℎ Ι (Α Á) f.ker
     (Å ▸ ᾅ 2 (ℼ j))
   let N:=zpowers u
   let _ : N.Normal:=ᾕ u Ò
   let q:=ą N
   have Æ:=ď N
   have Ç : N ≤ f.ker:=ἄ.mpr Ñ
   let F:=ώ N f Ç
   have È : õ F:=fun x↦by obtain ⟨a,rfl⟩:=Â x;exact ⟨q a,rfl⟩
   have É : F.ker ≤ frattini (Y ⧸ N):=by
     intro w Ð
     obtain ⟨a,rfl⟩:=Æ w
     exact K Æ (hΦ (show a∈f.ker from Ð))
   have Ê:=Ῑ å Ó (k:=m+j) Á
   obtain ⟨Ô,Õ⟩:=Ù Ê F È É
   have Ë : q.ker=N:=Ŀ _
   have Ì : card q.ker=2:=by rw [Ë];exact (Ἕ u).trans Ó
   have Í : q.ker ≤ center Y:=Ë.le.trans (ἄ.mpr Ò)
   obtain ⟨Ö,Ø⟩:=Vh q Æ Í Ì (Ë.le.trans (Ç.trans hΦ))
   have Î : F.comp q=f:=rfl
   let _ : ò (ő Q ⧸ ě Q):=ŭ _ (Ŋ (ě Q))
   let _ : ò (ő (Y ⧸ N) ⧸ ě (Y ⧸ N)):=ŭ _ (Ŋ (ě (Y ⧸ N)))
   have Ï:=JL (Į F) (Į q)
   rw [←kz,Î] at Ï
   change finrank ï ((Į F).ker)+Đ (Y ⧸ N) ≤ j*Ρ Q+Đ Q at Ô
   change Ρ (Y ⧸ N)=Ρ Q at Õ
   rw [Õ] at Ö
   rw [𝓨]
   exact ⟨by omega,Ø.trans Õ⟩
lemma Ὤ (d : ℕ) : card (ā d)=2^d:=by
 change card (î d→ï)=_
 rw [Ņ,Ĩ,Ĭ]
lemma ᾖ (d : ℕ) : Ρ (ā d)=d:=by
 change finrank ï (ē (ā d))=_
 rw [(𝒜 d).finrank_eq,ἰ,ū]
lemma wi {U : ê} [ĺ U] [Ł ï U] (A : č ï U) {ι : ê} (B : Ὸ ι ï A) : LinearIndependent ï (fun i↦(B i).val) :=
 B.linearIndependent.map' A.subtype A.ker_subtype
set_option maxHeartbeats 500000 in
lemma Xr {Y : ê} [ð Y] [ò Y] {d n r : ℕ}
   (À : card Y=2^(d+n)) (f : Y→*ā d) (Á : õ f)
   (hΦ : f.ker ≤ frattini Y) (A : č ï (ē Y)) (Â : finrank ï A=r)
   (Ã : ÿ Y) (Ä : 2 < r) :
   card {x : (ĉ f).range // ∀a : A,ō a.1 (Ã+x.1)=0}*2^(d.choose 2)
   ≤ card ((ĉ f).range)*2^(3*(d*n+(d*(d-1)/2+d)-Đ Y)/(r-2)):=by
 let : ò (ÿ Y):=ŭ _ (Ŋ _)
 obtain ⟨Ë,Ì⟩:=ℏ (Ὤ d) n À f Á hΦ
 rw [ᾖ,ℌ,ř n d] at Ë
 have Å : finrank ï ((Į f).ker)≤ d*n+(d*(d-1)/2+d)-Đ Y:=by omega
 let F:=ŵ f
 have Æ : è F:=by
   intro a b eq
   apply ö;funext x
   obtain ⟨y,rfl⟩:=Á x
   exact ó (fun χ : ē Y↦χ.val y) eq
 have Ç:=(𝕉 Ì.symm).1 Æ
 let B:=(ᾁ ï A).reindex (finCongr Â)
 choose a ha using fun i↦Ç (B i).val
 have È : LinearIndependent ï a:=by
   apply LinearIndependent.of_comp F
   have eq : F ∘ a=fun i↦(B i).val:=funext ha
   rw [eq]
   exact wi A B
 have É:=VF f a È Ã Ä _ Å
 let X:={x : (ĉ f).range // ∀z : A,ō z.1 (Ã+x.1)=0}
 let T:={x : (ĉ f).range // ∀i,ō (ŵ f (a i)) (Ã+x.1)=0}
 let Ê (x : X) : T:=⟨x.1,fun i↦by change ō (F (a i)) _=0;rw [ha];exact x.2 (B i)⟩
 exact (đ _ (Ę Ê (fun x z h↦ö (ó (fun v:T↦v.1) h)))).trans É
def Ϻ (b r : ℕ) : ℕ := ∏i ∈ ϯ r,(b-2^i)
lemma YK (b r : ℕ) : Ϻ b r ≤ b^r:=by
 have h:=ᾰ (s:=ϯ r) (f:=fun i↦b-2^i) (g:=fun _↦b)
   (fun i _↦἟ _ _)
 simpa [Ϻ] using h
lemma WA (b r : ℕ) (h : 2^r ≤ b) :
   b^r*b ≤ Ϻ b r*b+(2^r-1)*b^r:=by
 induction r with
 | zero=>simp [Ϻ]
 | succ r È =>
   have À:=(ß (𝓩 r)).trans h
   have Á:=Nat.sub_add_cancel À
   have Â:=YK b r
   have Ã:=đ b (È À)
   have Ä:=đ (2^r*b) Â
   have Å := Nat.sub_add_cancel (show 1 ≤ 2^r from ź _)
   have Æ := Nat.sub_add_cancel (show 1 ≤ 2^(r+1) from ź _)
   have Ç : Ϻ b (r+1)=Ϻ b r*(b-2^r):=𝔋 ..
   simp only [Ç,ϊ]
   rw [ϊ] at Æ
   nlinarith only [Ã,Ä,ó (fun t↦t*(Ϻ b r*b)) Á,
     ó (fun t↦t*(b^r*b)) Å,ó (fun t↦t*(b^r*b)) Æ]
lemma KP (k r : ℕ) (À : r ≤ k) :
   2^(k*r) ≤ 4*(∏i : î r,(2^k-2^i.1)):=by
 rw [Fin.prod_univ_eq_prod_range (fun i : ℕ↦2^k-2^i) r]
 change 2^(k*r) ≤ 4*Ϻ (2^k) r
 rw [ŀ]
 cases r with
 | zero=>simp [Ϻ]
 | succ n =>
   let b:=2^k
   have Á : 2^n*2 ≤ b:=by simpa only [ϊ] using (𝓘 (n:=2) (by decide) À)
   have Â:=WA b n (by omega)
   have Ã:=Nat.sub_add_cancel (show 1 ≤ 2^n from ź _)
   have Ä : b^n*b ≤ 2*(Ϻ b n)*b:=by
     nlinarith only [Â,đ (b^n) Á,ó (fun t↦t*b^n) Ã]
   have Å : 0 < b:=by dsimp [b];positivity
   have Æ:=(῭ Ä Å)
   have Ç : b ≤ 2*(b-2^n):=by omega
   have È:=ġ Æ Ç
   have É : Ϻ b (n+1)=Ϻ b n*(b-2^n):=𝔋 ..
   change b^(n+1) ≤ _
   rw [ϊ,É]
   nlinarith only [È]
section
open Finset
abbrev ἓ (k r : ℕ) := ∏i : î r,(2^k-2^i.1)
lemma Zc {X T : Type*} [ò X] [ĺ T] [Ł ï T] [ò T]
   (S : X→č ï T) {r a M B : ℕ} (À : r ≤ a) (Á : a ≤ finrank ï T)
   (Â : ∀v : î r→T,LinearIndependent ï v →
     card {x : X // ∀i,v i ∈ S x}*M ≤ B) :
   card {x : X // a ≤ finrank ï (S x)}*ἓ a r*M ≤
     ἓ (finrank ï T) r*B:=by
 let Ã:={x : X // a ≤ finrank ï (S x)}
 let Ä:={v : î r→T // LinearIndependent ï v}
 let _:=Ń Ã
 let _:=Ń Ä
 let R (x : Ã) (v : Ä) := ∀i,v.1 i∈S x.1
 let left (x : Ã):=(univ : į Ä).bipartiteAbove R x
 let right (v : Ä):=(univ : į Ã).bipartiteBelow R v
 have Å (x : Ã) : ἓ a r ≤ (left x).card:=by
   let U:=S x.1
   let f (v : {u : î r→U // LinearIndependent ï u}) : left x :=
     ⟨⟨fun i↦(v.1 i).val,v.2.map' _ U.ker_subtype⟩,mem_filter.mpr ⟨mem_univ _,fun i↦(v.1 i).2⟩⟩
   have Æ : è f:=by
     intro u v h
     apply ö
     funext i
     exact ö (ó (fun z : left x↦z.1.val i) h)
   have le:=Ę f Æ
   rw [𝕴 (À.trans x.2),Ἰ,𝓑] at le
   exact (prod_le_prod' (fun (i : î r) _↦𝖄 (𝓘 (n:=2) (by decide) x.2) (2^i.1))).trans le
 have Ç (v : Ä) : (right v).card*M ≤ B:=by
   let f (x : right v) : {z : X // ∀i,v.1 i∈S z} :=
     ⟨x.1.val,(mem_filter.mp x.2).2⟩
   have Æ : è f:=fun _ _ h↦ö (ö (ó (fun t : {z : X // ∀i,v.1 i∈S z}↦t.1) h))
   have le:=Ę f Æ
   rw [𝓑] at le
   exact (đ _ le).trans (Â v.1 v.2)
 have È:=(univ : į Ã).card_nsmul_le_sum _ _ (fun x _↦Å x)
 have É:=(univ : į Ä).sum_le_card_nsmul _ _ (fun v _↦Ç v)
 have Ê : (∑x : Ã,(left x).card)=(∑v : Ä,(right v).card) :=
   Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
 simp only [ⅅ,card_univ] at È É
 rw [←sum_mul,←Ê] at É
 have Ë:=(đ M È).trans É
 rw [←é,←é] at Ë
 simpa only [Nat.cast_id,Ä,Ã,𝕴 (À.trans Á),Ἰ,ἓ] using Ë
end
section
variable {G : Type*} [ð G]
def 𝒯 (v : ÿ G) : ē G →ₗ[ï] (ő G ⧸ ě G) where
 toFun a:=ō a v
 map_add' a b:=by
   induction v using Ἦ with
   | _ u =>
     change (ě G).mkQ _=(ě G).mkQ _+(ě G).mkQ _
     rw [←map_add];congr 1;funext x y z
     change (a.1 x+b.1 x)*u.1.val y z=a.1 x*u.1.val y z+b.1 x*u.1.val y z
     rw [add_mul]
 map_smul' k a:=by
   induction v using Ἦ with
   | _ u =>
     change (ě G).mkQ _=k • (ě G).mkQ _
     rw [←map_smul];congr 1;funext x y z
     change (k*a.1 x)*u.1.val y z=k*(a.1 x*u.1.val y z)
     rw [mul_assoc]
def ϔ (v : ÿ G):=finrank ï ((𝒯 v).ker)
lemma jd (c : ì G) : ϔ (΢ c)=finrank ï (ᾏ c):=by
 have eq : 𝒯 (΢ c)=ῒ c:=Ů (xZ c)
 rw [ϔ,eq]
end
lemma XJ {Y : ê} [ð Y] [ò Y] {d n : ℕ}
   (À : card Y=2^(d+n)) (f : Y→*ā d) (Á : õ f)
   (hΦ : f.ker ≤ frattini Y) (Â : 1 ≤ d) (Ã : ÿ Y) :
   card {x : (ĉ f).range // 0 < ϔ (Ã+x.1)}*2^(d*(d-1)/2+d) ≤
     (2^d-1)*(card ((ĉ f).range)*2^(d*n+(d*(d-1)/2+d)-Đ Y)):=by
 let : ò (ÿ Y):=ŭ _ (Ŋ _)
 obtain ⟨Ì,Í⟩:=ℏ (Ὤ d) n À f Á hΦ
 rw [ᾖ,ℌ,ř n d] at Ì
 have Ä : finrank ï (ē Y)=d:=Í.trans (ᾖ d)
 let Å := d*n+(d*(d-1)/2+d)-Đ Y
 have Æ : finrank ï ((Į f).ker) ≤ Å := by dsimp [Å];omega
 have Ç : è (ŵ f):=by
   intro a b eq;apply ö;funext x;obtain ⟨y,rfl⟩:=Á x
   exact ó (fun h : ē Y↦h.1 y) eq
 have È:=(𝕉 Í.symm).1 Ç
 let L:=(ĉ f).range
 let S (x : L):=(𝒯 (Ã+x.1)).ker
 have h:=Zc S (r:=1) (a:=1) ᾋ (Ä ▸ Â)
   (M:=2^(Đ (ā d))) (B:=card L*2^Å) (by
     intro v Ë
     obtain ⟨a,Î⟩:=È (v 0)
     have É : a≠0:=fun eq↦Ë.ne_zero 0 (Î.symm.trans (eq ▸ map_zero _))
     let I:={x : L // ∀i,v i∈S x}
     let T:={x : L // ō (ŵ f a) (Ã+x.1)=0}
     let m (x : I) : T:=⟨x.1,by rw [Î];exact x.2 0⟩
     have Ê:=Ę m (fun _ _ eq↦ö (ó (fun z:T↦z.1) eq))
     exact (đ _ Ê).trans (Q4 f a É Ã _ Æ))
 simpa only [S,ϔ,Nat.succ_le_iff,ἓ,Fin.prod_univ_one,Fin.val_zero,ᾊ,
   Ä,ℌ,one_pow,show 2^1-1=1 by decide,mul_one] using h
def 𝔿 {Y : Type*} [ð Y] (v : ÿ Y) := ∃a : ē Y,(𝓫 Y-ō a) v=0
def ᾶ {Y : Type*} [ð Y] (v : ÿ Y):=0 < ϔ v ∨ 𝔿 v
lemma Yt {Y : Type*} [ð Y] (c : ì Y) :
   𝔿 (΢ c) ↔ ἠ c=1:=by
 rw [Vn]
 constructor
 · rintro ⟨a,À⟩
   refine ⟨a,?_⟩
   exact (ἷ.mp (show Ἷ c-ῒ c a=0 from by
     rw [←w7,←xZ];exact À)).symm
 · rintro ⟨a,À⟩
   refine ⟨a,?_⟩
   change 𝓫 Y (΢ c)-ō a (΢ c)=0
   rw [ἷ,w7]
   exact À.symm.trans (xZ c a).symm
lemma Jp {Y : Type*} [ð Y] (c : ì Y) :
   ᾶ (΢ c) ↔ 0 < finrank ï (ᾏ c) ∨ ἠ c=1:=by
 rw [ᾶ,jd,Yt]
section
variable {I J : ê} {p : ℕ}
def ϻ (w : ķ I) : ķ (Ἳ I) →* ķ I :=
 ὘ (fun o↦o.elim w Ż)
def ᾗ (R : J → ķ I) (c : J → î p) (w : ķ I) :
 Unit ⊕ (I ⊕ J) → ķ I:=fun r↦ϻ w (Ų R c r)
def J3 (R : J → ķ I) (c : J → î p) (w : ķ I) :
   ϥ R c →* Ď (ᾗ R c w) :=
 PresentedGroup.map (ϻ w) (by rintro _ ⟨r,rfl⟩; exact ⟨r,rfl⟩)
lemma W2 (R : J → ķ I) (c : J → î p) (w : ķ I) (a : ķ (Ἳ I)) :
 J3 R c w (Ϝ _ a)=Ϝ _ (ϻ w a):=rfl
lemma K2 (R : J → ķ I) (c : J → î p) (w : ķ I) :
   õ (J3 R c w):=by
 have À : (ϻ w).comp (ἵ some)=MonoidHom.id _ :=
   ἅ _ _ (fun i↦by simp [ϻ])
 intro x
 obtain ⟨a,rfl⟩:=ℯ _ x
 refine ⟨Ϝ _ (ἵ some a),?_⟩
 rw [W2]
 exact ó (Ϝ _) (Ō À a)
end
abbrev ŧ (r : ℕ):={c : î r → î 2 // c ≠ 0}
lemma Kz {r : ℕ} (c : ŧ r) : ∃ j,(c.1 j).val=1:=by
 by_contra! h
 apply c.2
 funext j
 apply ´
 change (c.1 j).val=0
 have:=h j
 have:=(c.1 j).isLt
 omega
def Τ {r : ℕ} (c : ŧ r) : î r:=(Kz c).choose
lemma WX {r : ℕ} (c : ŧ r) : (c.1 (Τ c)).val=1:=(Kz c).choose_spec
abbrev 𝓮 (d : ℕ) {r : ℕ} (c : ŧ r):=Unit ⊕ (î d ⊕ {j : î r // j ≠ Τ c})
lemma Wa (d : ℕ) {r : ℕ} (c : ŧ r) : Fintype.card (𝓮 d c)=r+d:=by
 have h:=(Τ c).isLt
 rw [𝔣,𝔣,𝓏]
 simp only [Fintype.card_unit,ϟ,Fintype.card_subtype_eq]
 omega
def W0 {d r : ℕ} (c : ŧ r) : 𝓮 d c → Unit ⊕ (î d ⊕ î r)
 | .inl u => .inl u
 | .inr (.inl i) => .inr (.inl i)
 | .inr (.inr j) => .inr (.inr j.1)
def ἀ {d r : ℕ} (R : î r → ä d) (c : ŧ r) :
   î (r+d) → ä d:=fun j ↦
 ᾗ R c.1 (R (Τ c)) (W0 c ((ὼ (Wa d c)).symm j))
lemma Kq {d r : ℕ} (R : î r → ä d) (c : ŧ r) :
   ᾗ R c.1 (R (Τ c)) (.inr (.inr (Τ c)))=1:=by
 have h : (ϻ (R (Τ c))).comp (ἵ some)=MonoidHom.id _ :=
   ἅ _ _ (fun i↦by simp [ϻ])
 have À (w : ä d) : ϻ (R (Τ c)) (ἵ some w)=w :=
   Ō h w
 simp only [ᾗ,Ų,WX,pow_one,ù,map_inv,À]
 simp [ϻ]
lemma K5 {d r : ℕ} (R : î r → ä d) (c : ŧ r) :
   Subgroup.normalClosure (range (ᾗ R c.1 (R (Τ c)))) =
     Subgroup.normalClosure (range (ἀ R c)):=by
 let e:=ὼ (Wa d c)
 have À (j : 𝓮 d c) : ᾗ R c.1 (R (Τ c)) (W0 c j) ∈
     Subgroup.normalClosure (range (ἀ R c)):=by
   apply Subgroup.subset_normalClosure
   exact ⟨e j,by simp [ἀ,e]⟩
 apply ť
 · apply Å
   rintro _ ⟨j,rfl⟩
   rcases j with u | (i | j)
   · exact À (.inl u)
   · exact À (.inr (.inl i))
   · by_cases he : j=Τ c
     · subst j; rw [Kq]; exact ℾ _
     · exact À (.inr (.inr ⟨j,he⟩))
 · apply Subgroup.normalClosure_mono
   rintro _ ⟨j,rfl⟩
   exact ⟨_,rfl⟩
def Ys {d r : ℕ} (R : î r → ä d) (c : ŧ r) :
   Ď (ᾗ R c.1 (R (Τ c))) ≃* Ď (ἀ R c) :=
 𝓊 (K5 R c)
def QR {d r : ℕ} (R : î r → ä d) (c : ŧ r) :
 ϥ R c.1 →* Ď (ἀ R c):=(Ys R c).toMonoidHom.comp (J3 R c.1 (R (Τ c)))
lemma v6 {d r : ℕ} (R : î r → ä d) (c : ŧ r) :
 õ (QR R c):=(Ys R c).surjective.comp (K2 R c.1 (R (Τ c)))
lemma WF {d r : ℕ} (R : î r → ä d) (c : ŧ r) [ò (Ď R)] :
   ò (Ď (ἀ R c)):=by
 let _:=ZI R c.1 (by decide)
 exact ŭ _ (v6 R c)
lemma ßd {d r : ℕ} (R : î r → ä d) (c : ŧ r) [ò (Ď R)] :
   card (Ď (ἀ R c)) ≤ card (Ď R)*2:=by
 let _:=ZI R c.1 (by decide)
 exact (Ϛ _ (v6 R c)).trans (Wj R c.1 (by decide))
section
variable {G H : ê} [ð G] [ð H] [ò G] [ò H] {d r : ℕ}
omit [ò H] in
lemma Kx {F : ê} [ð F] (q : G →* H) (hΦ : q.ker ≤ frattini G)
   (x : F →* G) (h : õ (q.comp x)) : õ x:=by
 apply ϫ.mp
 apply frattini_nongenerating
 apply Ἂ
 intro g _
 obtain ⟨w,hw⟩:=h (q g)
 have À : g*(x w)⁻¹ ∈ q.ker:=by
   simp_all
 have h' := (x.range ⊔ frattini G).mul_mem (show g*(x w)⁻¹ ∈ x.range ⊔ frattini G from (show frattini G ≤ x.range ⊔ frattini G from Ὼ) (hΦ À))
   (show x w ∈ x.range ⊔ frattini G from (show x.range ≤ x.range ⊔ frattini G from ᾇ) ⟨w,rfl⟩)
 simpa using h'
omit [ò H] in
lemma jN (R : î r → ä d) (g : Ď R →* H)
   (À : õ g) (Á : ∀v : Ď R →* G,¬õ v)
   (q : G →* H) (Â : õ q) (hΦ : q.ker ≤ frattini G)
   (u : G) (Ã : orderOf u=2) (Ä : u ∈ center G) (Å : q.ker=zpowers u) :
   ∃ c : ŧ r,∃ v : Ď (ἀ R c) →* G,õ v:=by
 choose x hx using (fun i : î d↦Â (g (PresentedGroup.of i)))
 let X:=὘ x
 have Æ : q.comp X=g.comp (Ϝ (range R)) :=
   ἅ _ _ (fun i↦by simpa [X,PresentedGroup.of] using hx i)
 have Ç:=Kx q hΦ X (Æ ▸ À.comp (ℯ _))
 have È (j : î r) : X (R j) ∈ zpowers u:=by
   rw [←Å,ᾳ]
   change (q.comp X) (R j)=1
   rw [Æ,ℵ,Ῐ,map_one]
 have É (j : î r) : ∃ a : î 2,X (R j)=u^a.1:=by
   obtain ⟨v,Ì,Ò⟩:=Ἔ.mp ((𝕵 u).mem_zpowers_iff_mem_range_orderOf.mp (È j))
   exact ⟨⟨v,Ã ▸ ℻.mp Ì⟩,Ò.symm⟩
 choose c hc using É
 have Ê : c≠0:=by
   intro h
   have Ë : ∀ w ∈ range R,X w=1:=by
     rintro w ⟨j,rfl⟩
     rw [hc,h]; exact ᾊ _
   let v:=ώ _ X (Å Ë)
   have Ì : õ v:=by
     intro a
     obtain ⟨w,rfl⟩:=Ç a
     exact ⟨Ϝ _ w,rfl⟩
   exact Á v Ì
 let t : ŧ r:=⟨c,Ê⟩
 have Í : X (R (Τ t))=u:=by rw [hc,show (c (Τ t)).val=1 from WX t,pow_one]
 let Y:=X.comp (ϻ (R (Τ t)))
 have Î : Y.comp (ἵ some)=X:=ἅ _ _ (fun i↦by simp [Y,X,ϻ])
 have Ï : Y (Ż none)=u:=by simpa [Y,ϻ] using Í
 have Ë (j : Unit ⊕ (î d ⊕ î r)) : Y (Ų R c j)=1:=by
   rcases j with _ | (i | j)
   · simpa only [Ų,Ϗ,Ï,←Ã] using pow_orderOf_eq_one u
   · rw [Ų,ŋ,Ï,ŏ]
     exact (à Ä _).symm
   · have Ð : Y (ἵ some (R j))=X (R j):=Ō Î (R j)
     rw [Ų,ù,map_inv,Ϗ,Ï,Ð,hc,ἇ]
 have Ñ : ∀ w ∈ range (ἀ R t),X w=1:=by
   rintro _ ⟨j,rfl⟩
   exact Ë _
 let v:=ώ _ X (Å Ñ)
 refine ⟨t,v,?_⟩
 intro a
 obtain ⟨w,rfl⟩:=Ç a
 exact ⟨Ϝ _ w,rfl⟩
omit [ò H] in
lemma Yp (R : î r → ä d) [ò (Ď R)] (g : Ď R →* H)
   (À : õ g) (Á : card (Ď R) < card G)
   (q : G →* H) (Â : õ q) (hΦ : q.ker ≤ frattini G)
   (u : G) (Ã : orderOf u=2) (Ä : u ∈ center G) (Å : q.ker=zpowers u) :
   ∃ c : ŧ r,∃ v : Ď (ἀ R c) →* G,õ v :=
 jN R g À (fun v Æ↦Á.not_ge (Ϛ v Æ))
   q Â hΦ u Ã Ä Å
end
section
open CategoryTheory
def ὂ (d r : ℕ) : ℕ → ℕ
 | 0=>r
 | j+1=>ὂ d r j+d
def Ϧ (d r : ℕ) : ℕ → ê
 | 0=>Unit
 | j+1=>Ϧ d r j × ŧ (ὂ d r j)
lemma 𝕀 (d r j : ℕ) : ὂ d r j=r+j*d:=by
 induction j with
 | zero=>simp [ὂ]
 | succ j À=>simp [ὂ,À,𝓨,ῶ]
def γ {d r : ℕ} (R : î r → ä d) :
   {j : ℕ} → Ϧ d r j → î (ὂ d r j) → ä d
 | 0,_=>R
 | _+1,c=>ἀ (γ R c.1) c.2
lemma Q2 {d r : ℕ} (R : î r → ä d) [ò (Ď R)]
   (j : ℕ) (c : Ϧ d r j) : ò (Ď (γ R c)):=by
 induction j with
 | zero=>exact inferInstanceAs (ò (Ď R))
 | succ j À =>
   let _:=À c.1
   exact WF (γ R c.1) c.2
lemma W8 {d r : ℕ} (R : î r → ä d) [ò (Ď R)]
   (j : ℕ) (c : Ϧ d r j) : card (Ď (γ R c)) ≤ card (Ď R)*2^j:=by
 induction j with
 | zero=>rw [ᾊ,𝓪]; exact Nat.le_refl _
 | succ j À =>
   let _:=Q2 R j c.1
   exact (ßd (γ R c.1) c.2).trans ((ἳ 2 (À c.1)).trans (by rw [ϊ,ἶ]))
variable {d r m : ℕ} {Q G : ê} [ð Q] [ð G] [ò Q] [ò G]
omit [ò Q] in
lemma Ko (R : î r → ä d) [ò (Ď R)] (À : card (Ď R)=2^m)
   (Á : Ď R →* Q) (Â : õ Á) (Ã : card Q=2^m)
   (j : ℕ) (Ä : card G=2^(m+j)) (f : G →* Q) (Å : õ f)
   (hΦ : f.ker ≤ frattini G) :
   ∃ c : Ϧ d r j,∃ v : Ď (γ R c) →* G,õ v:=by
 induction j generalizing G with
 | zero =>
   let e:=ἃ f ((ύ f).2 ⟨Å,Ä.trans Ã.symm⟩)
   exact ⟨(),e.symm.toMonoidHom.comp Á,e.symm.surjective.comp Â⟩
 | succ j Ò =>
   have Æ:=ἢ Ι Ä Ã f Å
   obtain ⟨u,Î,Ï,Ð⟩:=ℎ Ι (Α Ä) f.ker
     (Æ ▸ ᾅ 2 (ℼ j))
   let N:=zpowers u
   let _:=ᾕ u Ï
   let π := ą N
   have hπ := ď N
   have Ç:=ἄ.mpr Î
   let F:=ώ N f Ç
   have È : õ F:=fun x↦by
     obtain ⟨a,rfl⟩:=Å x
     exact ⟨π a,rfl⟩
   have É : F.ker ≤ frattini (G ⧸ N):=by
     intro w Í
     obtain ⟨a,rfl⟩:=hπ w
     exact (K hπ) (hΦ (show a∈f.ker from Í))
   have Ê:=Ῑ å Ð (k:=m+j) Ä
   obtain ⟨c,g,Ñ⟩:=Ò Ê F È É
   let _:=Q2 R j c
   have Ë : card (Ď (γ R c)) < card G:=by
     have h:=W8 R j c
     rw [À,←û] at h
     rw [Ä]
     exact h.trans_lt (𝓙 (by decide) (by omega))
   have Ì:=(Ŀ N).le.trans (Ç.trans hΦ)
   obtain ⟨t,w,Í⟩:=Yp (γ R c) g Ñ Ë π hπ Ì u Ð Ï (Ŀ N)
   exact ⟨(c,t),w,Í⟩
end
section
abbrev ś (q s : ℕ):=V q × V s
abbrev ἣ (n : ℕ):=(i : î n) × î i.1
abbrev Ὲ (q n : ℕ):=ἣ q ⊕ (î q × î n)
abbrev ξ (q n s : ℕ):=(Ὲ q n → ś q s) × (ἣ n → ś q s)
abbrev 𝒞 (q n s : ℕ):=(Ὲ q n → ś q s) × (ἣ n → V s)
variable {q n s : ℕ}
def 𝓯 (a : ξ q n s) : 𝒞 q n s:=(a.1,fun À↦(a.2 À).2)
def 𝓰 (a : ξ q n s) (c : î q) (i : î n) : ś q s:=a.1 (.inr (c,i))
def low (À : ἣ n) : î n:=⟨À.2.val,lt_trans À.2.isLt À.1.isLt⟩
def Ὑ (À : ś q s →+ V q) (Á : î n → ś q s →+ ï)
   (a : ξ q n s) : Prop :=
 ∀ ij : ἣ n,∀ c : î q,À (a.2 ij) c =
   Á ij.1 (𝓰 a c (low ij)) - Á (low ij) (𝓰 a c ij.1)
lemma Ja (À : ś q s →+ V q)
   (h : è (fun v : V q↦À (v,0)))
   {u v : ś q s} (Á : u.2=v.2) (Â : À u=À v) : u=v:=by
 apply Ś _ Á
 apply h
 have Ã : u=(u.1,0)+(0,u.2):=by simp
 have Ä : v=(v.1,0)+(0,v.2):=by simp
 calc
   À (u.1,0)=À u - À (0,u.2):=by conv=>rhs; rw [Ã,map_add]; simp
   _=À v - À (0,v.2):=by rw [Â,Á]
   _=À (v.1,0):=by conv=>lhs; rw [Ä,map_add]; simp
lemma ße (À : ś q s →+ V q) (Á : î n → ś q s →+ ï)
   (h : è (fun v : V q↦À (v,0)))
   {a b : ξ q n s} (Â : Ὑ À Á a) (Ã : Ὑ À Á b)
   (e : 𝓯 a=𝓯 b) : a=b:=by
 have Ä : a.1=b.1:=ó (fun w : 𝒞 q n s↦w.1) e
 have Å:=Ą (ó (fun w : 𝒞 q n s↦w.2) e)
 apply Ś Ä
 funext ij
 apply Ja À h (Å ij)
 funext c
 rw [Â ij c,Ã ij c]
 simp only [𝓰,Ä]
lemma ßf (q n s : ℕ) :
   card (𝒞 q n s)*2^(q*(n*(n-1)/2))=card (ξ q n s):=by
 change card ((Ὲ q n → ś q s) × (ἣ n → V s))*_ =
   card ((Ὲ q n → ś q s) × (ἣ n → ś q s))
 rw [Š,Š,ἶ]
 apply ó (card (Ὲ q n → ś q s) * ·)
 simp only [ś,V,Ņ,Š,Ĭ,Ĩ,
   ← û,← ŀ,ῐ n]
 congr 1
 ring
lemma Xb (À : ś q s →+ V q) (Á : î n → ś q s →+ ï)
   (h : è (fun v : V q↦À (v,0))) :
   card {a : ξ q n s // Ὑ À Á a}*2^(q*(n*(n-1)/2))
     ≤ card (ξ q n s):=by
 have Â : è (fun a : {a : ξ q n s // Ὑ À Á a}↦𝓯 a.1) :=
   fun a b Ã↦ö (ße À Á h a.2 b.2 Ã)
 simpa only [ßf] using ἳ (2^(q*(n*(n-1)/2))) (Ῥ _ Â)
end
section
variable {G : Type*} [ð G]
def 𝒰 (G : Type*) [ð G] : Prop :=
 ∀ a b c : G,⁅⁅a,b⁆,c⁆ ∈ center G
lemma 𝒱 (a : G) {v : G} (À : v ∈ center G) : a*v*a⁻¹=v:=by
 rw [à À a,Ź]
lemma Zx {v : G} (À : v ∈ center G) (b c : G) :
   ⁅v*b,c⁆ = ⁅b,c⁆ := by
 have Á := (à À ⁅b,c⁆).symm
 have Â : Commute v c:=(à À c).symm
 rw [Ῠ,Á,Ź,Â.commutator_eq,mul_one]
lemma kB (H : 𝒰 G) (a b c : G) :
   ⁅⁅a⁻¹,b⁆,c⁆ = ⁅⁅b,a⁆,c⁆ := by
 have h : ⁅a⁻¹,⁅b,a⁆⁆ ∈ center G:=by
   rw [← ᾯ]
   exact (center G).inv_mem (H b a a⁻¹)
 have À : a⁻¹*⁅b,a⁆*a = ⁅a⁻¹,⁅b,a⁆⁆ * ⁅b,a⁆ := by
   group
 rw [𝕜,À,Zx h]
lemma WL (H : 𝒰 G) (x y z : G) :
   ⁅⁅x,y⁆,z⁆ * ⁅⁅z,x⁆,y⁆ * ⁅⁅y,z⁆,x⁆ = 1:=by
 have h:=conj_commutatorElement_left_commutatorElement_mul y x z
 rw [kB H y x z,kB H z y x,kB H x z y] at h
 have À : y*⁅⁅x,y⁆,z⁆*y⁻¹ * (z*⁅⁅y,z⁆,x⁆*z⁻¹)*(x*⁅⁅z,x⁆,y⁆*x⁻¹)=1:=by
   simpa only [mul_assoc] using h
 rw [𝒱 y (H x y z),𝒱 z (H y z x),𝒱 x (H z x y)] at À
 simpa only [mul_assoc,(à (H y z x) ⁅⁅z,x⁆,y⁆)] using À
lemma Ye (H : 𝒰 G) (a b c : G) :
   ⁅⁅b,a⁆,c⁆ = ⁅⁅a,b⁆,c⁆⁻¹ := by
 rw [← ᾯ a b,𝕜]
 rw [← ᾯ ⁅a,b⁆ c]
 have h:=(center G).inv_mem (H a b c)
 simpa using 𝒱 (⁅a,b⁆⁻¹) h
lemma wA (H : 𝒰 G) (x y z : G) :
   ⁅⁅y,z⁆,x⁆ = ⁅⁅x,z⁆,y⁆ * ⁅⁅x,y⁆,z⁆⁻¹ := by
 have À:=WL H x y z
 rw [Ye H x z y] at À
 exact (eq_inv_of_mul_eq_one_right À).trans (by simp)
lemma Ὥ {K : Type*} [ð K] (f : G →* K) (À : õ f) (n : ℕ) :
   ((⊤ : Ā G).lowerCentralSeries n).map f=(⊤ : Ā K).lowerCentralSeries n:=by
 rw [𝕓,← ϛ,Ῡ f À]
abbrev þ (G : Type*) [ð G]:=(⊤ : Ā G).lowerCentralSeries 1
def ĕ (x y : G) : þ G :=
 ⟨⁅x,y⁆,ὑ (Ϭ x) (Ϭ y)⟩
end
lemma XO {E : Type*} [ð E] (x y : E)
   (À : x*x ∈ center E) (Á : ⁅x,y⁆ ∈ center E) :
   ⁅x,y⁆ * ⁅x,y⁆=1:=by
 have h:=ŏ.mpr
   (à À y).symm
 rw [Ῠ,à Á x,
   Ź] at h
 exact h
lemma Q6 {E : Type*} [ð E]
   (hcomm : commutator E ≤ center E) (À : ∀ x : E,x*x ∈ center E) :
   ∀ w ∈ commutator E,w*w=1:=by
 let z : Ā E:={
   carrier:={w | w ∈ center E ∧ w*w=1}
   one_mem' := ⟨ℾ _,one_mul _⟩
   mul_mem' := by
     rintro u v ⟨Ã,Ä⟩ ⟨Å,Æ⟩
     refine ⟨ℽ _ Ã Å,?_⟩
     calc (u*v)*(u*v)=(u*u)*(v*v):=by
            calc (u*v)*(u*v)=u*(v*u)*v:=by group
                 _=u*(u*v)*v:=by rw [à Ã v]
                 _=_:=by group
          _=1:=by rw [Ä,Æ,one_mul]
   inv_mem' := by
     rintro w ⟨Ç,È⟩
     exact ⟨Subgroup.inv_mem _ Ç,by rw [←ᾈ,È,inv_one]⟩ }
 have Á : commutator E ≤ z:=by
   rw [𝕻]
   apply (ı _).mpr
   intro _ É
   obtain ⟨u,v,rfl⟩:=mem_commutatorSet_iff.mp É
   have Â:=hcomm
     (ὑ (Ϭ u) (Ϭ v))
   exact ⟨Â,XO u v (À u) Â⟩
 intro w Ç
 exact (Á Ç).2
section
abbrev Ĉ:=Ċ ï
def Wu {X Y Z : Type*} [ð X] [ð Y] [ð Z]
   (f : X →* Y) (À : õ f) (g : X →* Z) (Á : f.ker ≤ g.ker) : Y →* Z :=
 f.liftOfSurjective À ⟨g,Á⟩
lemma QW {X Y Z : Type*} [ð X] [ð Y] [ð Z]
   (f : X →* Y) (À : õ f) (g : X →* Z) (Á : f.ker ≤ g.ker) (x : X) :
   Wu f À g Á (f x)=g x:=by
 have h:=(f.liftOfSurjective À).left_inv (⟨g,Á⟩ : {g : X →* Z // f.ker ≤ g.ker})
 exact ó (fun u : {g : X →* Z // f.ker ≤ g.ker}↦u.1 x) h
lemma y1 {U V Q R B : Type*} [ð U] [ð V] [ð Q] [ð R] [Ϡ B]
   (f : U →* Q) (À : õ f) (g : V →* R) (Á : õ g)
   (a : U →* (V →* B)) (Â : f.ker ≤ a.ker) (Ã : ∀u,g.ker ≤ (a u).ker) :
   ∃ t : Q →* (R →* B),∀u v,t (f u) (g v)=a u v:=by
 let Ä (u : U):=Wu g Á (a u) (Ã u)
 have Å (u : U) (v : V) : Ä u (g v)=a u v:=QW ..
 let t : U →* (R →* B):={
   toFun:=Ä
   map_one' := by
     apply ń
     intro r
     obtain ⟨v,rfl⟩:=Á r
     rw [Å,a.map_one]; rfl
   map_mul' u w:=by
     apply ń
     intro r
     obtain ⟨v,rfl⟩:=Á r
     change Ä (u*w) (g v)=Ä u (g v)*Ä w (g v)
     rw [Å,Å,Å,a.map_mul]; rfl }
 have Æ : f.ker ≤ t.ker:=by
   intro u Ç
   apply ń
   intro r
   obtain ⟨v,rfl⟩:=Á r
   change Ä u (g v)=1
   rw [Å,show a u=1 from Â Ç]; rfl
 refine ⟨Wu f À t Æ,fun u v ↦ ?_⟩
 rw [QW]; exact Å u v
variable {E Q : Type*} [ð E] [ð Q]
end
lemma 𝒲 {G : Type*} [ð G] (K : Ā G) [hn : K.Normal]
   (À : card K=2) : K ≤ center G:=by
 intro x Æ
 apply á
 intro y
 by_cases h : x=1
 · simp [h]
 let a : K:=⟨x,Æ⟩
 let b : K:=⟨y*x*y⁻¹,hn.conj_mem _ Æ y⟩
 have Á : a ≠ 1:=fun e↦h (ó Ĝ e)
 have Â : b ≠ 1:=by
   intro h'
   have Ã : y*x*y⁻¹=1:=ó Ĝ h'
   have he' : (y*x*y⁻¹)*y=y:=by rw [Ã,one_mul]
   exact h (by simpa using he')
 have Ä:=(Nat.card_eq_two_iff' (1 : K)).mp À
 have eq : b=a:=Ä.unique Â Á
 have Å : y*x*y⁻¹=x:=ó Ĝ eq
 simpa using congrArg (· * y) Å
def ἤ {G : Type*} [ð G] {t : ℕ} (y : î t → G) (w : List (î t)):=(w.map y).prod
abbrev Ὦ (d : ℕ):=Ċ (î d → ü 2)
def Ϣ {d : ℕ} (i : î d) : Ὦ d:=ofAdd (Pi.single i 1)
lemma ßg {G H : Type*} [ð G] [ð H] {t : ℕ}
   (f : G →* H) (y : î t → G) (l : List (î t)) :
   f (ἤ y l)=ἤ (fun i↦f (y i)) l:=by
 induction l with
 | nil=>exact f.map_one
 | cons i l h=>exact (f.map_mul ..).trans (ó _ h)
lemma J7 {G : Type*} [ð G] {t : ℕ}
   (S : Ā G) (y : î t → G) (À : ∀ i,y i ∈ S) (l : List (î t)) : ἤ y l ∈ S:=by
 induction l with
 | nil=>exact S.one_mem
 | cons i l h=>exact S.mul_mem (À i) h
lemma 𝒳 (d : ℕ) (w : Ὦ d) : ∃ l,ἤ Ϣ l=w:=by
 change ∃ l,ἤ Ϣ l=ofAdd w.toAdd
 induction w.toAdd using 𝓜 with
 | zero=>exact ⟨[],rfl⟩
 | add x y hx hy =>
   obtain ⟨l,À⟩:=hx
   obtain ⟨r,Á⟩:=hy
   use l++r
   simpa only [ἤ,List.map_append,List.prod_append,ofAdd_add] using congrArg₂ (·*·) À Á
 | single i c =>
   rcases (show ∀ c : ü 2,c=0 ∨ c=1 by decide) c with rfl|rfl
   · exact ⟨[],by simp [ἤ]⟩
   · exact ⟨[i],by simp [ἤ,Ϣ]⟩
section
open CategoryTheory
lemma 𝒴 {A B : Type*} [ò A] [ò B] (f : A → B)
   (M : ℕ) (h : ∀ b : B,card {a : A // f a=b} ≤ M) :
   card A ≤ card B*M:=by
 let : Κ B:=Ń B
 calc
   card A = ∑ b : B,card {a : A // f a=b}:=by
     rw [← ϭ]
     exact (Ķ (Equiv.sigmaFiberEquiv f)).symm
   _ ≤ ∑ _b : B,M:=ϝ (fun b _↦h b)
   _=card B*M:=by simp [Nat.card_eq_fintype_card]
lemma ŝ {G H : Type*} [ð G] [ð H] (f : G →* H) (À : õ f) :
   (ô G).map f=ô H:=by
 rw [ô,ô,Ŭ]
 congr 1
 ext y
 constructor
 · rintro ⟨_,⟨g,rfl⟩,rfl⟩
   exact ⟨f g,(f.map_mul ..).symm⟩
 · rintro ⟨g,rfl⟩
   obtain ⟨x,rfl⟩:=À g
   exact ⟨x*x,⟨x,rfl⟩,f.map_mul ..⟩
end
section
def ø (G : Type*) [ð G] : Ā G :=
 closure (range (fun x : ô G↦x.1*x.1) ∪
   range (fun z : ô G × G ↦ ⁅z.1.val,z.2⁆))
lemma Ὧ {G H : Type*} [ð G] [ð H] (q : G →* H) (À : õ q) :
   (ø G).map q ≤ ø H:=by
 rw [ø,Ŭ,ı]
 have h (u : ô G) : q u.1 ∈ ô H :=
   (ŝ q À).le (show q u.1 ∈ (ô G).map q from ⟨_,u.2,rfl⟩)
 rintro _ ⟨_,(⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩),rfl⟩
 · rw [ù]
   exact Ĥ (.inl ⟨⟨q u.1,h u⟩,rfl⟩)
 · rw [ŋ]
   exact Ĥ (.inr ⟨(⟨q u.1,h u⟩,q x),rfl⟩)
instance {G : Type*} [ð G] : (ø G).Characteristic :=
 𝓾.mpr fun e↦Ὧ e.toMonoidHom e.surjective
lemma k7 {G : Type*} [ð G] [ò G] {m : ℕ} (À : card G=2^m)
   (Á : frattini G ≤ center G) (Â : ∀u:frattini G,u*u=1) : ø G=⊥ := by
 apply ᾿.mpr
 rw [ø,ı]
 have hΦ := ϒ À
 rintro _ (⟨v,rfl⟩|⟨⟨v,x⟩,rfl⟩)
 · let w : frattini G:=⟨v.1,hΦ.ge v.2⟩
   exact ὗ.mpr (ó Ĝ (Â w))
 · exact ὗ.mpr (ŏ.mpr
     (à (Á (hΦ.ge v.2)) x).symm)
variable {G Q : ê} [ð G] [ð Q] [ò G] [ò Q] {m : ℕ}
omit [ò Q] in
lemma vi (À : card Q=2^m) (j : ℕ) (Á : card G=2^(m+(j+1)))
   (f : G →* Q) (Â : õ f) :
   ∃ (Y : ĵ) (q : G →* Y) (k : Y →* Q),õ q ∧
     õ k ∧ k.comp q=f ∧ card Y=2^(m+1):=by
 induction j generalizing G with
 | zero=>exact ⟨Ϯ G,MonoidHom.id G,f,𝕱,Â,rfl,Á⟩
 | succ j Ì =>
   have Ã:=ἢ Ι Á À f Â
   obtain ⟨u,Å,Æ,Ç⟩:=ℎ Ι (Α Á) f.ker
     (Ã ▸ ᾅ 2 (ℼ _))
   let N:=zpowers u
   let _:=ᾕ u Æ
   let π := ą N
   let F:=ώ N f (ἄ.mpr Å)
   have Ä : õ F:=fun y↦by
     obtain ⟨x,rfl⟩:=Â y
     exact ⟨π x,rfl⟩
   obtain ⟨Y,q,k,È,É,Ê,Ë⟩:=Ì (Ῑ å Ç (k:=m+(j+1)) Á) F Ä
   exact ⟨Y,q.comp π,k,È.comp (ď N),É,
     by rw [←MonoidHom.comp_assoc,Ê];rfl,Ë⟩
omit [ò G] [ò Q] in
lemma X2 {Y : Type*} [ð Y] (q : G →* Y) (À : õ q)
   (k : Y →* Q) (f : G →* Q) (Á : k.comp q=f) : k.ker ≤ f.ker.map q:=by
 intro y Â
 obtain ⟨x,rfl⟩:=À y
 exact ⟨x,Á ▸ Â,rfl⟩
end
section
variable {F Q : ê} [ð F] [ð Q]
def ϧ (π : F →* Q) (g : F) (r : π.ker) : π.ker :=
 ⟨g*r.1*g⁻¹,(Ἀ : π.ker.Normal).conj_mem _ r.2 _⟩
def ĩ (π : F →* Q) : Ā (π.ker →* Ĉ) where
 carrier:={chi | ∀g r,chi (ϧ π g r)=chi r}
 one_mem' := fun _ _↦rfl
 mul_mem' := by intro a b À Á g r; change a _*b _=a r*b r; rw [À g r,Á g r]
 inv_mem' := by intro a À g r; change (a _)⁻¹ = (a r)⁻¹; rw [À g r]
instance {π : F →* Q} [Group.FG F] [ò Q] : ò (ĩ π):=by
 have hf : Group.FG π.ker:=Ἀ
 obtain ⟨ι,_,f,hf⟩:=Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hf
 let C (a : ĩ π) (i : ι) : Ĉ:=a.1 (f (Ż i))
 apply Ř C
 intro a b he
 apply ö
 have h : a.1.comp f=b.1.comp f:=ἅ _ _ (fun i↦Ą he i)
 apply ń
 intro r
 obtain ⟨v,rfl⟩:=hf r
 exact Ō h v
instance (π : F →* Q) : Ł (ü 2) (Ľ (ĩ π)) :=
 AddCommGroup.zmodModule (fun x↦by
   rw [ⅉ]
   apply ö
   apply ń
   intro r
   exact (show ∀v : Ĉ,v*v=1 by decide) _)
def ὰ (π : F →* Q) (r : π.ker) : Ľ (ĩ π) →ₗ[ü 2] ü 2 :=
 (show Ľ (ĩ π) →+ ü 2 from
   { toFun:=fun a↦(a.toMul.1 r).toAdd
     map_zero' := rfl
     map_add' := fun _ _↦rfl }).toZModLinearMap 2
lemma wH (π : F →* Q) (a : Ľ (ĩ π)) (h : ∀r,ὰ π r a=0) : a=0:=by
 apply ö
 apply ń
 intro r
 exact (show (a.toMul.1 r).toAdd=0 from h r)
end
section
variable {d m : ℕ} {Q : ê} [ð Q] [ò Q]
def ὃ (π : ä d →* Q) :=
 finrank (ü 2) (Ľ (ĩ π))
end
section
variable {d : ℕ} {Q : ê} [ð Q] [ò Q]
abbrev ἥ (π : ä d →* Q):=ļ (ü 2) (Ľ (ĩ π))
def ἁ (π : ä d →* Q) : π.ker →* Ċ (ἥ π) where
 toFun r := .ofAdd (ὰ π r)
 map_one' := by
   apply Multiplicative.ofAdd.injective
   apply Ů
   intro a
   exact ó toAdd (a.toMul.1.map_one)
 map_mul' r s:=by
   apply Multiplicative.ofAdd.injective
   apply Ů
   intro a
   exact ó toAdd (a.toMul.1.map_mul r s)
lemma ßh (π : ä d →* Q) : õ (ἁ π):=by
 let W : č (ü 2) (ἥ π):={
   carrier:=range (ὰ π)
   zero_mem' := ⟨1,ó toAdd (ἁ π).map_one⟩
   add_mem' := by rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩;exact ⟨r*s,ó toAdd ((ἁ π).map_mul r s)⟩
   smul_mem' := by
     rintro k _ ⟨r,rfl⟩
     rcases (show ∀k:ü 2,k=0 ∨ k=1 by decide) k with rfl|rfl
     · rw [ϡ];exact ⟨1,congrArg toAdd (ἁ π).map_one⟩
     · rw [one_smul];exact ⟨r,rfl⟩ }
 have À : W.dualCoannihilator=⊥ := by
   apply ῀.mp
   intro a Â
   apply wH π
   intro r
   exact (𝔁 a).mp Â _ (show ὰ π r∈W from ⟨r,rfl⟩)
 have Á : W=⊤ := by
   apply 𝕔
   have h:=𝓼 W
   rw [À] at h
   simpa using h
 intro b
 obtain ⟨r,Ã⟩:=(Á.ge ἴ)
 exact ⟨r,ó ofAdd Ã⟩
def ἂ (π : ä d →* Q):=(ἁ π).ker.map π.ker.subtype
instance (π : ä d →* Q) : (ἂ π).Normal where
 conj_mem:=by
   rintro _ ⟨w,hw,rfl⟩ g
   refine ⟨ϧ π g w,?_,rfl⟩
   apply Multiplicative.ofAdd.injective
   apply Ů
   intro a
   have h:=ó (fun v : Ċ (ἥ π)↦v.toAdd a)
     (show ἁ π w=1 from hw)
   exact (ó toAdd (a.toMul.2 g w)).trans h
abbrev Ũ (π : ä d →*Q):=ä d ⧸ ἂ π
def ᾘ (π : ä d →*Q) : Ũ π →*Q :=
 ώ _ π (fun _ ⟨w,_,eq⟩↦eq ▸ w.2)
omit [ò Q] in
lemma Kc (π : ä d →*Q) (hπ : õ π) :
   õ (ᾘ π):=fun z↦by
 obtain ⟨x,rfl⟩:=hπ z
 exact ⟨ą _ x,rfl⟩
lemma ᾙ (π : ä d →*Q) (hπ : õ π) :
   card (Ũ π)=2^(ὃ π)*card Q:=by
 rw [←𝓒,ἂ,𝕛,Ἒ,Ἒ,
   ϫ.mpr (ßh π),ϫ.mpr hπ,ὕ,ὕ]
 congr 1
 change card (ἥ π)=_
 let _:=Ř (fun f : ἥ π ↦ (f : _ → ü 2)) ω
 let _:=Ń (ἥ π)
 have h:=Ἧ (K:=ü 2) (V:=ἥ π)
 rw [←é,Ἰ] at h
 simpa only [ἥ,ἰ,ὃ] using h
omit [ò Q] in
lemma 𝒵 (π : ä d →*Q) : (ᾘ π).ker ≤ center (Ũ π):=by
 intro z À
 obtain ⟨u,rfl⟩:=ď (ἂ π) z
 let w : π.ker:=⟨u,À⟩
 apply á
 intro a
 obtain ⟨v,rfl⟩:=ď (ἂ π) a
 apply ŏ.mp
 rw [←ŋ]
 apply (ī _).mpr
 let g:=ϧ π v w*w⁻¹
 refine ⟨g,?_,rfl⟩
 change ἁ π g=1
 have h : ἁ π (ϧ π v w)=ἁ π w:=by
   apply Multiplicative.ofAdd.injective
   apply Ů
   intro b
   exact ó toAdd (b.toMul.2 v w)
 rw [show g=ϧ π v w*w⁻¹ from rfl,ù,map_inv,h,ἇ]
omit [ò Q] in
lemma yH (π : ä d →*Q) (v : (ᾘ π).ker) : v*v=1:=by
 apply ö
 obtain ⟨u,Á⟩:=ď (ἂ π) v.1
 have À : π u=1:=by change ᾘ π (ą (ἂ π) u)=1;rw [Á];exact v.2
 change v.1*v.1=1
 rw [←Á,←ù]
 apply (ī _).mpr
 let w : π.ker:=⟨u,À⟩
 refine ⟨w*w,?_,rfl⟩
 change ἁ π (w*w)=1
 rw [ù]
 apply Multiplicative.ofAdd.injective
 apply Ů
 intro a
 exact (show ∀x : ü 2,x+x=0 by decide) (ὰ π w a)
end
section
variable {d : ℕ} {Q : ê} [ð Q]
def ἦ (π : ä d →* Q):=Nat.log 2 (card (ø (Ũ π)))
lemma ᾚ (U : Type*) [ð U] : þ U ≤ ô U:=by
 apply ΅.mpr
 intro x _ y _
 have sq (z : U) : z*z∈ô U:=Ĥ ⟨z,rfl⟩
 have À : ⁅x,y⁆=((x*x)*((x⁻¹*y)*(x⁻¹*y)))*(y⁻¹*y⁻¹):=by rw [ὓ];group
 rw [À]
 exact ℽ _ (ℽ _ (sq x) (sq (x⁻¹*y))) (sq y⁻¹)
lemma Ὶ (U : Type*) [ð U] :
   let Y:=U ⧸ ø U
   ô Y ≤ center Y ∧ ∀v:ô Y,v*v=1:=by
 dsimp
 let π := ą (ø U)
 have hπ := ď (ø U)
 have À (v : ô (U ⧸ ø U)) : ∃u:ô U,π u.1=v.1:=by
   have h:=(ŝ π hπ).ge v.2
   obtain ⟨y,Â,Ã⟩:=h
   exact ⟨⟨y,Â⟩,Ã⟩
 constructor
 · intro v Á
   obtain ⟨u,Ä⟩:=À ⟨v,Á⟩
   apply á
   intro y
   obtain ⟨w,rfl⟩:=hπ y
   rw [←show π u.1=v from Ä]
   apply Eq.symm
   apply ŏ.mp
   rw [←ŋ]
   exact (ī _).mpr (Ĥ (.inr ⟨(u,w),rfl⟩))
 · intro v
   obtain ⟨u,Ä⟩:=À v
   apply ö
   change v.1*v.1=1
   rw [←Ä,←ù]
   exact (ī _).mpr (Ĥ (.inl ⟨u,rfl⟩))
lemma yw [ò Q] {m : ℕ} (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) : card (ø (Ũ π))=2^(ἦ π):=by
 have Á:=ᾙ π hπ
 rw [À,←û] at Á
 let _:=ᾬ (Á ▸ ᾄ (ź _))
 obtain ⟨j,Â⟩:=((Α Á).to_subgroup (ø (Ũ π))).exists_card_eq
 rw [ἦ,Â,𝔵 æ]
end
section
variable {d m : ℕ} {Q : ê} [ð Q] [ò Q]
lemma ᾛ {G H : Type*} [ð G] [ð H] (f : G →* H) (À : õ f) :
   (ø G).map f=ø H:=by
 apply ť (Ὧ f À)
 have Á (w : ô H) : ∃u:ô G,f u.1=w.1:=by
   obtain ⟨x,Â,e⟩:=(ŝ f À).ge w.2
   exact ⟨⟨x,Â⟩,e⟩
 apply (ı _).mpr
 rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
 · obtain ⟨w,Ã⟩:=Á u
   exact ⟨w.1*w.1,Ĥ (.inl ⟨w,rfl⟩),by rw [ù,Ã]⟩
 · obtain ⟨v,rfl⟩:=À x
   obtain ⟨w,Ã⟩:=Á u
   exact ⟨⁅w.1,v⁆,Ĥ (.inr ⟨(w,v),rfl⟩),by rw [ŋ,Ã]⟩
lemma 𝒶 (Y : Type*) [ð Y] : ø Y ≤ ô Y:=by
 apply (ı _).mpr
 rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
 · exact (ô Y).mul_mem u.2 u.2
 · exact ᾚ Y (ĕ u.1 x).2
omit [ò Q] in
lemma Z8 (π : ä d →* Q)
   {Y : ê} [ð Y] (k : Y →* Q) (À : card k.ker=2)
   (Á : k.ker ≤ center Y) (F : ä d →* Y) (Â : k.comp F=π) :
   ∃ h : Ũ π →* Y,h.comp (ą (ἂ π))=F:=by
 have Ã (r : π.ker) : F r.1∈k.ker:=Â ▸ r.2
 let f:=(F.comp π.ker.subtype).codRestrict k.ker Ã
 let b : k.ker ≃* Ĉ:=mulEquivOfPrimeCardEq À (Ĩ 2)
 let a:=b.toMonoidHom.comp f
 have Ä (g : ä d) (r : π.ker) : a (ϧ π g r)=a r:=by
   apply ó b
   apply ö
   change F (g*r.1*g⁻¹)=F r.1
   rw [ù,ù,map_inv,à (Á (Ã r)) (F g),Ź]
 let c : ĩ π := ⟨a,Ä⟩
 have Å : ἂ π ≤ F.ker:=by
   rintro _ ⟨r,Ç,rfl⟩
   have h:=ó (fun v : Ċ (ἥ π)↦v.toAdd (Additive.ofMul c)) (show ἁ π r=1 from Ç)
   have Æ:=(show a r=1 from h).trans b.map_one.symm
   exact ó Ĝ (b.injective Æ)
 exact ⟨ώ _ F Å,rfl⟩
lemma kN (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) (hν : ἦ π=0)
   {G : ê} [ð G] [ò G] (j : ℕ) (Á : card G=2^(m+(j+1)))
   (f : G →* Q) (Â : õ f) (Ã : f.ker ≤ ø G) : False:=by
 have Ä:=(ø (Ũ π)).eq_bot_of_card_eq
   (by rw [yw π hπ À,hν,ᾊ])
 obtain ⟨Y,q,k,sq,Ì,eq,Í⟩:=vi À j Á f Â
 have Å : card k.ker=2:=by simpa using ἢ Ι Í À k Ì
 have Æ:=(X2 q sq k f eq).trans ((ℹ (f:=q) Ã).trans (Ὧ q sq))
 have hΦ := Æ.trans ((𝒶 Y).trans (ᾎ Í))
 choose x hx using fun i : î d↦Ì (π (Ż i))
 let F:=὘ x
 have Ç : k.comp F=π := ἅ _ _ (fun i↦by simpa [F] using hx i)
 have È:=Kx k hΦ F (Ç ▸ hπ)
 obtain ⟨h,Î⟩:=Z8 π k Å (𝒲 _ Å) F Ç
 have É : õ h:=by
   intro a
   obtain ⟨g,rfl⟩:=È a
   exact ⟨ą _ g,Ō Î g⟩
 have Ê:=ᾛ h É
 rw [Ä,Subgroup.map_bot] at Ê
 have Ë:=ť (Æ.trans Ê.ge) bot_le
 simp [Ë] at Å
end
section
open CategoryTheory
lemma w6 {E G : Type*} [ð E] [ð G] (F : E →* G) (Ĳ : õ F)
   (À : F.ker ≤ center E) (Á : card F.ker=2) :
   ∃ x : ÿ G,∃ e : E ≃* (ſ x).ú,∀ g,(ſ x).İ (e g)=F g:=by
 obtain ⟨c,i,Â⟩:=wy F Ĳ À Á
 obtain ⟨x,j,Ã⟩:=wj c
 exact ⟨x,i.trans j,fun g↦(Ã (i g)).trans (Â g)⟩
end
def ὄ {X : Type*} (À : ℕ → X → į X) : ℕ → ℕ → X → ℕ
 | 0,_,_=>1
 | k+1,i,x => ∑ y ∈ À i x,ὄ À k (i+1) y
def ἧ (U k : ℕ):=100 * ∑ j ∈ ϯ (min k U),j
lemma Yi (U k : ℕ) : ἧ U (k+1)=ἧ U k+(if k < U then 100*k else 0):=by
 by_cases hk : k < U
 · simp [ἧ,hk,ⅈ hk.le,𝕹,ι]
 · have h:=𝔥 hk
   simp [ἧ,hk,⅄ h,⅄ (h.trans (𝓩 k))]
lemma ßi (U k : ℕ) : ἧ U k ≤ 50*U*(U+1):=by
 have À : (∑ j ∈ ϯ (min k U),j) ≤ ∑ j ∈ ϯ U,j :=
   Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right ..)) (by simp)
 unfold ἧ
 nlinarith only [(Finset.sum_range_id_mul_two U),À,(ċ U (show U-1 ≤ U+1 by omega))]
lemma ßj {i k t α B A h : ℕ} (ht : i+(k+1)=t) (À : h ≤ B+A*i) :
   h+min k α*h+(k-α)*(B+A*(t-α)) ≤ min (k+1) α*h+((k+1)-α)*(B+A*(t-α)):=by
 by_cases hl : k < α
 · rw [ⅈ hl.le,ⅈ (𝔟 hl),𝔑 hl.le,
     𝔑 (𝔟 hl)]
   simp [𝓨,Ό]
 · have hα := 𝔥 hl
   rw [⅄ hα,⅄ (hα.trans (𝓩 k))]
   have h0:=À.trans (𝔔 (ċ _ (by omega : i ≤ t-α)) _)
   rw [show k+1-α=(k-α)+1 by omega,Ώ,one_mul]
   omega
lemma K7 {X : Type*} (À : ℕ → X → į X) (Ĵ : ℕ → X → ℕ)
   (ϐ : ℕ → X → X → ℕ) (Á : ℕ → X → ℕ) (t b α B A d U : ℕ)
   (Â : ∀ i < t,∀x,Ĵ i x ≤ B+A*i)
   (Ã : ∀ i < t,∀x,Á i x ≤ 2^(b+Ĵ i x))
   (Ä : ∀ i < t,∀x,∀ y ∈ À i x,Ĵ (i+1) y ≤ Ĵ i x+ϐ i x y)
   (Å : ∀ i u,i+(u+1)=t → ∀x,(∑ y ∈ À i x,2^(min u α*ϐ i x y)) ≤
     Á i x*((d+3)*2^(if u < U then 100*u else 0))) (Ě : X) :
   ὄ À t 0 Ě ≤ (d+3)^t*2^(t*(b+Ĵ 0 Ě)+(t-α)*(B+A*(t-α))+50*U*(U+1)):=by
 let C:=B+A*(t-α)
 have Æ (k i : ℕ) (hi : i+k=t) (x : X) :
     ὄ À k i x ≤ (d+3)^k*2^(k*b+min k α*Ĵ i x+(k-α)*C+ἧ U k):=by
   induction k generalizing i x with
   | zero=>simp [ὄ,ἧ]
   | succ k É =>
     let z:=min k α
     let h:=Ĵ i x
     let L:=k*b+z*h+(k-α)*C+ἧ U k
     let w:=if k < U then 100*k else 0
     have Ç : i < t:=by omega
     have f (y) (hy : y ∈ À i x) : ὄ À k (i+1) y ≤
         ((d+3)^k*2^L)*2^(z*ϐ i x y):=by
       apply (É (i+1) (by omega) y).trans
       rw [ἶ,←û]
       apply ċ
       apply ß
       have hg' := ċ z (Ä i Ç x y hy)
       change k*b+z*Ĵ (i+1) y+(k-α)*C+ἧ U k ≤ _
       dsimp [L,h]
       rw [ι] at hg'
       omega
     have È:=(Å i k hi x).trans (đ _ (Ã i Ç x))
     have h1:=ßj (α:=α) hi (Â i Ç x)
     calc
       _ ≤ ∑ y ∈ À i x,((d+3)^k*2^L)*2^(z*ϐ i x y):=ϝ f
       _=((d+3)^k*2^L)*(∑ y ∈ À i x,2^(z*ϐ i x y)):=(Finset.mul_sum ..).symm
       _ ≤ ((d+3)^k*2^L)*(2^(b+h)*((d+3)*2^w)):=ċ _ È
       _=(d+3)^(k+1)*2^(L+(b+h)+w):=by rw [ϊ (d+3),û,û]; ring
       _ ≤ _:=by
         apply ċ
         apply ß
         dsimp [L,h,z,w,C]
         rw [Yi,𝓨 k b]
         omega
 apply (Æ t 0 (by simp) Ě).trans
 apply ċ
 apply ß
 have hl:=đ (Ĵ 0 Ě) (min_le_left t α)
 have hs:=ßi U t
 dsimp [C]
 rw [ι t b (Ĵ 0 Ě)]
 omega
section
open CategoryTheory
structure Ţ (Q : ê) [ð Q] (m : ℕ) where
 ć : ĵ
 ϵ : ć →* Q
 Ĳ : õ ϵ
 ὠ : ϵ.ker ≤ ø ć
 Ŕ : ℕ
 ė : card ć=2^(m+Ŕ)
 ϐ : ℕ
 ᾶ : Bool
variable {Q : ê} [ð Q] {m : ℕ}
def Ἠ [ò Q] (À : card Q=2^m) : Ţ Q m :=
 ⟨Ϯ Q,MonoidHom.id Q,𝕱,by
   intro g Á; exact (show g=1 from Á) ▸ (ø Q).one_mem,0,À,0,false⟩
lemma ßk {A B : ê} [ð A] [ð B] (g : A→*B) (À : õ g)
   (Á : g.ker ≤ ø A) (k : B→*Q) (hk' : k.ker ≤ ø B) :
   (k.comp g).ker ≤ ø A:=by
 have eq:=𝔆 Á
 rw [ᾛ g À] at eq
 exact (Subgroup.comap_mono (f:=g) hk').trans eq.le
abbrev Ἡ (x : Ţ Q m) :=
 {z : ÿ x.ć // (ſ z).İ.ker ≤ ø (ſ z).ú}
def ὅ (x : Ţ Q m) (a : Ἡ x) : Ţ Q m:=by
 let c:=ſ a.1
 refine ⟨Ϯ c.ú,x.ϵ.comp c.İ,x.Ĳ.comp c.῏,
   ßk c.İ c.῏ a.2 x.ϵ x.ὠ,x.Ŕ+1,?_,
   ϔ a.1,decide (ᾶ a.1)⟩
 rw [show card (Ϯ c.ú)=card c.ú from rfl,c.𝓻,x.ė,
   ←ῶ,ϊ,ř]
def ũ (i : ℕ) (x : Ţ Q m) : į (Ţ Q m):=by
 let : ò (ÿ x.ć):=ŭ _ (Ŋ _)
 let:=Ń (Ἡ x)
 exact if i=x.Ŕ then univ.image (ὅ x) else ∅
lemma ℐ {i : ℕ} {x y : Ţ Q m} : y∈ũ i x ↔ i=x.Ŕ ∧ ∃a,y=ὅ x a:=by
 let : ò (ÿ x.ć):=ŭ _ (Ŋ _)
 let:=Ń (Ἡ x)
 by_cases h : i=x.Ŕ
 · simp [ũ,h,eq_comm]
 · simp [ũ,h]
def Ί {X T : Type*} [ᾆ T] (À : X→T) (Á : ℕ→X→į X) :
   ℕ→ℕ→X→į T
 | 0,_,x=>{À x}
 | k+1,i,x=>(Á i x).biUnion (fun y↦Ί À Á k (i+1) y)
lemma JG {X T : Type*} [ᾆ T] (À : X→T) (Á : ℕ→X→į X)
   (t i : ℕ) (x : X) : (Ί À Á t i x).card ≤ ὄ Á t i x:=by
 induction t generalizing i x with
 | zero=>simp [Ί,ὄ]
 | succ t Â =>
   exact Finset.card_biUnion_le.trans (ϝ (fun y _↦Â (i+1) y))
abbrev 𝒷:=⅍ (isIsomorphicSetoid ĵ)
def 𝒟 (x : Ţ Q m) : 𝒷:=Quotient.mk _ x.ć
lemma 𝔷 [ᾆ 𝒷] {G : ê} [ð G] [ò G] (t : ℕ) (x : Ţ Q m)
   (À : card G=2^(m+x.Ŕ+t)) (f : G→*x.ć) (Á : õ f)
   (Â : f.ker ≤ ø G) :
   Quotient.mk (isIsomorphicSetoid ĵ) (Ϯ G) ∈ Ί 𝒟 ũ t x.Ŕ x:=by
 induction t generalizing G x with
 | zero =>
   let e:=ἃ f ((ύ f).2 ⟨Á,À.trans x.ė.symm⟩)
   apply Finset.mem_singleton.mpr
   exact Ᾰ ⟨InducedCategory.isoMk (F:=ᾀ) e.toGrpIso⟩
 | succ j Ï =>
   obtain ⟨Y,q,k,Ê,Ë,Ì,Í⟩:=vi x.ė j À f Á
   have Ã : card k.ker=2:=by simpa using ἢ Ι Í x.ė k Ë
   have Ä : k.ker ≤ ø Y :=
     (X2 q Ê k f Ì).trans ((ℹ (f:=q) Â).trans (Ὧ q Ê))
   obtain ⟨z,e,Î⟩:=w6 k Ë (𝒲 _ Ã) Ã
   let c:=ſ z
   have Å : c.İ.ker ≤ ø c.ú:=by
     intro a É
     obtain ⟨b,rfl⟩:=e.surjective a
     have Æ:=(Î b).symm.trans É
     exact Ὧ e.toMonoidHom e.surjective ⟨b,Ä Æ,rfl⟩
   let a : Ἡ x:=⟨z,Å⟩
   let y:=ὅ x a
   let g:=e.toMonoidHom.comp q
   have Ç : g.ker ≤ ø G:=by
     intro b Æ;apply Â
     change f b=1
     rw [←Ì,ℵ]
     rw [(e.injective ((show e (q b)=1 from Æ).trans e.map_one.symm)),map_one]
   have È : card G=2^(m+y.Ŕ+j):=by
     change card G=2^(m+(x.Ŕ+1)+j)
     convert À using 2; omega
   exact Finset.mem_biUnion.mpr ⟨y,ℐ.mpr ⟨rfl,⟨a,rfl⟩⟩,(Ï y È g (e.surjective.comp Ê) Ç)⟩
def ο (Q : ê) [ð Q] (m t : ℕ) : Ŝ 𝒷 :=
 {v | ∃G : ĵ,card G=2^(m+t) ∧
   (∃ f : G→*Q,õ f ∧ f.ker ≤ ø G) ∧ Quotient.mk _ G=v}
lemma Jf [ò Q] (À : card Q=2^m) (t : ℕ) :
   (ο Q m t).ncard ≤ ὄ ũ t 0 (Ἠ À):=by
 let v:=Ἠ À
 have Á : ο Q m t ⊆ ↑(Ί 𝒟 ũ t 0 v):=by
   rintro _ ⟨G,Â,⟨f,Ã,Ä⟩,rfl⟩
   exact 𝔷 t v Â f Ã Ä
 exact ((𝖒 Á (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)).trans
   (JG 𝒟 ũ t 0 v)
end
lemma ZX {d m : ℕ} {Q : Type*} [ð Q] [ò Q]
   (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) (Á : card (Q ⧸ frattini Q)=2^d)
   (χ : ä d →* Ċ (ü 2)) :
   ∃ h : Q →* Ċ (ü 2),h.comp π=χ := by
 let p:=ą (frattini Q)
 have Â (x : Q ⧸ frattini Q) : x*x=1:=by
   obtain ⟨y,rfl⟩:=ď (frattini Q) x
   rw [←ù]
   exact (ī _).mpr (ᾎ À (Ĥ ⟨y,rfl⟩))
 obtain ⟨E⟩:=ϣ Â Á
 let P:=E.toMonoidHom.comp p
 let u:=P.comp π
 have Ã:=E.surjective.comp ((ď _).comp hπ)
 let Ä (v : V d) : Ċ (V d) →* Ċ (ü 2):={
   toFun w := .ofAdd (∑j,v j*w.toAdd j)
   map_one' := by change (∑j,v j*0)=0; simp
   map_mul' x y:=by
     change (∑j,v j*(x.toAdd j+y.toAdd j))=_
     simp [Ἅ,Ϫ];rfl }
 have Å (v : V d) (i : î d) :
     (Ä v (.ofAdd (Pi.single i 1))).toAdd=v i:=by
   change (∑j,v j*((Pi.single i 1 : V d) j))=v i
   simp [ἆ,mul_ite]
 let Æ (v : V d) (j : î d):=(Ä v (u (Ż j))).toAdd
 have Ç : è Æ:=by
   intro v w É
   have È : (Ä v).comp u=(Ä w).comp u:=ἅ _ _ (fun j↦Ą É j)
   funext j
   obtain ⟨x,Ê⟩:=Ã (.ofAdd (Pi.single j 1))
   rw [←Å v j,←Å w j,←Ê]
   exact ó toAdd (Ō È x)
 obtain ⟨w,Ë⟩:=Finite.surjective_of_injective Ç (fun j↦(χ (Ż j)).toAdd)
 exact ⟨(Ä w).comp P,ἅ _ _ (fun i↦Ą Ë i)⟩
lemma jC {d m : ℕ} {Q : Type*} [ð Q] [ò Q]
   (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) (Á : card (Q ⧸ frattini Q)=2^d)
   (χ : ä d →* Ċ (ü 2)) : π.ker ≤ χ.ker:=by
 obtain ⟨h,rfl⟩:=ZX π hπ À Á χ
 intro x Â
 change h (π x)=1
 rw [show π x=1 from Â,map_one]
section
variable {Y V : ê} [ð Y] [ð V] (p : Y →* V) (hk : p.ker=ô Y)
include hk in
lemma jK (a : ĩ p) :
   ø Y ≤ a.1.ker.map p.ker.subtype:=by
 apply (ı _).mpr
 rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
 · let w : p.ker:=⟨u.1,by rw [hk];exact u.2⟩
   refine ⟨w*w,?_,rfl⟩
   change a.1 (w*w)=1
   rw [ù]
   exact (show ∀ t : Ĉ,t*t=1 by decide) _
 · let w : p.ker:=⟨u.1,by rw [hk];exact u.2⟩
   refine ⟨w*ϧ p x w⁻¹,?_,?_⟩
   · change a.1 (_*_)=1
     rw [ù,a.2,map_inv,ἇ]
   · change u.1*(x*u.1⁻¹*x⁻¹)=⁅u.1,x⁆
     rw [ὓ];group
def Zf :
   (ô (Y ⧸ ø Y) →* Ĉ) ≃ ĩ p:=by
 let q:=ą (ø Y)
 let W:=ô (Y ⧸ ø Y)
 have À:=ď (ø Y)
 have Á : (ô Y).map q=W:=ŝ q À
 let f:=(q.comp p.ker.subtype).codRestrict W (fun w↦Á ▸ (show q w.1 ∈ (ô Y).map q from ⟨w.1,hk ▸ w.2,rfl⟩))
 have Â : õ f:=by
   intro z
   obtain ⟨w,Å,h⟩:=Á.ge z.2
   exact ⟨⟨w,hk ▸ Å⟩,ö h⟩
 let g (c : W →* Ĉ) : ĩ p:=⟨c.comp f,fun x w↦by
   apply ó c
   apply ö
   change q (x*w.1*x⁻¹)=q w.1
   have Ã : q x*q w.1=q w.1*q x:=à ((Ὶ Y).1 (f w).2) (q x)
   rw [ù,ù,map_inv,Ã,Ź]⟩
 apply Equiv.ofBijective g
 constructor
 · intro u v Ã
   apply ń
   intro x
   obtain ⟨y,rfl⟩:=Â x
   exact ó (fun a : ĩ p↦a.1 y) Ã
 · intro a
   have Ä : f.ker ≤ a.1.ker:=by
     intro w Å
     have h : q w.1=1:=ó Ĝ (show f w=1 from Å)
     obtain ⟨v,Æ,e⟩:=jK p hk a ((ī _).mp h)
     exact (show v=w from ö e) ▸ Æ
   exact ⟨f.liftOfSurjective Â ⟨a.1,Ä⟩,ö (f.liftOfRightInverse_comp _ _ _)⟩
lemma ws {A : ê} [ð A] [ò A] {s : ℕ}
   (À : ∀x:A,x*x=1) (Á : card A=2^s) :
   card (A →* Ĉ)=2^s:=by
 obtain ⟨e⟩:=ϣ À Á
 let h : (ā s →* Ĉ) ≃ ē (ā s):={
   toFun f:=⟨fun x↦(f x).toAdd,fun x y↦f.map_mul x y⟩
   invFun a:={
                 toFun:=fun x↦.ofAdd (a.1 x)
                 map_one' := by change a.1 1=0;simpa using a.2 1 1
                 map_mul' := a.2 }
   left_inv _:=rfl
   right_inv _:=rfl }
 rw [Ķ ((e.monoidHomCongrLeftEquiv.trans h).trans (𝒜 s).toEquiv)]
 let _ : ò (ļ ï (V s)):=Ř Ἁ ω
 let _:=Ń (ļ ï (V s))
 rw [é,Ἧ (K:=ï),ἰ,ū,Ἰ]
include hk in
lemma ZB {s : ℕ} [ò Y] [ò V]
   (À : card (ô (Y ⧸ ø Y))=2^s) :
   finrank ï (Ľ (ĩ p))=s:=by
 let _:=Ń (Ľ (ĩ p))
 have h : card (Ľ (ĩ p))=2^s :=
   (Ķ (Zf p hk).symm).trans
     (ws (Ὶ Y).2 À)
 rw [é,Ἧ (K:=ï),Ἰ] at h
 exact ᾮ (by decide : 2 ≤ 2) h
end
section
variable {Y V : ê} [ð Y] [ð V] (p : Y →* V)
structure V6 where
 s : V → Y
 one : s 1=1
 right : ∀x,p (s x)=x
def V0 (À : õ p) : V6 p:=by
 let s (x : V) : Y:=if x=1 then 1 else (À x).choose
 refine ⟨s,if_pos rfl,fun x ↦ ?_⟩
 dsimp [s]
 split
 · rename_i hx;rw [hx,map_one]
 · exact (À x).choose_spec
variable {p} (S : V6 p)
def ά (y : Y) : p.ker :=
 ⟨y*(S.s (p y))⁻¹,by change p (_*_)=1;rw [ù,map_inv,S.right,ἇ]⟩
def ὆ (x y : V) : p.ker :=
 ⟨S.s x*S.s y*(S.s (x*y))⁻¹,by change p (_*_)=1;rw [ù,ù,map_inv,S.right,S.right,S.right,ἇ]⟩
variable (a : Ľ (ĩ p))
def ŷ (y : Y) : ï:=(a.toMul.1 (ά S y)).toAdd
def ᾜ (x y : V) : ï:=(a.toMul.1 (὆ S x y)).toAdd
lemma v7 : ŷ S a 1=0:=by
 have h : ά S 1=1:=Ť (by simp [ά,S.one])
 simp [ŷ,h]
lemma jQ (w : p.ker) : ŷ S a w.1=(a.toMul.1 w).toAdd:=by
 have h : ά S w.1=w:=Ť (by simp [ά,show p w.1=1 from w.2,S.one])
 simp [ŷ,h]
lemma 𝒸 (x y : Y) :
   ŷ S a (x*y)=ŷ S a x+ŷ S a y+ᾜ S a (p x) (p y):=by
 have eq : ά S (x*y)=ά S x*ϧ p (S.s (p x)) (ά S y) *
     ὆ S (p x) (p y):=by
   apply ö
   change x*y*(S.s (p (x*y)))⁻¹=(x*(S.s (p x))⁻¹*(S.s (p x)*(y*(S.s (p y))⁻¹)*(S.s (p x))⁻¹))*
     (S.s (p x)*S.s (p y)*(S.s (p x*p y))⁻¹)
   rw [ù];group
 rw [ŷ,eq,a.toMul.1.map_mul,a.toMul.1.map_mul,a.toMul.2]
 rfl
def ᾝ : ğ V :=
 ⟨⟨ᾜ S a,fun x↦by
     have e : ὆ S 1 x=1:=Ť (by simp [὆,S.one])
     simp [ᾜ,e],
   fun x↦by
     have e : ὆ S x 1=1:=Ť (by simp [὆,S.one])
     simp [ᾜ,e]⟩,by
   funext x y z
   change ĭ (ᾜ S a) x y z=0
   have h:=ó (ŷ S a) (mul_assoc (S.s x) (S.s y) (S.s z))
   simp only [𝒸,ù,S.right] at h
   dsimp [ĭ]
   linear_combination (norm:=(ring_nf; simp [ç])) h⟩
def 𝒹 : Ľ (ĩ p) →+ ÿ V where
 toFun a:=ŗ (ᾝ S a)
 map_zero' := congrArg (ŗ (p:=(ŕ V).range)) (show ᾝ S 0=0 by rfl)
 map_add' a b:=congrArg (ŗ (p:=(ŕ V).range)) (show ᾝ S (a+b)=ᾝ S a+ᾝ S b by rfl)
lemma yh (a : Ľ (ĩ p)) : 𝒹 S a ∈ (ĉ p).ker:=by
 apply (ύ _).mpr
 refine ⟨⟨ŷ S a,v7 S a⟩,?_⟩
 apply ö;apply ö;funext x y
 change ŷ S a y+ŷ S a (x*y)+ŷ S a x=ᾜ S a (p x) (p y)
 rw [𝒸]
 ring_nf; simp [ç]
lemma yo
   (À : ∀ χ : Y→*Ĉ,p.ker ≤ χ.ker) : è (𝒹 S):=by
 apply (𝕤 _).mpr
 intro a Ã
 obtain ⟨t,Á⟩:=(ύ _).mp (show (ŗ (ᾝ S a) : ÿ V)=0 from Ã)
 have ht' (x y : V) : t.1 y+t.1 (x*y)+t.1 x=ᾜ S a x y :=
   ó (fun z : ğ V↦z.1.val x y) Á
 let χ : Y →* Ĉ:={
   toFun y := .ofAdd (ŷ S a y+t.1 (p y))
   map_one' := by change ŷ S a 1+t.1 (p 1)=0;rw [map_one,v7,ň];exact t.2
   map_mul' x y:=by
     change ŷ S a (x*y)+t.1 (p (x*y))=(ŷ S a x+t.1 (p x))+(ŷ S a y+t.1 (p y))
     rw [𝒸,ù,←ht']
     ring_nf; simp [ç] }
 apply ö;apply ń;intro w
 have Â:=À χ w.2
 change ŷ S a w.1+t.1 (p w.1)=0 at Â
 rw [jQ,show p w.1=1 from w.2,show t.1 1=0 from t.2,œ] at Â
 exact Â
lemma Qr (x : ÿ V) (À : x ∈ (ĉ p).ker) :
   ∃ a : Ľ (ĩ p),𝒹 S a=x:=by
 obtain ⟨z,rfl⟩:=Ŋ ((ŕ V).range) x
 obtain ⟨t,Ã⟩:=(ύ _).mp (show (ŗ (῔ p z) : ÿ Y)=0 from À)
 let c:=ϋ z
 have Á (u v : Y) : t.1 v+t.1 (u*v)+t.1 u=c.1 (p u) (p v) :=
   ó (fun z : ğ Y↦z.1.val u v) Ã
 have left (v : Y) (w : p.ker) : t.1 (w.1*v)=t.1 w.1+t.1 v:=by
   have h:=Á w.1 v
   rw [show p w.1=1 from w.2,c.Ň] at h
   linear_combination (norm:=(ring_nf; simp [ç])) h
 have right (v : Y) (w : p.ker) : t.1 (v*w.1)=t.1 v+t.1 w.1:=by
   have h:=Á v w.1
   rw [show p w.1=1 from w.2,c.Ŧ] at h
   linear_combination (norm:=(ring_nf; simp [ç])) h
 let χ : p.ker →* Ĉ:={
   toFun w := .ofAdd (t.1 w.1)
   map_one' := t.2
   map_mul' w v:=left v.1 w }
 have Â (g : Y) (w : p.ker) : χ (ϧ p g w)=χ w:=by
   have h:=left g (ϧ p g w)
   change t.1 (g*w.1*g⁻¹*g)=t.1 (g*w.1*g⁻¹)+t.1 g at h
   rw [ℸ,right g w] at h
   change t.1 (g*w.1*g⁻¹)=t.1 w.1
   linear_combination -h
 let a:=Additive.ofMul (⟨χ,Â⟩ : ĩ p)
 refine ⟨a,(Ἐ _).mpr ?_⟩
 refine ⟨⟨fun v↦t.1 (S.s v),by change t.1 (S.s 1)=0;rw [S.one];exact t.2⟩,?_⟩
 apply ö;apply ö;funext u v
 have h:=Á (S.s u) (S.s v)
 rw [S.right,S.right] at h
 have l:=left (S.s (u*v)) (὆ S u v)
 change t.1 (S.s u*S.s v*(S.s (u*v))⁻¹*S.s (u*v))=t.1 (὆ S u v).val+t.1 (S.s (u*v)) at l
 rw [ℸ] at l
 change t.1 (S.s v)+t.1 (S.s (u*v))+t.1 (S.s u)=t.1 (὆ S u v).val-c.1 u v
 linear_combination (norm:=(ring_nf; simp [ç])) h-l
def Qf (À : õ p)
   (Á : ∀ χ : Y→*Ĉ,p.ker ≤ χ.ker) :
   Ľ (ĩ p) ≃ₗ[ï] (ĉ p).ker:=by
 let S:=V0 p À
 let f:=((𝒹 S).toZModLinearMap 2).codRestrict _ (yh S)
 exact LinearEquiv.ofBijective f ⟨fun _ _ e↦yo S Á (ó Ĝ e),
   fun y↦by obtain ⟨a,Â⟩:=Qr S y.1 y.2;exact ⟨a,ö Â⟩⟩
end
abbrev ę (d : ℕ):=d+d*(d-1)/2
lemma ῜ (d : ℕ) : 2*ę d=d^2+d:=by
 dsimp [ę]; have h := 𝓛 (𝔎 d).two_dvd
 cases d with
 | zero => decide
 | succ n => simp only [Nat.add_sub_cancel] at h ⊢; nlinarith
lemma wu {Y : ê} [ð Y] (χ : Y→* Ĉ) :
   ô Y≤χ.ker:=by
 apply (ı _).mpr
 rintro _ ⟨u,rfl⟩
 change χ (u*u)=1
 rw [ù]
 exact (show ∀v : Ĉ,v*v=1 by decide) _
lemma kU {Y V : ê} [ð Y] [ð V] [ò Y] [ò V]
   (p : Y→*V) (À : õ p) (Á : p.ker=ô Y) {s : ℕ}
   (Â : card (ô (Y ⧸ ø Y))=2^s) :
   finrank ï ((ĉ p).range)+s=Đ V:=by
 let e:=Qf À (fun χ ↦ Á ▸ wu χ)
 have h:=e.finrank_eq
 rw [ZB p Á Â] at h
 have Ã:=τ (ĉ p)
 rw [←h] at Ã
 exact Ã
lemma 𝒺 {Y : ê} [ð Y] [ò Y] {d s : ℕ}
   (p : Y→*ā d) (À : õ p) (Á : p.ker=ô Y)
   (Â : card (ô (Y ⧸ ø Y))=2^s) :
   finrank ï ((ĉ p).range)+s=d*(d+1)/2:=by
 rw [kU p À Á Â,ℌ]
 have h:=῜ d
 dsimp [ę] at h
 have eq : d*(d+1)=d^2+d:=by ring
 rw [eq,←h]
 omega
section
variable {Y : ê} [ð Y] [ò Y]
lemma Jh {d n r a : ℕ} (À : card Y=2^(d+n))
   (f : Y→*ā d) (Á : õ f) (hΦ : f.ker ≤ frattini Y)
   (z : ÿ Y) (Â : 2 < r) (Ã : r ≤ a) (Ä : a ≤ d) :
   card {x : (ĉ f).range // a ≤ ϔ (z+x.1)} *
     ἓ a r*2^(d.choose 2) ≤ ἓ d r *
     (card ((ĉ f).range)*2^(3*(d*n+(d*(d-1)/2+d)-Đ Y)/(r-2))):=by
 let : ò (ÿ Y):=ŭ _ (Ŋ _)
 have Å : finrank ï (ē Y)=d :=
   (ℏ (Ὤ d) n À f Á hΦ).2.trans (ᾖ d)
 let L:=(ĉ f).range
 let S (x : L):=(𝒯 (z+x.1)).ker
 have Æ (v : î r→ē Y) (h : LinearIndependent ï v) :
     card {x : L // ∀i,v i∈S x}*2^(d.choose 2) ≤
       card L*2^(3*(d*n+(d*(d-1)/2+d)-Đ Y)/(r-2)):=by
   let A:=span ï (range v)
   have Ç : finrank ï A=r:=by unfold A;rw [finrank_span_eq_card h,ϟ]
   let È (x : {x : L // ∀i,v i∈S x}) :
       {x : L // ∀b : A,ō b.1 (z+x.1)=0} :=
     ⟨x.1,fun b↦by
       have É : A ≤ S x.1:=Ἓ.mpr (fun y ⟨i,Ê⟩↦Ê ▸ x.2 i)
       exact É b.2⟩
   have Ê : è È:=fun _ _ Ì↦ö (ó (fun w : {x : L // ∀b : A,ō b.1 (z+x.1)=0}=>w.1) Ì)
   exact (đ _ (Ę È Ê)).trans
     (Xr À f Á hΦ A Ç z Â)
 have Ë:=Zc S Ã (Ä.trans_eq Å.symm) Æ
 rw [Å] at Ë
 exact Ë
lemma ßl (d r : ℕ) : ἓ d r ≤ 2^(d*r):=by
 have h:=ᾰ (s:=(univ : į (î r)))
   (f:=fun i↦2^d-2^i.1) (g:=fun _↦2^d) (fun i _↦἟ _ _)
 simpa [ἓ,ŀ] using h
lemma JM {c z a d r M k : ℕ} (À : r ≤ a) (Á : a ≤ d)
   (h : c*ἓ a r*M ≤ ἓ d r*(z*2^k)) :
   c*M ≤ z*2^(2+r*(d-a)+k):=by
 have Â:=ċ 4 (h.trans (đ _ (ßl d r)))
 have eq : d*r=a*r+r*(d-a):=by
   have h:=Nat.sub_add_cancel Á
   nlinarith only [ó (fun t↦t*r) h]
 rw [eq,û] at Â
 apply ῭ (c:=2^(a*r)) _ (ź _)
 rw [û,û]
 nlinarith only [(đ (c*M) (KP a r À)),Â]
lemma X8 {d n r a : ℕ} (À : card Y=2^(d+n))
   (f : Y→*ā d) (Á : õ f) (hΦ : f.ker ≤ frattini Y)
   (z : ÿ Y) (Â : 2 < r) (Ã : r ≤ a) (Ä : a ≤ d) :
   card {x : (ĉ f).range // a ≤ ϔ (z+x.1)}*2^(d.choose 2) ≤
     card ((ĉ f).range)*2^(2+r*(d-a)+3*(d*n+(d*(d-1)/2+d)-Đ Y)/(r-2)) :=
 JM Ã Ä (Jh À f Á hΦ z Â Ã Ä)
lemma ZV {d n r a : ℕ} (À : card Y=2^(d+n))
   (f : Y→*ā d) (Á : õ f) (hΦ : f.ker ≤ frattini Y)
   (Â : 2 < r) (Ã : r ≤ a) (Ä : a ≤ d) :
   card {x : ÿ Y // x∉(ĉ f).range ∧ a ≤ ϔ x}*2^(d.choose 2) ≤
     card {x : ÿ Y // x∉(ĉ f).range} *
       2^(2+r*(d-a)+3*(d*n+(d*(d-1)/2+d)-Đ Y)/(r-2)):=by
 let : ò (ÿ Y):=ŭ _ (Ŋ _)
 exact vf _ (a ≤ ϔ ·) _ _ (fun z↦
   X8 À f Á hΦ z Â Ã Ä)
end
section
open CategoryTheory
variable {Q : ê} [ð Q] {m d s : ℕ}
lemma KZ (x : Ţ Q m) (À : ø Q=⊥) :
   ĥ ((x.ć ⧸ ø x.ć) ≃* Q):=by
 have Á : ø x.ć ≤ x.ϵ.ker:=by
   intro u Â
   have h:=Ὧ x.ϵ x.Ĳ ⟨u,Â,rfl⟩
   rw [À] at h; exact h
 exact ⟨(𝓊 (ť Á x.ὠ)).trans
   (𝓽 x.ϵ x.Ĳ)⟩
lemma J9 (x : Ţ Q m) (À : ø Q=⊥) (Á : card (ô Q)=2^s) :
   card (ô (x.ć ⧸ ø x.ć))=2^s:=by
 obtain ⟨e⟩:=KZ x À
 have b:=Ķ (e.subgroupMap (ô _)).toEquiv
 change card (ô _)=card ((ô _).map e.toMonoidHom) at b
 rw [ŝ e.toMonoidHom e.surjective] at b
 exact b.trans Á
def Υ (p : Q →* ā d) (x : Ţ Q m):=p.comp x.ϵ
lemma ℑ (p : Q →* ā d) (À : p.ker=ô Q) (x : Ţ Q m) :
   (Υ p x).ker=ô x.ć:=by
 have eq:=𝔆 (x.ὠ.trans (𝒶 x.ć))
 rwa [ŝ x.ϵ x.Ĳ,←À] at eq
lemma jI (p : Q→*ā d) (À : õ p) (Á : p.ker=ô Q)
   (Â : ø Q=⊥) (Ã : card (ô Q)=2^s) (x : Ţ Q m) :
   finrank ï ((ĉ (Υ p x)).range)+s=d*(d+1)/2 :=
 𝒺 (Υ p x) (À.comp x.Ĳ) (ℑ p Á x) (J9 x Â Ã)
instance zb1 (G : Type*) [ð G] [ò G] : ò (ÿ G) :=
 ŭ _ (Ŋ _)
lemma QN (i : ℕ) (x : Ţ Q m) (P : ÿ x.ć→Prop) (À : Ţ Q m→Prop)
   [DecidablePred À] (h : ∀z : Ἡ x,À (ὅ x z)→P z.1) :
   ((ũ i x).filter À).card ≤ card {z : ÿ x.ć // P z}:=by
 let S:=(ũ i x).filter À
 have Á (y : S) : ∃ a : Ἡ x,y.1=ὅ x a :=
   (ℐ.mp (Ω.mp y.2).1).2
 let a (y : S):=(Á y).choose
 have Â (y : S) : y.1=ὅ x (a y):=(Á y).choose_spec
 let Ã (y : S) : {z : ÿ x.ć // P z} :=
   ⟨(a y).val,h _ ((Â y) ▸ (Ω.mp y.2).2)⟩
 have Ä : è Ã:=by
   intro y w eq
   exact ö ((Â y).trans ((ó (ὅ x) (ö (ó (fun z : {z : ÿ x.ć // P z}↦z.1) eq))).trans (Â w).symm))
 simpa only [𝓑,S] using Ῥ Ã Ä
lemma Y2 (i : ℕ) (x : Ţ Q m) : (ũ i x).card ≤ 2^(Đ x.ć):=by
 simpa [
   υ (K:=ï) (V:=ÿ x.ć),Ĩ,Đ] using (QN i x (fun _↦True) (fun _↦True) (fun _ _↦trivial))
lemma ℒ {G : Type*} [ð G] (z : ÿ G) : ΢ (ſ z)=z :=
 (Ŋ ((ŕ G).range) z).choose_spec
lemma ßm (i : ℕ) {x y : Ţ Q (d+s)} (À : y∈ũ i x)
   (p : Q→*ā d) (Á : õ p) (Â : p.ker=ô Q) :
   y.ϐ ≤ d:=by
 obtain ⟨_,z,rfl⟩:=ℐ.mp À
 have Ã : card x.ć=2^(d+(s+x.Ŕ)):=by rw [x.ė,ῶ]
 have Ä:=(ℏ (Ὤ d) (s+x.Ŕ) Ã (Υ p x) (Á.comp x.Ĳ)
   ((ℑ p Â x).le.trans (ᾎ Ã))).2.trans (ᾖ d)
 exact (ᾲ _).trans_eq Ä
def Ĵ (b i : ℕ) (x : Ţ Q m):=if i=x.Ŕ then Đ x.ć-b else 0
lemma Yb {b i : ℕ} {x y : Ţ Q m} (À : y∈ũ i x) (hb : b < Đ x.ć)
   (hν : ∀a : Ἡ x,a.1≠0) :
   Ĵ b (i+1) y ≤ Ĵ b i x+y.ϐ ∧
     (y.ᾶ=false → Ĵ b (i+1) y+1 ≤ Ĵ b i x):=by
 obtain ⟨rfl,z,rfl⟩:=ℐ.mp À
 let c:=ſ z.1
 have Á:=wc c (Zw _ ((ℒ z.1) ▸ hν z))
 have Â:=Á.1
 rw [←jd,ℒ] at Â
 have eb:=J4 c
 have Ã : (ὅ x z).Ŕ=x.Ŕ+1:=rfl
 simp only [Ĵ,Ã,if_true]
 constructor
 · change Đ c.ú-b ≤ Đ x.ć-b+ϔ z.1
   omega
 · intro Æ
   have Ä:=of_decide_eq_false Æ
   rw [←ℒ z.1,Jp] at Ä
   change ¬(0 < finrank ï (ᾏ c) ∨ ἠ c=1) at Ä
   have hε : ἠ c=0:=by omega
   have hâ : finrank ï (ᾏ c)=0:=by omega
   have Å:=jd c
   rw [ℒ] at Å
   change Đ c.ú-b+1 ≤ Đ x.ć-b
   omega
end
section
variable {Y V : ê} [ð Y] [ð V] (p : Y→*V) (c : ì Y)
lemma k6 : ΢ c ∈ (ĉ p).range ↔
   ∃ b : ì V,∃ f : c.ú →* b.ú,b.İ.comp f=p.comp c.İ ∧
     f ý=ý:=by
 constructor
 · rintro ⟨x,Ç⟩
   obtain ⟨z,rfl⟩:=Ŋ ((ŕ V).range) x
   let b:=ϋ z
   obtain ⟨t,Ê⟩:=(Ἐ _).mp (show (ŗ (῔ p z) : ÿ Y)=ŗ c.JE from Ç)
   have À (x y : Y) : t.1 y+t.1 (x*y)+t.1 x=b.1 (p x) (p y)-c.1 x y :=
     ó (fun a : ğ Y↦a.1.val x y) Ê
   let f : c.ú →* b.ú:={
     toFun v:=(p v.1,v.2+t.1 v.1)
     map_one' := Ś p.map_one (by change 0+t.1 1=0;rw [ň];exact t.2)
     map_mul' x y:=Ś (p.map_mul x.1 y.1) (by
       change x.2+y.2+c.1 x.1 y.1+t.1 (x.1*y.1)=(x.2+t.1 x.1)+(y.2+t.1 y.1)+b.1 (p x.1) (p y.1)
       linear_combination (norm:=(ring_nf; simp [ç])) À x.1 y.1) }
   exact ⟨b,f,rfl,Ś p.map_one (by change 1+t.1 1=1;rw [show t.1 1=0 from t.2,œ])⟩
 · rintro ⟨b,f,È,É⟩
   have Á (v : c.ú) : (f v).1=p v.1:=Ō È v
   let Â (x : Y) : c.ú:=(x,0)
   let Ã : c.ú:=ý
   let t (x : Y):=(f (Â x)).2
   have Ä:=ó (fun z : b.ú↦z.2) f.map_one
   have Å (v : Y) (i : ï) : (f ((v,i) : c.ú)).2=t v+i:=by
     rcases ϑ i with rfl|rfl
     · exact (œ _).symm
     · have Æ : ((v,1) : c.ú)=Â v*Ã:=by
         change (v,1)=c.prod (v,0) (1,1)
         simp [prod,c.Ŧ]
       rw [Æ,f.map_mul,show f Ã=ý from É]
       change (f (Â v)).2+1+b.1 (f (Â v)).1 1=t v+1
       rw [b.Ŧ,œ]
   refine ⟨΢ b,(Ἐ _).mpr ?_⟩
   refine ⟨⟨t,Ä⟩,?_⟩
   apply ö;apply ö;funext u v
   have h:=ó (fun z : b.ú↦z.2) (f.map_mul (Â u) (Â v))
   change (f ((u*v,0+0+c.1 u v):c.ú)).2=(f (Â u)).2+(f (Â v)).2+b.1 (f (Â u)).1 (f (Â v)).1 at h
   rw [ň,ň,Å,Á (Â u),Á (Â v)] at h
   change t (u*v)+c.1 u v=t u+t v+b.1 (p u) (p v) at h
   change t v+t (u*v)+t u=b.1 (p u) (p v)-c.1 u v
   linear_combination (norm:=(ring_nf; simp [ç])) h
lemma js {X : ê} [ð X] (b : ì X) (k : b.İ.ker) :
   k.1*k.1=1:=by
 rcases k with ⟨⟨x,i⟩,h⟩
 change x=1 at h
 subst x
 change b.prod (1,i) (1,i)=(1,0)
 simp [prod,b.Ň,Ħ]
lemma QB {X : ê} [ð X] (b : ì X) :
 (ý : b.ú) ∈ b.İ.ker:=rfl
open scoped commutatorElement in
lemma ZW {X E : ê} [ð X] [ð E]
   (b : ì X) (f : E →* b.ú) (À : ∀x:X,x*x=1) :
   ø E ≤ f.ker:=by
 have sq : ô E ≤ (b.İ.comp f).ker:=by
   apply (ı _).mpr
   rintro _ ⟨y,rfl⟩
   change (b.İ.comp f) (y*y)=1
   rw [ù];exact À _
 apply (ı _).mpr
 rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
 · change f (w.1*w.1)=1
   rw [f.map_mul]
   exact js b ⟨f w.1,sq w.2⟩
 · change f ⁅w.1,x⁆=1
   rw [ŋ,ŏ]
   exact (à (b.𝒥 (sq w.2)) (f x)).symm
lemma wK (À : õ p)
   (a : ĩ (p.comp c.İ))
   (Á : (a.1 ⟨ý,show p 1=1 from map_one p⟩).toAdd=1) :
   ΢ c ∈ (ĉ p).range:=by
 let g:=p.comp c.İ
 let S:=V0 g (À.comp c.῏)
 let A:=Additive.ofMul a
 let b:=ϋ (ᾝ S A)
 let f : c.ú →* b.ú:={
   toFun x:=(g x,ŷ S A x)
   map_one' := Ś g.map_one (v7 S A)
   map_mul' x y:=Ś (g.map_mul x y) (𝒸 S A x y) }
 apply (k6 p c).mpr
 refine ⟨b,f,rfl,Ś (map_one p) ?_⟩
 exact (jQ S A ⟨ý,show p 1=1 from map_one p⟩).trans Á
end
section
lemma ZP {A : ê} [ð A] [ò A]
   (À : ∀x:A,x*x=1) (w : A) (Á : w≠1) :
   ∃ χ : A →* Ĉ,(χ w).toAdd=1:=by
 have Â : ϰ 2 A:=fun u↦⟨1,by simpa only [pow_one,Ű] using À u⟩
 obtain ⟨s,Ä⟩:=Â.exists_card_eq
 obtain ⟨i⟩:=ϣ À Ä
 have Ã : ∃ j,(i w).toAdd j≠0:=by
   by_contra! h
   apply Á
   exact i.injective ((show i w=1 from funext h).trans i.map_one.symm)
 obtain ⟨j,Å⟩:=Ã
 let χ : A →* Ĉ :=
   (show Ċ (V s) →* Ĉ from
     { toFun:=fun x↦.ofAdd (x.toAdd j)
       map_one' := rfl
       map_mul' _ _:=rfl }).comp i.toMonoidHom
 exact ⟨χ,(ϑ _).resolve_left Å⟩
variable {E Y V : ê} [ð E] [ð Y] [ð V]
lemma Zz (f : E→*Y) (À : õ f)
   (Á : f.ker ≤ center E) (Â : ∀x:f.ker,x.1*x.1=1)
   (w : E) (Ã : f w∈ô Y) :
   let q:=ą (ø E)
   q w∈center (E ⧸ ø E) ∧ q w*q w=1:=by
 let q:=ą (ø E)
 have Ä:=ď (ø E)
 obtain ⟨v,Ê,e⟩:=(ŝ f À).ge Ã
 let k : f.ker:=⟨v⁻¹*w,by change f (_*_)=1;rw [ù,map_inv,e,inv_mul_cancel]⟩
 have eq : w=v*k.1:=by simp [k]
 have Å : q v∈center (E ⧸ ø E):=(Ὶ E).1
   ((ŝ q Ä).le ⟨v,Ê,rfl⟩)
 have Æ : q v*q v=1:=ó Ĝ ((Ὶ E).2
   ⟨q v,(ŝ q Ä).le ⟨v,Ê,rfl⟩⟩)
 have Ç : q k.1∈center (E ⧸ ø E):=by
   apply á
   intro z
   obtain ⟨x,rfl⟩:=Ä z
   rw [←ù,←ù,à (Á k.2) x]
 have È : q k.1*q k.1=1:=(q.map_mul ..).symm.trans (by rw [Â k,map_one])
 change q w∈_ ∧ q w*q w=1
 rw [eq,q.map_mul]
 refine ⟨(center _).mul_mem Å Ç,?_⟩
 have É : Commute (q v) (q k.1):=(à Å _).symm
 calc
   q v*q k.1*(q v*q k.1)=(q v*q k.1)^2:=(Ű _).symm
   _=q v^2*q k.1^2:=É.mul_pow 2
   _=1:=by rw [Ű,Ű,Æ,È,one_mul]
lemma Qv [ò E] (p : Y→*V) (À : p.ker=ô Y)
   (f : E→*Y) (Á : õ f) (Â : f.ker ≤ center E)
   (Ã : ∀x:f.ker,x.1*x.1=1) (z : f.ker) (Ä : z.1∉ø E) :
   ∃ a : ĩ (p.comp f),(a.1 ⟨z.1,by change p (f z.1)=1;rw [show f z.1=1 from z.2,map_one]⟩).toAdd=1:=by
 let q:=ą (ø E)
 let g:=p.comp f
 let W:=g.ker.map q
 let h:=(q.comp g.ker.subtype).codRestrict W (fun x↦⟨x.1,x.2,rfl⟩)
 have Å (w : g.ker):=Zz f Á Â Ã w.1 (À ▸ (show f w.1∈p.ker from w.2))
 have sq (v : W) : v*v=1:=by
   obtain ⟨w,É,e⟩:=v.2
   apply ö
   change v.1*v.1=1
   rw [←e]
   exact (Å ⟨w,É⟩).2
 let Æ : g.ker:=⟨z.1,by change p (f z.1)=1;rw [show f z.1=1 from z.2,map_one]⟩
 have Ç : h Æ≠1:=by
   intro È;apply Ä
   exact (ī _).mp (ó Ĝ È)
 obtain ⟨χ,hχ⟩:=ZP sq (h Æ) Ç
 let a := χ.comp h
 refine ⟨⟨a,?_⟩,hχ⟩
 intro x w
 apply ó χ
 apply ö
 change q (x*w.1*x⁻¹)=q w.1
 rw [ù,ù,map_inv,à (Å w).1 (q x),Ź]
end
section
variable {Y V : ê} [ð Y] [ð V] [ò Y]
lemma ZA (p : Y→*V) (À : õ p) (Á : p.ker=ô Y)
   (Â : ∀x:V,x*x=1) (c : ì Y) :
   (ý : c.ú) ∈ ø c.ú ↔ ΢ c ∉ (ĉ p).range:=by
 constructor
 · intro Ã h
   obtain ⟨b,f,_,Ä⟩:=(k6 p c).mp h
   have e : f (ý : c.ú)=1:=ZW b f Â Ã
   rw [Ä] at e
   exact (by decide : (1:ï)≠0) (ó (fun w : b.ú↦w.2) e)
 · intro h
   by_contra Ã
   obtain ⟨a,Å⟩:=Qv p Á c.İ c.῏ c.𝒥
     (js c) ⟨ý,QB c⟩ Ã
   exact h (wK p c À a Å)
lemma wx {d : ℕ} (p : Y→*ā d)
   (À : õ p) (Á : p.ker=ô Y) (c : ì Y) :
   (ý : c.ú) ∈ ø c.ú ↔ ΢ c ∉ (ĉ p).range :=
 ZA p À Á (fun x↦show x.toAdd+x.toAdd=0 from ὧ _) c
end
def Ε {X : Type*} (S : į X) (a : X → ℕ) (j : ℕ):=(S.filter (fun x↦j ≤ a x)).card
lemma QM {X : Type*} (S : į X) (a : X → ℕ) {j r : ℕ} (h : r ≤ j) :
   (S.filter (fun x↦a x=j)).card ≤ Ε S a r:=by
 apply 𝖇
 intro x À
 obtain ⟨Á,Â⟩:=Ω.mp À
 exact Ω.mpr ⟨Á,Â ▸ h⟩
lemma QQ {X : Type*} (S : į X) (a : X → ℕ) {j r k E À M : ℕ} (h : r ≤ j)
   (Á : k+À ≤ E) (Â : Ε S a r*2^E ≤ M*2^À) :
   (S.filter (fun x↦a x=j)).card*2^k ≤ M:=by
 apply ῭ (c:=2^À) _ (by positivity)
 rw [ἶ,←û]
 exact (ġ (QM S a h) (ß Á)).trans Â
lemma WK {d s i t u Δ : ℕ} (hd : 10000 ≤ d) (À : s ≤ d)
   (hi : i+u+1=t) (ht : 2*(s+t) ≤ d+2*Δ+1) (Á : 2*Δ+12 ≤ u) :
   u*(d/100)+d+(d*(s+i)+s) ≤ (d-1)*(d-2)/2:=by
 have Â : 2*(d/100) ≤ d:=by omega
 have Ã : 2*(s+i)+2*u+1 ≤ d+2*Δ := by omega
 have Ä : d=(d-2)+2:=by omega
 have Å : d-1=(d-2)+1:=by omega
 apply (` å).mpr
 rw [Å]
 nlinarith only [(ċ d Ã),(ċ d Á),(ċ u Â),À,Ä,ó (fun x : ℕ ↦ x*x) Ä,Ὓ d]
lemma KK {d u Δ : ℕ} (hd : 10000 ≤ d) (hΔ : 1000*Δ ≤ d+1000) (hu : u < 2*Δ+12) :
   u*d ≤ 9*d^2/20:=by
 apply (` (by decide : 0 < 20)).mpr
 have h : 20*u ≤ 9*d:=by omega
 nlinarith only [(đ d h)]
lemma wr {X : Type*} (S : į X) (a : X → ℕ)
   {M d s t i u Δ K : ℕ} (À : S.card ≤ M) (Á : 10000 ≤ d) (Â : s ≤ d) (hΔ : 1000*Δ ≤ d+1000)
   (Ã : i+u+1=t) (Ä : 2*(s+t) ≤ d+2*Δ+1) (hK : K ≤ d*(s+i)+s)
   (Å : ∀x∈S,a x ≤ d)
   (Æ : Ε S a 1*2^((d-1)*(d-2)/2) ≤ M*2^(d+K))
   (Ç : ∀ j,d/100 ≤ j → j ≤ d → Ε S a j*2^((d/2-1000)*j) ≤ M)
   (È : Ε S a 100*2^(9*d^2/20) ≤ M) :
   (∑ x ∈ S,2^(min u (d/2-1000)*a x)) ≤
     M*((d+3)*2^(if u < 2*Δ+12 then 100*u else 0)):=by
 let z:=min u (d/2-1000)
 let É:=if u < 2*Δ+12 then 100*u else 0
 have Ê : z ≤ u:=min_le_left ..
 have Ë : z ≤ d/2-1000:=min_le_right ..
 have Ì (j : ℕ) (Ð : j ≤ d) :
     (S.filter (fun x↦a x=j)).card*2^(z*j) ≤ M*2^É:=by
   by_cases hnear : u < 2*Δ+12
   · change _ ≤ M*2^(if _ then _ else _)
     rw [if_pos hnear]
     by_cases zcT : 100 ≤ j
     · have Í : z*j+0 ≤ 9*d^2/20:=by
         rw [Nat.add_zero]; exact (ġ Ê Ð).trans (KK Á hΔ hnear)
       have Î:=QQ S a (k:=z*j) zcT Í (by simpa using È)
       exact Î.trans (𝕫 _ (by positivity))
     · apply ġ ((𝕸 _ _).trans À)
       apply ß
       rw [ř 100]
       exact ġ Ê (by omega)
   · change _ ≤ M*2^(if _ then _ else _)
     rw [Ἆ hnear,ᾊ,𝓪]
     by_cases hj0 : j=0
     · simpa [hj0] using ((𝕸 S (fun x↦a x=0)).trans À)
     by_cases hm : d/100 ≤ j
     · exact (ġ (QM S a (le_refl j))
         (ß (đ _ Ë))).trans (Ç j hm Ð)
     · apply QQ S a (r:=1) (by omega) _ Æ
       have h6 := ġ Ê (show j ≤ d/100 by omega)
       have h5 := WK Á Â Ã Ä (𝔥 hnear)
       omega
 have Ï : ∀ x ∈ S,a x ∈ ϯ (d+1):=fun x Ñ↦℻.mpr (Nat.lt_succ_of_le (Å x Ñ))
 rw [←Finset.sum_fiberwise_of_maps_to' Ï (fun j↦2^(z*j))]
 calc
   _ ≤ ∑ _j ∈ ϯ (d+1),M*2^É:=by
     apply ϝ
     intro j Ð
     simpa using Ì j (Nat.le_of_lt_succ (℻.mp Ð))
   _=(d+1)*(M*2^É):=by simp
   _ ≤ (d+3)*(M*2^É):=đ _ (by omega)
   _=_:=by ring
lemma KH {d K : ℕ} (hd : 10000 ≤ d) (À : 5*K ≤ 3*d^2) :
   3*K/(d/100-2) ≤ 400*d:=by
 let r:=d/100-2
 let v:=3*K/r
 have Á : d ≤ 200*r:=by dsimp [r]; omega
 have Â : v*r ≤ 3*K:=𝔕 _ _
 have Ã := đ v Á
 have Ä := ċ 200 Â
 have Å : d*v ≤ d*(400*d):=by nlinarith only [À,Ã,Ä,Ὓ (d^2)]
 exact Nat.le_of_mul_le_mul_left Å (by omega)
lemma Zn {d K j : ℕ} (À : 10000 ≤ d) (Á : 5*K ≤ 3*d^2) (Â : j ≤ d) :
   (d/2-1000)*j+(3+(d/100)*(d-j)+3*K/(d/100-2)) ≤ d*(d-1)/2:=by
 have Ã : d/100 ≤ d/2-1000:=by omega
 have Ä : (d/2-1000)*j+(d/2-1000)*(d-j)=(d/2-1000)*d:=by rw [←ι,𝖚 Â]
 have Å : (d/2-1000)*2+2000 ≤ d:=by omega
 have Æ : d-1+1=d:=by omega
 apply (` å).mpr
 nlinarith only [(đ (d-j) Ã),Ä,(KH À Á),(ċ d Å),(ó (d*·) Æ),À]
lemma wv {d K : ℕ} (À : 10000 ≤ d) (Á : 5*K ≤ 3*d^2) :
   9*d^2/20+(3+100*(d-100)+3*K/(100-2)) ≤ d*(d-1)/2:=by
 change 9*d^2/20+(3+100*(d-100)+3*K/98) ≤ d*(d-1)/2
 have Â:=𝔕 (3*K) 98
 have Ã:=𝔕 (9*d^2) 20
 have Ä:=ó (d*·) (show d-1+1=d by omega)
 have Å:=ċ d À
 have Æ : d-100 ≤ d:=἟ _ _
 apply (` å).mpr
 nlinarith only [Â,Ã,Ä,Å,Æ,Á,À]
lemma V1 {n c X B k : ℕ} (À : n*2^X ≤ c*2^B) (Á : k+B ≤ X) :
   n*2^k ≤ c:=by
 apply ῭ (c:=2^B) _ (by positivity)
 rw [ἶ,←û]
 exact (ċ n (ß Á)).trans À
lemma yK {X : Type*} (S : į X) (a : X → ℕ) {M d K : ℕ}
   (À : 10000 ≤ d) (Á : 5*K ≤ 3*d^2)
   (Â : ∀ r j : ℕ,3 ≤ r → r ≤ j → j ≤ d →
     Ε S a j*2^(d*(d-1)/2) ≤ M*2^(3+r*(d-j)+3*K/(r-2))) :
   (∀ j,d/100 ≤ j → j ≤ d → Ε S a j*2^((d/2-1000)*j) ≤ M) ∧
     Ε S a 100*2^(9*d^2/20) ≤ M:=by
 constructor
 · intro j Ã Ä
   exact V1 (Â (d/100) j (by omega) Ã Ä) (Zn À Á Ä)
 · exact V1 (Â 100 100 (by decide) ᾋ (by omega)) (wv À Á)
lemma V9 {d s t i u Δ K : ℕ} (À : 10000 ≤ d) (Á : s ≤ d)
   (hΔ : 1000*Δ ≤ d+1000) (ht : 2*(s+t) ≤ d+2*Δ+1) (hi : i+u+1=t) (Â : K ≤ d*(s+i)+s) :
   5*K ≤ 3*d^2:=by
 have Ã : 2*(s+i) ≤ d+2*Δ+1:=by omega
 nlinarith only [(ċ d Ã),(ċ d hΔ),Â,Á,ċ d À]
lemma Zv {X : Type*} (À : ℕ → X → į X) (h : ℕ → X → ℕ)
   (a : ℕ → X → X → ℕ) (K : ℕ → X → ℕ) {d s t b Δ : ℕ}
   (Á : 10000 ≤ d) (Â : s ≤ d) (hΔ : 1000*Δ ≤ d+1000) (Ã : 2*(s+t) ≤ d+2*Δ+1)
   (Ä : ∀ i < t,∀x,h i x ≤ (2*s+1)*s+2*s*i)
   (Å : ∀ i < t,∀x,(À i x).card ≤ 2^(b+h i x))
   (Æ : ∀ i < t,∀x,∀y∈À i x,h (i+1) y ≤ h i x+a i x y)
   (Ç : ∀ i < t,∀x,∀y∈À i x,a i x y ≤ d)
   (È : ∀ i < t,∀x,K i x ≤ d*(s+i)+s)
   (É : ∀ i < t,∀x,Ε (À i x) (a i x) 1*2^((d-1)*(d-2)/2) ≤ 2^(b+h i x)*2^(d+K i x))
   (Ê : ∀ i < t,∀x,∀r j : ℕ,3 ≤ r → r ≤ j → j ≤ d →
     Ε (À i x) (a i x) j*2^(d*(d-1)/2) ≤ 2^(b+h i x)*2^(3+r*(d-j)+3*K i x/(r-2)))
   (Ě : X) :
   let w:=t-(d/2-1000)
   let U:=2*Δ+12
   ὄ À t 0 Ě ≤ (d+3)^t*2^(t*(b+h 0 Ě)+(2*s+1)*w*(s+w)+50*U*(U+1)):=by
 have Ë (i u) (hi : i+(u+1)=t) (x : X) :
     (∑ y ∈ À i x,2^(min u (d/2-1000)*a i x y)) ≤
      2^(b+h i x)*((d+3)*2^(if u < 2*Δ+12 then 100*u else 0)):=by
   have Ì : i < t:=by omega
   have hi' : i+u+1=t:=by omega
   have hK' := È i Ì x
   obtain ⟨Î,Ï⟩:=yK _ _ Á (V9 Á Â hΔ Ã hi' hK') (Ê i Ì x)
   exact wr _ _ (Å i Ì x) Á Â hΔ hi' Ã hK' (Ç i Ì x) (É i Ì x) Î Ï
 apply (K7 À h a (fun i x↦2^(b+h i x)) t b (d/2-1000) ((2*s+1)*s) (2*s) d (2*Δ+12)
   Ä (fun _ _ _↦le_refl _) Æ Ë Ě).trans
 apply ċ
 apply ß
 let w:=t-(d/2-1000)
 have Í : w*((2*s+1)*s+2*s*w)≤(2*s+1)*w*(s+w):=by nlinarith only [Ὓ (w^2)]
 exact ᾱ (𝔔 Í _) _
section
open CategoryTheory
structure ᾞ (d s : ℕ) where
 ć : ĵ
 ė : card ć=2^(d+s)
 š : ć →* ā d
 Ĳ : õ š
 ὞ : š.ker=ô ć
 ℃ : ø ć=⊥
 ⅋ : card (ô ć)=2^s
variable {d s : ℕ} (R : ᾞ d s)
abbrev ρ:=Ţ R.ć (d+s)
abbrev ĝ (d s : ℕ):=d*(d+1)/2-s
lemma ZD (d : ℕ) : d*(d-1)/2+d=d*(d+1)/2:=by
 have h:=῜ d
 dsimp [ę] at h
 rw [show d*(d+1)=d^2+d by ring,←h]
 omega
lemma y9 (x : ρ R) :
   finrank ï ((ĉ (Υ R.š x)).range)=ĝ d s:=by
 have h:=jI R.š R.Ĳ R.὞ R.℃ R.⅋ x
 dsimp [ĝ];omega
lemma XY (x : ρ R) : ĝ d s ≤ Đ x.ć:=by
 rw [←y9 R x]
 exact ᾲ _
lemma wa (x : ρ R) : ĝ d s+Ĵ (ĝ d s) x.Ŕ x=Đ x.ć:=by
 simp only [Ĵ,if_true]
 have h:=XY R x
 omega
lemma kw (x : ρ R) (a : Ἡ x) :
   a.1∉(ĉ (Υ R.š x)).range:=by
 rw [←ℒ a.1]
 exact (wx (Υ R.š x) (R.Ĳ.comp x.Ĳ) (ℑ _ R.὞ x) _).mp (a.2 rfl)
lemma Wv (x : ρ R) (a : Ἡ x) : ĝ d s < Đ x.ć:=by
 let S:=(ĉ (Υ R.š x)).range
 have À : S<⊤ := lt_top_iff_ne_top.mpr (fun Á↦kw R x a (show a.1∈S from Á.symm ▸ ἴ))
 have h:=𝕍 À
 rw [ⅇ,y9] at h
 exact h
def ὢ (i : ℕ) (x : ρ R):=if i=x.Ŕ then d*(s+i)+(d*(d-1)/2+d)-Đ x.ć else 0
lemma Y8 (i : ℕ) (x : ρ R) : ὢ R i x ≤ d*(s+i)+s:=by
 by_cases h : i=x.Ŕ
 · rw [ὢ,if_pos h,ZD]
   have À := XY R x
   dsimp [ĝ] at À
   omega
 · simp [ὢ,h]
lemma Wf {i : ℕ} (x : ρ R) (P : ÿ x.ć→Prop)
   (À : ρ R→Prop) [DecidablePred À]
   (Á : ∀a : Ἡ x,À (ὅ x a)→P a.1) {n k : ℕ}
   (Â : card {z:ÿ x.ć // z∉(ĉ (Υ R.š x)).range ∧ P z}*n ≤
     card {z:ÿ x.ć // z∉(ĉ (Υ R.š x)).range}*k) :
   ((ũ i x).filter À).card*n ≤ 2^(Đ x.ć)*k:=by
 apply ((đ n (QN i x (fun z↦z∉(ĉ (Υ R.š x)).range ∧ P z) À (fun a h↦And.intro (kw R x a) (Á a h)))).trans Â).trans
 apply đ k
 have Ã:=Ę
   (Ĝ : {z:ÿ x.ć // z∉(ĉ (Υ R.š x)).range}→ÿ x.ć)
   ῰
 rwa [υ (K:=ï) (V:=ÿ x.ć),Ĩ] at Ã
lemma KB (x : ρ R) : card x.ć=2^(d+(s+x.Ŕ)):=by
 rw [x.ė,ῶ]
lemma VT (x : ρ R) : (Υ R.š x).ker ≤ frattini x.ć :=
 (ℑ _ R.὞ x).le.trans (ᾎ (KB R x))
lemma JT {i r j : ℕ} (x : ρ R) (hr : 3 ≤ r) (À : r ≤ j) (Á : j ≤ d) :
   Ε (ũ i x) Ţ.ϐ j*2^(d*(d-1)/2) ≤
     2^(ĝ d s+Ĵ (ĝ d s) i x)*2^(3+r*(d-j)+3*ὢ R i x/(r-2)):=by
 by_cases hi : i=x.Ŕ
 · subst i
   have Â:=ZV (KB R x) (Υ R.š x) (R.Ĳ.comp x.Ĳ) (VT R x)
     (by omega : 2 < r) À Á
   rw [ὔ] at Â
   have h:=Wf R (i:=x.Ŕ) x (fun z↦j ≤ ϔ z) (fun v↦j ≤ v.ϐ) (fun _ h↦h) Â
   rw [wa,ὢ,if_pos rfl]
   exact h.trans (ċ _ (ß (by omega)))
 · simp [Ε,ũ,hi]
lemma ßn {i : ℕ} (x : ρ R) (À : 1 ≤ d) :
   Ε (ũ i x) Ţ.ϐ 1*2^((d-1)*(d-2)/2) ≤
     2^(ĝ d s+Ĵ (ĝ d s) i x)*2^(d+ὢ R i x):=by
 by_cases hi : i=x.Ŕ
 · subst i
   let L:=(ĉ (Υ R.š x)).range
   let D:=d*(d-1)/2
   let K:=d*(s+x.Ŕ)+(D+d)-Đ x.ć
   have Á : card {z : ÿ x.ć // z∉L ∧ 0 < ϔ z}*2^(D+d) ≤
       card {z : ÿ x.ć // z∉L}*2^(d+K):=by
     apply vf
     intro z
     have h:=XJ (KB R x) (Υ R.š x) (R.Ĳ.comp x.Ĳ) (VT R x) À z
     apply h.trans
     rw [û]
     exact (đ _ (἟ ..)).trans_eq (by ring)
   have h:=Wf R (i:=x.Ŕ) x (fun z↦0 < ϔ z) (fun v↦1 ≤ v.ϐ) (fun _ h↦h) Á
   have Â : (d-1)*(d-2)/2 ≤ D+d:=(Nat.div_le_div_right (ġ (἟ ..) (by omega))).trans (𝔤 ..)
   rw [wa,ὢ,if_pos rfl]
   exact (ċ _ (ß Â)).trans h
 · simp [Ε,ũ,hi]
end
lemma ℓ {G H : Type*} [ð G] [ð H] (f : G→*H) :
   (ô G).map f ≤ ô H:=by
 rw [ô,Ŭ,ı]
 rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
 exact (ù f x x).symm ▸ Ĥ ⟨f x,rfl⟩
lemma Qa {G H : Type*} [ð G] [ð H] (f : G→*H) :
   (ø G).map f ≤ ø H:=by
 rw [ø,Ŭ,ı]
 have À (x : ô G) : f x.1∈ô H:=ℓ f ⟨x.1,x.2,rfl⟩
 rintro _ ⟨_,(⟨x,rfl⟩|⟨⟨x,y⟩,rfl⟩),rfl⟩
 · rw [ù];exact Ĥ (.inl ⟨⟨_,À x⟩,rfl⟩)
 · rw [ŋ];exact Ĥ (.inr ⟨(⟨_,À x⟩,f y),rfl⟩)
lemma Zm (G : Type*) [ð G] : (ô G).Characteristic :=
 𝓾.mpr (fun e↦ℓ e.toMonoidHom)
lemma jq {G : Type*} [ð G] (H : Ā G) (h : ô G ≤ H) :
   H.Normal:=by
 constructor
 intro x À g
 have e : g*x*g⁻¹=⁅g,x⁆*x:=by rw [ὓ];group
 exact e ▸ H.mul_mem (h (ᾚ G (ĕ g x).2)) À
lemma KG {G : ê} [ð G] [ò G] {m : ℕ}
   (À : card G=2^m) (h : ô G ≤ ø G) : ô G=⊥ := by
 induction m generalizing G with
 | zero =>
   have Á:=À
   have Â:=(𝔅.mp Á).1
   exact ᾿.mpr (fun x _↦ὗ.mpr (Â.elim x 1))
 | succ m Ë =>
   obtain ⟨u,_,É,Ê⟩:=ℎ Ι (Α À) ⊤
     (by rw [ὕ,À];exact ᾅ _ (ℼ _))
   let N:=zpowers u
   let _:=ᾕ u É
   let q:=ą N
   have sq:=ď N
   have Ã : ô (G ⧸ N) ≤ ø (G ⧸ N):=by
     rw [←ŝ q sq,←ᾛ q sq]
     exact ℹ h
   have Ä:=Ë (Ῑ å Ê À) Ã
   have Å:=(Ŀ N) ▸
     (ἱ _).mp ((ŝ q sq).trans Ä)
   have Æ : card N=2:=(Ἕ u).trans Ê
   have Ç:=ἄ.mpr É
   have È (x : N) : x*x=1:=by
     simpa only [Æ,Ű] using (pow_card_eq_one' (x:=x))
   have z:=k7 À (by rw [ϒ À];exact Å.trans Ç)
     (fun x↦by
       have Á:=Å ((ϒ À).le x.2)
       exact ö (ó (fun z : N↦z.1) (È ⟨x.1,Á⟩)))
   exact ᾿.mpr (h.trans z.le)
lemma WO {G : ê} [ð G] [ò G] {m : ℕ} (À : card G=2^m)
   (H : Ā G) (Á : ô G ≤ H)
   (Â : ô G≤(ô H).map H.subtype ⊔ ø G) :
   (ô H).map H.subtype=ô G:=by
 let:=jq H Á
 let:=Zm H
 let K:=(ô H).map H.subtype
 let q:=ą K
 have sq:=ď K
 have le:=ℹ (f:=q) Â
 rw [ŝ q sq,𝓢,((ἱ _).mpr (Ŀ K).ge),bot_sup_eq,ᾛ q sq] at le
 obtain ⟨n,Ä⟩:=((Α À).to_quotient K).exists_card_eq
 have Ã:=(ἱ _).mp ((ŝ q sq).trans (KG Ä le))
 exact ť (ℓ H.subtype) (Ã.trans (Ŀ K).le)
lemma YM {G : Type*} [ð G] (H : Ā G) (À : ô G ≤ H)
   (hΦ : (ô H).map H.subtype=ô G) :
   (ø H).map H.subtype=ø G:=by
 let:=jq H À
 let K:=(ø H).map H.subtype
 let q:=ą K
 let h:=q.comp H.subtype
 have Á (x : H) (hx : x∈ø H) : h x=1:=(ī _).mpr ⟨x,hx,rfl⟩
 have Â (x : ô H) : h x.1*h x.1=1:=by
   rw [←ù]
   exact Á _ (Ĥ (.inl ⟨x,rfl⟩))
 have Ã (x : ô H) (y : H) : h x.1*h y=h y*h x.1:=by
   apply ŏ.mp
   rw [←ŋ]
   exact Á _ (Ĥ (.inr ⟨(x,y),rfl⟩))
 have Ä (g : G) (x : H) (hx : x∈ô H) :
     q (g*x.1*g⁻¹)=h x:=by
   let h' := q.comp ((𝔴 g).toMonoidHom.comp H.subtype)
   apply MonoidHom.eqOn_closure (f:=h') (g:=h) (s:=range (fun y : H↦y*y)) _ hx
   rintro _ ⟨y,rfl⟩
   let n := ⁅g,y.1⁆
   obtain ⟨w,È,É⟩:=(hΦ.ge (ᾚ G (ĕ g y.1).2))
   have Å : g*y.1*g⁻¹=w.1*y.1:=by rw [←show n=w.1 from É.symm];dsimp [n,ὓ];group
   have eq : h' y=h w*h y:=by change q (g*y.1*g⁻¹)=q w.1*q y.1;rw [Å,ù]
   rw [ù,ù,eq]
   have Æ:=Ã ⟨w,È⟩ y
   calc
     h w*h y*(h w*h y)=(h w*(h y*h w))*h y:=by group
     _=(h w*h w)*(h y*h y):=by rw [←Æ];group
     _=h y*h y:=by rw [Â ⟨w,È⟩,one_mul]
 refine ť (Qa H.subtype) ?_
 change ø G ≤ K
 rw [←Ŀ K,ø,ı]
 rintro _ (⟨x,rfl⟩|⟨⟨x,g⟩,rfl⟩)
 · obtain ⟨v,Ê,e⟩:=hΦ.ge x.2
   change q (x.1*x.1)=1
   rw [←e,ù]
   exact Â ⟨v,Ê⟩
 · obtain ⟨v,Ê,e⟩:=hΦ.ge x.2
   have Ç:=Ä g v Ê
   change q (g*v.1*g⁻¹)=q v.1 at Ç
   rw [ù,ù,map_inv] at Ç
   have Æ:=mul_inv_eq_iff_eq_mul.mp Ç
   change q ⁅x.1,g⁆=1
   rw [←e,ŋ]
   exact ŏ.mpr Æ.symm
lemma wm {G : ê} [ð G] [ò G] {m : ℕ} (À : card G=2^m)
   (H : Ā G) (Á : ô G ≤ H)
   (Â : ô G≤(ô H).map H.subtype ⊔ ø G) :
   (ô H).map H.subtype=ô G ∧
     (ø H).map H.subtype=ø G:=by
 let h:=WO À H Á Â
 exact ⟨h,YM H Á h⟩
def V7 {E G : Type*} [ð E] [ð G] (f : E→*G) (H : Ā G) :
 H.comap f →* H:=(f.comp (H.comap f).subtype).codRestrict H (fun x↦x.2)
lemma yx {E G : Type*} [ð E] [ð G]
   (f : E→*G) (À : õ f) (H : Ā G) :
   õ (V7 f H):=by
 intro x
 obtain ⟨y,Á⟩:=À x.1
 exact ⟨⟨y,show f y∈H from Á ▸ x.2⟩,ö Á⟩
lemma VQ {E G : ê} [ð E] [ò E] [ð G] {m : ℕ}
   (À : card E=2^m) (f : E→*G) (Á : õ f)
   (Â : f.ker ≤ ø E) (H : Ā G) (Ã : ô G ≤ H)
   (hΦ : (ô H).map H.subtype=ô G) :
   (ø (H.comap f)).map (H.comap f).subtype=ø E:=by
 let M:=H.comap f
 let p:=V7 f H
 have Ä:=yx f Á H
 have sq : ô E ≤ M :=
   fun x È↦Ã ((ℓ f) (show f x ∈ (ô E).map f from ⟨x,È,rfl⟩))
 apply (wm À M sq _).2
 intro x È
 obtain ⟨v,É,Ê⟩:=hΦ.ge ((ℓ f) (show f x∈(ô E).map f from ⟨x,È,rfl⟩))
 obtain ⟨w,Ë,Å⟩:=(ŝ p Ä).ge É
 have ew' : f w.1=f x:=(ó Ĝ Å).trans Ê
 have z : x*w.1⁻¹∈f.ker:=by rw [ᾳ,ù,map_inv,ew',ἇ]
 have Æ:=(show ø E ≤ (ô M).map M.subtype ⊔ ø E from Ὼ) (Â z)
 have Ç:=(show (ô M).map M.subtype ≤ (ô M).map M.subtype ⊔ ø E from ᾇ) (show w.1∈(ô M).map M.subtype from ⟨w,Ë,rfl⟩)
 simpa only [ℸ] using ℽ _ Æ Ç
def ℔ {G : Type*} [ð G] (c : ì G) (H : Ā G) : ì H :=
 ϋ (῔ H.subtype c.JE)
def Q7 {G : Type*} [ð G] (c : ì G) (H : Ā G) :
   (℔ c H).ú ≃* H.comap c.İ where
 toFun z:=⟨(z.1.val,z.2),z.1.2⟩
 invFun z:=(⟨z.1.1,z.2⟩,z.1.2)
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
lemma ßo {G : Type*} [ð G] (c : ì G) (S : Ā c.ú)
   (h : ý∈S) : c.İ.ker ≤ S:=by
 rintro ⟨x,t⟩ (hx : x=1)
 subst x
 rcases ϑ t with rfl|rfl
 · exact S.one_mem
 · exact h
lemma Zu {G : ê} [ð G] [ò G] {m : ℕ}
   (À : card G=2^m) (H : Ā G) (Á : ô G ≤ H)
   (hΦ : (ô H).map H.subtype=ô G) (c : ì G) :
   ý∈ø (℔ c H).ú ↔ ý∈ø c.ú:=by
 let e:=Q7 c H
 let M:=H.comap c.İ
 have Â : card c.ú=2^(m+1):=by rw [c.𝓻,À,ϊ,ř]
 constructor
 · intro Ä
   have Ã : e (ý:(℔ c H).ú)∈ø M :=
     Qa e.toMonoidHom ⟨_,Ä,rfl⟩
   exact Qa M.subtype ⟨_,Ã,rfl⟩
 · intro h
   have eq:=VQ Â c.İ c.῏ (ßo c _ h) H Á hΦ
   obtain ⟨x,Ä,Å⟩:=eq.ge h
   have eq' : x=e (ý:(℔ c H).ú):=ö Å
   rw [eq'] at Ä
   obtain ⟨y,Æ,Ç⟩:=(ᾛ e.toMonoidHom e.surjective).ge Ä
   exact e.injective Ç ▸ Æ
lemma y6 {I G : ê} [Κ I] [ð G] [ò G] (f : I→G)
   (gen : closure (range f)=⊤) :
   ∃S : į I,closure (f '' (S : Ŝ I))=⊤ ∧ 2^S.card ≤ card G:=by
 let H (S : į I):=closure (f '' (S : Ŝ I))
 let C:=univ.filter (fun S : į I↦2^S.card ≤ card (H S))
 have ne : C.Nonempty:=⟨∅,Ω.mpr ⟨ᾃ _,by simp [H]⟩⟩
 obtain ⟨S,É,Ê⟩:=C.exists_max_image (fun S↦card (H S)) ne
 have À:=(Ω.mp É).2
 have Á : H S=⊤ := by
   by_contra h
   have Â : ∃i,f i∉H S:=by
     by_contra! hall
     exact h (Ἂ (gen ▸ (ı (H S)).mpr (by rintro _ ⟨i,rfl⟩;exact hall i)))
   obtain ⟨i,Ë⟩:=Â
   let T:=insert i S
   have Ã : i∉S:=fun mem↦Ë (Ĥ ⟨i,mem,rfl⟩)
   have Ä : H S ≤ H T:=Subgroup.closure_mono (Set.image_mono (by intro x È;exact Finset.mem_insert_of_mem È))
   have Å : ¬H T ≤ H S:=fun h'↦Ë (h' (Ĥ ⟨i,Finset.mem_insert_self ..,rfl⟩))
   let j:=(H S).relIndex (H T)
   have h4 : 0 < j:=ᾼ
   have jn : j≠1:=fun h'↦ Å (Subgroup.relIndex_eq_one.mp h')
   have eq : j*card (H S)=card (H T):=by
     rw [←Ķ (Subgroup.subgroupOfEquivOfLe Ä).toEquiv]
     exact ((H S).subgroupOf (H T)).index_mul_card
   have Æ : 2*card (H S) ≤ card (H T):=eq ▸ đ _ (show 2 ≤ j by omega)
   have Ç : T∈C:=Ω.mpr ⟨ᾃ _,by
     rw [show T.card=S.card+1 from ℮ Ã,pow_succ',ř 2]
     exact (đ 2 À).trans ((ř ..).le.trans Æ)⟩
   have hg:=Ê T Ç
   have h2:=ᾼ (α:=H S)
   omega
 exact ⟨S,Á,À.trans (H S).card_le_card_group⟩
lemma wt {d p : ℕ} (À : 0 < p) {G : Type*} [ð G] (z : î d → G)
   (Á : ∀ i,z i^p=1) (Â : Pairwise fun i j↦Commute (z i) (z j)) :
   ò (closure (range z)) ∧ card (closure (range z)) ≤ p^d:=by
 let S (i : î d):=zpowers (z i)
 have Ã : Pairwise (fun i j : î d ↦ ∀ (x:S i) (y:S j),Commute ((S i).subtype x) ((S j).subtype y)):=by
   change Pairwise (fun i j : î d ↦ ∀ (x:S i) (y:S j),Commute (x:G) (y:G))
   intro i j h x y
   obtain ⟨u,Ç⟩:=x.2
   obtain ⟨v,È⟩:=y.2
   rw [←Ç,←È]
   exact ((Â h).zpow_left _).zpow_right _
 let f:=MonoidHom.noncommPiCoprod (fun i↦(S i).subtype) Ã
 let _ (i : î d) : ò (S i):=ᾬ (by
   rw [Ἕ]
   exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨p,À,Á i⟩).orderOf_pos.ne')
 have Ä (i : î d) : card (S i) ≤ p:=by
   rw [Ἕ]
   exact Ᾱ À (𝕥 (Á i))
 have Å : closure (range z) ≤ f.range:=by
   apply (ı _).mpr
   rintro _ ⟨i,rfl⟩
   rw [MonoidHom.noncommPiCoprod_range (fun i↦(S i).subtype) (hcomm:=Ã)]
   apply (le_iSup (fun i : î d↦(S i).subtype.range) i)
   exact ⟨⟨z i,ℷ _⟩,rfl⟩
 let _:=ŭ f.rangeRestrict f.rangeRestrict_surjective
 have Æ:=Ř
   (𝔙 Å) (ℰ Å)
 refine ⟨Æ,?_⟩
 calc
   _ ≤ card f.range:=Ę _ (ℰ Å)
   _ ≤ card ((i:î d) → S i):=Ϛ _ f.rangeRestrict_surjective
   _ = ∏ i : î d,card (S i):=ῼ
   _ ≤ ∏ _ : î d,p:=ᾰ (fun i _↦Ä i)
   _=_:=by simp
lemma Vj {Y : ê} [ð Y] (x y : Y ⧸ ô Y) : Commute x y:=by
 have h (a : Y ⧸ ô Y) : a*a=1:=by
   obtain ⟨w,rfl⟩:=ď (ô Y) a
   rw [←ù]
   exact (ī _).mpr (Ĥ ⟨w,rfl⟩)
 have À (a : Y ⧸ ô Y) : a⁻¹=a:=ᾭ (h a)
 exact calc x*y=(x*y)⁻¹ := (À _).symm
            _=y*x:=by rw [ᾈ,À,À]
lemma Zs (Y : ê) [ð Y] [ò Y] {s : ℕ}
   (À : card (ô (Y ⧸ ø Y))=2^s) :
   ∃ H : Ā Y,ô Y ≤ H ∧
     ô Y ≤ (ô H).map H.subtype ⊔ ø Y ∧
     (ô Y).relIndex H ≤ 2^s:=by
 let _:=Ń Y
 let Q:=Y ⧸ ø Y
 let π := ą (ø Y)
 let sq (y:Y) : ô Q:=⟨π y*π y,Ĥ ⟨π y,rfl⟩⟩
 have Á : closure (range sq)=⊤ := by
   let D:=closure (range sq)
   have Â : ô Q ≤ D.map (ô Q).subtype:=by
     apply (ı _).mpr
     rintro _ ⟨w,rfl⟩
     obtain ⟨y,rfl⟩:=ď (ø Y) w
     exact ⟨sq y,Ĥ ⟨y,rfl⟩,rfl⟩
   apply Ἂ
   intro z _
   obtain ⟨v,Ê,h⟩:=Â z.2
   exact (ö h : v=z) ▸ Ê
 obtain ⟨T,Ë,Ì⟩:=y6 sq Á
 let p:=ą (ô Y)
 let e:=(Fintype.equivFin T).symm
 let z (i : î (Fintype.card T)):=p (e i).val
 let R:=closure (range z)
 let H:=R.comap p
 have Ã (y:Y) (É:y∈T) : y∈H:=by
   apply Ĥ
   exact ⟨e.symm ⟨y,É⟩,by simp [z]⟩
 have Ä : p.ker=ô Y:=Ŀ _
 refine ⟨H,Ä ▸ Subgroup.ker_le_comap _ _,?_,?_⟩
 · let D:=(ô H).map H.subtype
   let L:=D.map π
   have Â : (ô Q) ≤ L:=by
     have Å : closure (sq '' (T:Ŝ Y)) ≤ L.comap (ô Q).subtype:=by
       apply (ı _).mpr
       rintro _ ⟨y,É,rfl⟩
       let w : H:=⟨y,Ã y É⟩
       exact ⟨y*y,⟨w*w,Ĥ ⟨w,rfl⟩,rfl⟩,ù π y y⟩
     rw [Ë] at Å
     exact fun x Í↦Å (Ϭ (⟨x,Í⟩:ô Q))
   have Æ:=(ŝ π (ď _)).le.trans Â
   have h:=(𝔂).mp Æ
   rwa [𝓕,Ŀ] at h
 · have Ç (i) : (z i)^2=1:=by
     rw [Ű,←show p ((e i).val*(e i).val)=z i*z i from ù ..]
     exact (ī _).mpr (Ĥ ⟨(e i).val,rfl⟩)
   have È:=(wt å z Ç
     (fun i j _↦Vj ..)).2
   rw [←Ä,𝕺,Subgroup.map_comap_eq_self_of_surjective (ᾫ _) _]
   exact È.trans ((῵ T) ▸ À ▸ Ì)
lemma XV {X Y : Type*} [ĺ X] [ĺ Y]
   [Ł ï X] [Ł ï Y] [ò X] [ò Y]
   (L : č ï X) (M : č ï Y) (f : X→ₗ[ï]Y)
   (À : M.comap f=L) : finrank ï (X ⧸ L) ≤ finrank ï (Y ⧸ M):=by
 let g:=L.mapQ M f À.ge
 have Á : g.ker=⊥ := by
   apply ᾿.mpr
   intro t
   induction t using Ἦ with
   | _ t =>
     intro Â
     apply (ύ L).mpr
     exact À.le ((ύ M).mp Â)
 exact ὺ (f:=g) (ἲ.mp Á)
def 𝓱 {G : ê} [ð G] {d : ℕ} (f : G→*ā d) :=
 ∀c : ì G,ý∈ø c.ú ↔ ΢ c∉(ĉ f).range
lemma XM {G : ê} [ð G] [ò G] {m d k : ℕ} (À : card G=2^m)
   (H : Ā G) (Á : ô G ≤ H) (hΦ : (ô H).map H.subtype=ô G)
   (f : G→*ā d) (p : H→*ā k) (Â : 𝓱 f) (Ã : 𝓱 p) :
   finrank ï (ÿ G ⧸ (ĉ f).range) ≤
     finrank ï (ÿ H ⧸ (ĉ p).range):=by
 let : ò (ÿ G):=ŭ _ (Ŋ _)
 let : ò (ÿ H):=ŭ _ (Ŋ _)
 apply XV _ _ (ĉ H.subtype)
 ext x
 induction x using Ἦ with
 | _ u =>
   let c:=ϋ u
   change ΢ (℔ c H)∈(ĉ p).range ↔
     ΢ c∈(ĉ f).range
   exact not_iff_not.mp (((Ã _).symm.trans (Zu À H Á hΦ c)).trans (Â c))
lemma jW (G : ê) [ð G] :
   card (ô (G ⧸ ø G))=(ø G).relIndex (ô G):=by
 let q:=ą (ø G)
 rw [←ŝ q (ᾫ _),←𝕺,Ŀ]
lemma Zh {G : ê} [ð G] [ò G] {k : ℕ}
   (À : (ô G).index=2^k) : ∃p : G→*ā k,õ p ∧ p.ker=ô G:=by
 let q:=ą (ô G)
 have Á:=ď (ô G)
 have sq (z : G ⧸ ô G) : z*z=1:=by
   obtain ⟨x,rfl⟩:=Á z
   rw [←ù]
   exact (ī _).mpr (Ĥ ⟨x,rfl⟩)
 obtain ⟨i⟩:=ϣ sq À
 refine ⟨i.toMonoidHom.comp q,i.surjective.comp Á,?_⟩
 rw [←𝖊,𝖂 _ i.injective,𝖉,Ŀ]
lemma Zl {G : ê} [ð G] [ò G] {m d s j : ℕ}
   (À : card G=2^m) (Á : card (ô (G ⧸ ø G))=2^s)
   (Â : card (ø G)=2^j) (f : G→*ā d) (Ã : õ f)
   (Ä : f.ker=ô G)
   (Å : ∀ {A : ê} [ð A] [ò A] {v : ℕ} (p : A→*ā v),
     õ p → p.ker=ô A → 𝓱 p) :
   Đ G+s ≤ d*(d+1)/2+(s*(s+1)+s*j):=by
 obtain ⟨H,Ò,Ó,Ô⟩:=Zs G Á
 obtain ⟨sq,Õ⟩:=wm À H Ò Ó
 have Æ : card (ô (H ⧸ ø H))=2^s:=by
   rw [jW,←𝕌 _ _ H.subtype_injective,Õ,sq,←jW,Á]
 have cardΦ : card (ô G)=2^(s+j):=by
   rw [jW] at Á
   have eq : (ø G).relIndex (ô G)*card (ø G)=card (ô G):=by
     rw [←Ķ (Subgroup.subgroupOfEquivOfLe (𝒶 G)).toEquiv]
     exact ((ø G).subgroupOf (ô G)).index_mul_card
   rw [←eq,Á,Â,û]
 have hΦH : card (ô H)=2^(s+j):=by
   rw [←ℭ H.subtype_injective,sq,cardΦ]
 have Ç : (ô H).index ≤ 2^s:=by
   have e:=𝕌 (ô H) ⊤ H.subtype_injective
   rw [sq,←ϛ,H.range_subtype,Subgroup.relIndex_top_right] at e
   exact e.ge.trans Ô
 obtain ⟨k,Ö⟩:=(((Α À).to_subgroup H).to_quotient (ô H)).exists_card_eq
 change (ô H).index=2^k at Ö
 have È:=(ã).mp (Ö ▸ Ç)
 obtain ⟨p,Ø,Ù⟩:=Zh Ö
 have É : card H=2^(k+(s+j)):=by rw [←(ô H).index_mul_card,Ö,hΦH,←û]
 have Ê:=XM À H Ò sq f p (Å f Ã Ä) (Å p Ø Ù)
 let : ò (ÿ G):=ŭ _ (Ŋ _)
 let : ò (ÿ H):=ŭ _ (Ŋ _)
 have Ë:=𝓉 ((ĉ f).range)
 have Ì:=𝓉 ((ĉ p).range)
 have Í:=𝒺 f Ã Ä Á
 have Î:=𝒺 p Ø Ù Æ
 have Ï:=Ù.le.trans (ᾎ É)
 have Ð:=(ℏ (Ὤ k) (s+j) É p Ø Ï).1
 rw [ᾖ,ℌ] at Ð
 have eq : k*(k-1)/2+k=k*(k+1)/2:=by
   have h:=῜ k
   dsimp [ę] at h
   have eq : k*(k+1)=k^2+k:=by ring
   rw [eq,←h];omega
 rw [eq] at Ð
 have Ñ:=ċ (s+j) È
 nlinarith only [Ê,Ë,Ì,Í,Î,Ð,Ñ]
lemma Vg {G : ê} [ð G] [ò G] {m d s j : ℕ}
   (À : card G=2^m) (Á : card (ô (G ⧸ ø G))=2^s)
   (Â : card (ø G)=2^j) (f : G→*ā d) (Ã : õ f)
   (Ä : f.ker=ô G) :
   Đ G+s ≤ d*(d+1)/2+(s*(s+1)+s*j) :=
 Zl À Á Â f Ã Ä (fun p Å Ä↦wx p Å Ä)
lemma Qs {G : ê} [ð G] [ò G] {m d s j : ℕ}
   (À : card G=2^m) (Á : card (ô (G ⧸ ø G))=2^s)
   (Â : card (ø G)=2^j) (f : G→*ā d) (Ã : õ f)
   (Ä : f.ker=ô G) :
   Đ G - (d*(d+1)/2-s) ≤ (2*s+1)*s+2*s*j:=by
 have h:=Vg À Á Â f Ã Ä
 have g:=𝒺 f Ã Ä Á
 have h0 : s ≤ d*(d+1)/2:=by omega
 have hl : s*(s+1)+s*j≤(2*s+1)*s+2*s*j:=by nlinarith only [Ὓ (s*s),Ὓ (s*j)]
 omega
lemma № (d : ℕ) : 2*(d*(d-1)/2)=d*(d-1):=by
 rw [὜ 2,Nat.div_two_mul_two_of_even (𝔎 d)]
lemma ßp (n q : ℕ) : q*(q-1)/2+q*n+n*(n-1)/2=(n+q)*(n+q-1)/2:=by
 cases n with
 | zero=>simp
 | succ n =>
   cases q with
   | zero=>simp
   | succ q =>
     have À:=№ (q+1)
     have Á:=№ (n+1)
     have Â:=№ (n+1+(q+1))
     have Ã : n+1+(q+1)-1=n+q+1:=by omega
     simp only [Nat.add_sub_cancel,Ã] at À Á Â ⊢
     nlinarith only [À,Á,Â]
lemma ßq (q n s : ℕ) :
   card (ξ q n s)=2^((q+s)*((n+q)*((n+q)-1)/2)):=by
 simp only [ξ,Ὲ,ś,V,Š,Ņ,᾽,Ĭ,Ĩ,
   ῐ,← û,← ŀ,← ι,ßp]
section
open CategoryTheory
variable {d s : ℕ}
def ľ (B : V d →+ V d →+ V s) : Q d s :=
 LinearMap.BilinMap.toQuadraticMap
   (((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom.comp B).toZModLinearMap 2)
def 𝕁 (g : ᾓ d s) (B : V d →+ V d →+ V s) : V d →+ V d →+ V s where
 toFun x:=g.2.toAddMonoidHom.comp ((B (g.1.symm x)).comp g.1.symm.toAddMonoidHom)
 map_zero' := by ext; simp
 map_add' _ _:=by ext; simp
def ßr (g : ᾓ d s) (B : V d →+ V d →+ V s) :
   ë B ≃* ë (𝕁 g B) where
 toFun x:=⟨g.1 x.ñ,g.2 x.ă⟩
 invFun x:=⟨g.1.symm x.ñ,g.2.symm x.ă⟩
 left_inv _:=by apply ë.ext <;> simp
 right_inv _:=by apply ë.ext <;> simp
 map_mul' x y:=by
   apply ë.ext
   · exact map_add _ _ _
   · change g.2 (x.ă+y.ă+B x.ñ y.ñ) =
       g.2 x.ă+g.2 y.ă+g.2 (B (g.1.symm (g.1 x.ñ)) (g.1.symm (g.1 y.ñ)))
     simp
lemma Xd {B C : V d →+ V d →+ V s} (h : ∀ x,B x x=C x x) :
   Ϸ B+ϸ B=Ϸ C+ϸ C:=by
 funext l
 rcases l with ⟨i,j⟩ | i
 · let k : î d:=⟨j.1,j.isLt.trans i.isLt⟩
   have À : k < i:=j.isLt
   change B (Ă i) (Ă k)+(if i=k then 0 else B (Ă k) (Ă i)) =
     C (Ă i) (Ă k)+(if i=k then 0 else C (Ă k) (Ă i))
   simp only [Ἆ (ne_of_gt À)]
   have H:=h (Ă i+Ă k)
   simp only [map_add,ℳ] at H
   rw [h (Ă i),h (Ă k)] at H
   apply 𝔫 (a:=C (Ă i) (Ă i)+C (Ă k) (Ă k))
   convert H using 1 <;> abel
 · change B (Ă i) (Ă i)+(if i=i then 0 else _) =
     C (Ă i) (Ă i)+(if i=i then 0 else _)
   simpa using h (Ă i)
def WU {B C : V d →+ V d →+ V s} (h : ∀ x,B x x=C x x) :
   ë B ≃* ë C:=by
 have À:=Xd h
 let e:=jg B
 rw [À] at e
 exact e.trans (jg C).symm
end
section
lemma ßs (d : ℕ) : Fintype.card (Ζ d)=d*(d+1)/2:=by
 rw [𝔣,𝖐]
 simp only [ϟ]
 rw [ℱ (fun i : ℕ ↦ i) d,ῲ]
 have h:=№ d
 cases d with
 | zero=>decide
 | succ n =>
   simp only [Nat.add_sub_cancel] at h ⊢
   have h' := № (n+2)
   have : n+2-1=n+1:=by omega
   rw [this,ř (n+2) (n+1)] at h'
   change (n+1)*n/2+(n+1)=(n+1)*(n+2)/2
   nlinarith only [h,h']
def ⅌ (d : ℕ) : Ζ d ≃ î (d*(d+1)/2) :=
 ὼ (ßs d)
def ὲ (d : ℕ) : P d (d*(d+1)/2):=fun l↦Ă ((⅌ d) l)
abbrev Ϩ (d : ℕ):=G (ὲ d)
variable (d : ℕ)
def ᾟ (i : î d) : Ϩ d:=⟨Ă i,0⟩
def έ : ä d →* Ϩ d:=὘ (ᾟ d)
def zw (w : Ὦ (d*(d+1)/2)) : Ϩ d:=⟨0,w.toAdd⟩
def ℗ : Ὦ (d*(d+1)/2) →* Ϩ d where
 toFun w:=zw d w
 map_one' := rfl
 map_mul' u v:=by apply ë.ext <;> simp [zw]
lemma ßt (i : î d) : ᾟ d i*ᾟ d i=℗ d (Ϣ ((⅌ d) (.inr i))):=by
 apply ë.ext
 · change Ă i+Ă i=0;exact ὧ _
 · change 0+0+Ć (ὲ d) (Ă i) (Ă i)=_
   rw [ň,ň]
   exact ἑ _ (.inr i)
lemma ßu (p : (i : î d) × î i.1) :
   ⁅ᾟ d p.1,ᾟ d ⟨p.2.val,p.2.isLt.trans p.1.isLt⟩⁆ =
     ℗ d (Ϣ ((⅌ d) (.inl p))):=by
 rw [ë.℉]
 apply ë.ext
 · rfl
 · change Ć (ὲ d) (Ă (row (.inl p))) (Ă (col (.inl p))) -
       Ć (ὲ d) (Ă (col (.inl p))) (Ă (row (.inl p)))=_
   rw [ἑ,ῑ _ _ _ (show col (.inl p) < row (.inl p) from p.2.isLt),sub_zero]
   rfl
lemma KV : õ (έ d):=by
 let H:=(έ d).range
 have À (i : î d) : ᾟ d i∈H:=⟨Ż i,𝔊⟩
 have Á (i : î (d*(d+1)/2)) : ℗ d (Ϣ i)∈H:=by
   obtain ⟨l,rfl⟩:=(⅌ d).surjective i
   rcases l with p|j
   · rw [←ßu]
     rw [ὓ]
     exact H.mul_mem (H.mul_mem (H.mul_mem (À _) (À _)) (H.inv_mem (À _))) (H.inv_mem (À _))
   · rw [←ßt]
     exact H.mul_mem (À _) (À _)
 have Â (w : Ὦ (d*(d+1)/2)) : ℗ d w∈H:=by
   obtain ⟨l,rfl⟩:=𝒳 _ w
   rw [ßg]
   exact J7 H _ Á _
 let Ã:=ë.϶ (Ć (ὲ d))
 have Ä : õ (Ã.comp (έ d)):=by
   intro v
   obtain ⟨l,rfl⟩:=𝒳 _ v
   change ἤ Ϣ l ∈ (Ã.comp (έ d)).range
   apply J7
   intro i
   exact ⟨Ż i,by change Ã (὘ (ᾟ d) (Ż i))=_; rw [𝔊];rfl⟩
 intro v
 obtain ⟨u,É⟩:=Ä (Ã v)
 let h:=v*(έ d u)⁻¹
 have Å : Ã h=1:=by
   rw [ù,map_inv,show Ã (έ d u)=Ã v from É,ἇ]
 have Æ : ℗ d (.ofAdd h.ă)=h:=ë.ext (show 0=h.ñ from Å.symm) rfl
 have Ç:=Æ ▸ Â (.ofAdd h.ă)
 have È:=H.mul_mem Ç (show έ d u∈H from ⟨u,rfl⟩)
 change v∈H
 simpa [h] using È
lemma wq : card (Ϩ d)=2^(d+d*(d+1)/2):=by
 simp [ë.ῄ,V,←û]
lemma ZM : ø (Ϩ d)=⊥ := by
 let À:=ë.϶ (Ć (ὲ d))
 have Á : ô (Ϩ d) ≤ À.ker:=by
   apply (ı _).mpr
   rintro _ ⟨v,rfl⟩
   exact ὧ _
 have Â : À.ker ≤ center (Ϩ d):=by
   rintro ⟨x,w⟩ h
   have Ã : x=0:=h
   subst x
   exact ë.wR _
 have Ä (u : À.ker) : u*u=1:=by
   obtain ⟨⟨x,w⟩,Ã⟩:=u
   have he : x=0:=Ã
   subst x
   apply ö
   apply ë.ext
   · simp
   · change w+w+Ć (ὲ d) 0 0=0
     rw [ὧ,map_zero];rfl
 apply k7 (wq d)
 · exact (𝒪.trans Á).trans Â
 · intro u
   exact ö (ó (fun z : À.ker↦z.1) (Ä ⟨u.1,Á (𝒪 u.2)⟩))
end
lemma wL {G J ι : ê} [ð G] [ð J] (v : ι → G)
   (À : closure (range v)=⊤) (π : G →* J) (hπ : õ π) :
   closure (range (π ∘ v))=⊤ := by
 rw [Β,←Ŭ,À,Ύ π hπ]
lemma jF {A ι : ê} [Ϡ A] [ò A] [Κ ι]
   (v : ι → A) (À : closure (range v)=⊤) :
   card (Ά (α := A) 2).ker ≤ 2^(Fintype.card ι):=by
 let s:=Ά (α := A) 2
 let R:=s.range
 let π := ą R
 have Á : card s.ker=card (A ⧸ R):=by
   have Â:=s.ker.index_mul_card
   rw [Ἒ] at Â
   have Ã:=R.card_mul_index
   exact 𝔇 (by exact ᾼ : 0 < card R) (Â.trans Ã.symm)
 let T:=univ.image (π ∘ v)
 have Ä : closure (T:Ŝ (A ⧸ R))=⊤ := by
   have Å : (T : Ŝ (A ⧸ R))=range (π ∘ v):=by ext x; simp [T,Function.comp_def]
   rw [Å]; exact wL v À π (ᾫ R)
 have Æ : 𝔸 (A ⧸ R) ≤ Fintype.card ι :=
   (𝔭 Ä).trans (Finset.card_image_le.trans_eq (Ϟ : (univ : į ι).card=_))
 have Ç (x : A ⧸ R) : x^2=1:=by
   obtain ⟨q,rfl⟩:=ď R x
   rw [←Ϗ]
   exact (ī _).mpr ⟨q,rfl⟩
 exact Á.le.trans ((Ᾱ (ź _) (card_dvd_exponent_pow_rank' _ Ç)).trans
   (ß Æ))
lemma xS {d : ℕ} {Y Q : ê} [ð Y] [ð Q] [ò Y] [ò Q]
   (f : Y →* Q) (À : õ f) (Á : ∀ x : f.ker,x*x=1)
   (Â : þ Y ≤ center Y) (g : ä d →* Y) (Ã : õ g) :
   card Y ≤ card Q*2^(d*(d+1)/2):=by
 let u (i : î d):=g (Ż i)
 have Ä : closure (range u)=⊤ := wL _ (𝕙 _) g Ã
 let T:=(i : î d) × î i.1
 let Å (i : T) := ⁅u i.1,u (⟨i.2.val,i.2.isLt.trans i.1.isLt⟩ : î d)⁆
 let C:=closure (range Å)
 have Æ : C ≤ center Y:=by
   apply (ı _).mpr
   rintro _ ⟨i,rfl⟩
   exact Â (ĕ (u i.1) (u (⟨i.2.val,i.2.isLt.trans i.1.isLt⟩ : î d))).2
 let : C.Normal:=⟨fun x Ö y↦by
   rw [à (Æ Ö) y,Ź]; exact Ö⟩
 let Ç : ð C:=Ἀ
 let : Ϡ C:={ Ç with
   mul_comm:=fun a b↦ö (à (Æ b.2) a) }
 let w (i : T) : C:=⟨Å i,Ĥ ⟨i,rfl⟩⟩
 have È : closure (range w)=⊤ := by
   apply 𝓓 C.subtype_injective
   rw [Ŭ,←Β,←ϛ,C.range_subtype]
   rfl
 let π := ą C
 let q := π ∘ u
 have É:=wL u Ä π (ď C)
 have Ê (i j : î d) (h : j < i) : q i*q j=q j*q i:=by
   apply ŏ.mp
   change ⁅π (u i),π (u j)⁆=1
   rw [←ŋ]
   exact (ī _).mpr (Ĥ ⟨⟨i,⟨j.1,h⟩⟩,rfl⟩)
 have Ë : IsMulCommutative (closure (range q)):=by
   apply 𝕐
   rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
   rcases Ὰ i j with h|h|h
   · exact (Ê _ _ h).symm
   · rw [h]
   · exact Ê _ _ h
 rw [É] at Ë
 let Ì : ð (Y ⧸ C):=Ἀ
 let : Ϡ (Y ⧸ C):={ Ì with
   mul_comm:=fun a b↦ó Ĝ (Ë.is_comm.comm (⟨a,trivial⟩ : (⊤ : Ā (Y ⧸ C))) ⟨b,trivial⟩) }
 let ψ := π.comp f.ker.subtype
 let Í:=Ά (α := Y ⧸ C) 2
 let Î:=Ά (α := C) 2
 have Ï : ψ.range ≤ Í.ker:=by
   rintro _ ⟨x,rfl⟩
   change (ψ x)^2=1
   rw [←Ϗ,Ű,Á,map_one]
 let Ð (x : ψ.ker) : C:=⟨x.1.val,(ī _).mp x.2⟩
 let κ (x : ψ.ker) : Î.ker:=⟨Ð x,by
   apply ö
   change x.1.val^2=1
   rw [Ű]
   exact ó Ĝ (Á x.1)⟩
 have Ñ : è κ := fun x y h↦ö (ö (ó (fun z : Î.ker↦z.1.val) h))
 have Ò:=(Ę κ Ñ).trans (jF w È)
 have Ó:=(Ę (𝔙 Ï) (ℰ Ï)).trans
   (jF q É)
 have Ô : card f.ker=card ψ.range*card ψ.ker:=by
   rw [←Ἒ,𝕮]
 have Õ : d+Fintype.card T=d*(d+1)/2:=by
   rw [𝖐]
   simp only [ϟ]
   rw [ℱ (fun i↦i),Ό,←𝕹,ῲ]
   simp only [Nat.add_sub_cancel,ř]
 calc
   _=card Q*card f.ker:=by
     rw [←f.ker.index_mul_card,Ἒ,Ῡ f À,ὕ]
   _ ≤ card Q*(2^Fintype.card (î d)*2^Fintype.card T):=ċ _ (Ô.le.trans (ġ Ó Ò))
   _=_:=by rw [←û,ϟ,Õ]
lemma kn {d : ℕ} {Y Q : ê} [ð Y] [ð Q] [ò Y] [ò Q]
   (f : Y →* Q) (À : õ f) (Á : f.ker ≤ center Y)
   (Â : ∀ x : f.ker,x*x=1) (Ã : þ Y ≤ center Y)
   (Ä : ∀ q : Q,q*q ∈ þ Q)
   (g : ä d →* Y) (Å : õ g) :
   card Y ≤ 2^(d+d*(d+1)/2):=by
 have Æ:=Ὥ f À 1
 have Ç (y : Y) : ∃ w ∈ þ Y,∃ k ∈ f.ker,y*y=w*k:=by
   obtain ⟨w,Û,Ü⟩:=(show f (y*y)∈(þ Y).map f by rw [Æ,ù]; exact Ä _)
   refine ⟨w,Û,w⁻¹*(y*y),?_,(mul_inv_cancel_left w _).symm⟩
   change f (w⁻¹*(y*y))=1
   rw [ù,map_inv,Ü,inv_mul_cancel]
 have È (y : Y) : y*y∈center Y:=by
   obtain ⟨w,Û,k,Ý,e⟩:=Ç y
   rw [e]
   exact (center Y).mul_mem (Ã Û) (Á Ý)
 have É:=Q6 Ã È
 let Z : Ā Y:={
   carrier:={v | v∈center Y ∧ v*v=1}
   one_mem' := ⟨(center Y).one_mem,one_mul _⟩
   mul_mem' := by
     rintro u v ⟨Ø,Ù⟩ ⟨Ú,Ò⟩
     refine ⟨(center Y).mul_mem Ø Ú,?_⟩
     have Ê:=(show Commute u v from (à Ú u)).mul_pow 2
     simpa only [Ű,Ù,Ò,one_mul] using Ê
   inv_mem' := by rintro u ⟨Ø,Ù⟩; exact ⟨(center Y).inv_mem Ø,by rw [←ᾈ,Ù,inv_one]⟩ }
 have Ë (y : Y) : y*y∈Z:=by
   obtain ⟨w,Û,k,Ý,e⟩:=Ç y
   have Ì : w∈Z:=⟨Ã Û,É w Û⟩
   have Í : k∈Z:=⟨Á Ý,ó Ĝ (Â ⟨k,Ý⟩)⟩
   exact e ▸ Z.mul_mem Ì Í
 let : Z.Normal:=⟨fun x Þ y↦by
   rw [à Þ.1 y,Ź]; exact Þ⟩
 let π := ą Z
 have hπ := ď Z
 have Î (q : Y ⧸ Z) : q^2=1:=by
   obtain ⟨y,rfl⟩:=hπ q
   rw [←Ϗ]
   exact (ī _).mpr (by rw [Ű]; exact Ë _)
 have Ï (q : Y ⧸ Z) : q⁻¹=q:=ᾭ (by have e:=Î q; rwa [Ű] at e)
 let Ð : ð (Y ⧸ Z):=Ἀ
 let : Ϡ (Y ⧸ Z):={ Ð with
   mul_comm:=fun a b↦by rw [←Ï (a*b),ᾈ,Ï,Ï] }
 let v (i : î d):=(π.comp g) (Ż i)
 have Ñ : closure (range v)=⊤ := by
   change closure (range ((π.comp g) ∘ Ż))=⊤
   rw [Β,←Ŭ,𝕙,
     Ύ (π.comp g) (show õ (π.comp g) from hπ.comp Å)]
 let T:=univ.image v
 have Ò : (T : Ŝ (Y ⧸ Z))=range v:=by ext x; simp [T]
 have Ó : 𝔸 (Y ⧸ Z) ≤ d:=(𝔭 (show closure (T:Ŝ (Y ⧸ Z))=⊤ by rw [Ò,Ñ])).trans
   (Finset.card_image_le.trans_eq (by simp))
 have Ô : card (Y ⧸ Z) ≤ 2^d:=(Ᾱ (ź _)
   (card_dvd_exponent_pow_rank' _ Î)).trans (ß Ó)
 have Õ (k : π.ker) : k*k=1:=by
   apply ö
   have Ö : k.1∈Z:=(ī _).mp k.2
   exact Ö.2
 exact (xS π hπ Õ Ã g Å).trans
   ((đ _ Ô).trans_eq (û _ _ _).symm)
section
variable {d : ℕ} {Q : ê} [ð Q]
variable (π : ä d →* Q)
def ņ (c : ì Q) : ä d →* c.ú :=
 ὘ (fun i↦(π (Ż i),0))
lemma wT (c : ì Q) (w : ä d) : (ņ π c w).1=π w:=by
 have À : c.İ.comp (ņ π c)=π := ἅ _ _ (fun i↦by
   exact congrArg (fun z : c.ú↦z.1) (𝔊 (β := c.ú) (f:=fun j : î d↦((π (Ż j),0) : c.ú)) (x:=i)))
 exact Ō À w
lemma jV (c : ì Q) (u v : ä d) :
   (ņ π c (u*v)).2=(ņ π c u).2+(ņ π c v).2+c.1 (π u) (π v):=by
 rw [ù]
 change _+_+c.1 (ņ π c u).1 (ņ π c v).1=_
 rw [wT,wT]
def Yd (c : ì Q) : π.ker →* Ĉ where
 toFun w := .ofAdd (ņ π c w.1).2
 map_one' := ó (fun z : c.ú↦ofAdd z.2) (ņ π c).map_one
 map_mul' u v:=by
   change (ņ π c (u.1*v.1)).2=(ņ π c u.1).2+(ņ π c v.1).2
   rw [jV,show π u.1=1 from u.2,c.Ň,œ]
def ὴ (c : ì Q) : ĩ π :=
 ⟨Yd π c,by
   intro g w
   have h : ņ π c w.1 ∈ c.İ.ker:=(wT π c w.1).trans w.2
   have À:=à (c.𝒥 h) (ņ π c g)
   change ofAdd (ņ π c (g*w.1*g⁻¹)).2=ofAdd (ņ π c w.1).2
   rw [ù,ù,map_inv,À,Ź]⟩
def ὇ (s : Q → ä d) (À : ∀x,π (s x)=x) (x y : Q) : π.ker :=
 ⟨s x*s y*(s (x*y))⁻¹,by change π _=1;rw [ù,ù,map_inv,À,À,À,ἇ]⟩
lemma Qc (s : Q → ä d) (À : ∀x,π (s x)=x) (c : ì Q) (x y : Q) :
   (ņ π c (s x)).2+(ņ π c (s y)).2+c.1 x y =
     ((ὴ π c).val (὇ π s À x y)).toAdd+(ņ π c (s (x*y))).2:=by
 have h : s x*s y=(὇ π s À x y).val*s (x*y):=by simp [὇]
 change _=(ņ π c (὇ π s À x y).val).2+(ņ π c (s (x*y))).2
 simpa only [jV,À,show π (὇ π s À x y).val=1 from (὇ π s À x y).2,
   c.Ň,œ] using (ó (fun z : ä d↦(ņ π c z).2) h)
lemma kT [ò Q] (hπ : õ π) : Đ Q ≤ ὃ π := by
 let s (x : Q) : ä d:=if x=1 then 1 else (hπ x).choose
 have À (x : Q) : π (s x)=x:=by
   grind
 let Á (x : ÿ Q):=((Ŋ ((ŕ Q).range)) x).choose
 let f (x : ÿ Q):=ὴ π (ϋ (Á x))
 have Â : è f:=by
   intro x y Æ
   let c:=ϋ (Á x)
   let h:=ϋ (Á y)
   let t (z : Q):=(ņ π c (s z)).2 - (ņ π h (s z)).2
   have Ã : t 1=0:=by simp only [t,s];exact sub_self (0:ï)
   have Ä (u v : Q) : t v+t (u*v)+t u=c.1 u v-h.1 u v:=by
     have Å:=Qc π s À c u v
     have he' : (ὴ π c).val (὇ π s À u v)=
       (ὴ π h).val (὇ π s À u v) :=
       ó (fun a : ĩ π ↦ a.1 (὇ π s À u v)) Æ
     rw [he'] at Å
     dsimp [t]
     linear_combination (norm:=(ring_nf; simp [ç])) Å-(Qc π s À h u v)
   have Ç : (ŗ (Á x) : ÿ Q)=ŗ (Á y):=by
     apply (Ἐ _).mpr
     refine ⟨⟨t,Ã⟩,?_⟩
     apply ö
     apply ö
     funext u v
     exact Ä u v
   exact ((Ŋ ((ŕ Q).range)) x).choose_spec.symm.trans
     (Ç.trans ((Ŋ ((ŕ Q).range)) y).choose_spec)
 let _:=Ř (fun a : ğ Q↦a.1.val) (fun _ _ e↦ö (ö e))
 let _:=ŭ _ (Ŋ ((ŕ Q).range))
 let _:=Ń (ÿ Q)
 let _:=Ń (Ľ (ĩ π))
 have È:=Ę (fun x↦Additive.ofMul (f x)) (Additive.ofMul.injective.comp Â)
 have É := Ἧ (K:=ï) (V:=ÿ Q)
 have Ê := Ἧ (K:=ï) (V:=Ľ (ĩ π))
 rw [←é,Ἰ] at É Ê
 rw [É,Ê] at È
 exact (ã).mp È
end
section
variable {d s m : ℕ} {Q : ê} [ð Q] [ò Q]
lemma kK (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) :
   card (Ũ π ⧸ ø (Ũ π)) ≤ 2^(d+d*(d+1)/2):=by
 have Á:=ᾙ π hπ
 rw [À,←û] at Á
 let _:=ᾬ (Á ▸ ᾄ (ź _))
 let Y:=Ũ π ⧸ ø (Ũ π)
 let p:=ą (ø (Ũ π))
 let q:=ą (ô Y)
 obtain ⟨Ä,Å⟩:=Ὶ (Ũ π)
 have Â (u : q.ker) : u*u=1:=by
   apply ö
   exact ó (fun v : ô Y↦v.1) (Å ⟨u.1,(Ŀ _).le u.2⟩)
 have Ã (u : Y ⧸ ô Y) : u*u ∈ þ (Y ⧸ ô Y):=by
   obtain ⟨w,rfl⟩:=ď (ô Y) u
   rw [←ù,show q (w*w)=1 from (ī _).mpr (Ĥ ⟨w,rfl⟩)]
   exact ℾ _
 let g:=p.comp (ą (ἂ π))
 exact kn q (ď _) ((Ŀ _).le.trans Ä) Â
   ((ᾚ Y).trans Ä) Ã g ((ď _).comp (ď _))
end
section
variable {d r m : ℕ} {Q : ê} [ð Q] [ò Q]
def 𝒻 (π : ä d →* Q) (a : ĩ π) : Ā (ä d) :=
 a.1.ker.map π.ker.subtype
instance (π : ä d →* Q) (a : ĩ π) : (𝒻 π a).Normal where
 conj_mem:=by
   rintro _ ⟨w,hw,rfl⟩ g
   exact ⟨ϧ π g w,(a.2 g w).trans hw,rfl⟩
omit [ò Q] in
lemma Ki (π : ä d →* Q) (a : ĩ π) (À : a≠1) :
   õ a.1:=by
 have h : ∃ w,a.1 w≠1:=by
   by_contra! he
   exact À (ö (ń he))
 obtain ⟨w,Á⟩:=h
 intro b
 rcases (show ∀b : Ĉ,b=1 ∨ b=ofAdd 1 by decide) b with rfl|rfl
 · exact ⟨1,a.1.map_one⟩
 · exact ⟨w,((show ∀b : Ĉ,b=1 ∨ b=ofAdd 1 by decide) _).resolve_left Á⟩
omit [ò Q] in
lemma JI (π : ä d →* Q) (hπ : õ π)
   (a : ĩ π) (À : a≠1) :
   card (ä d ⧸ 𝒻 π a)=2*card Q:=by
 rw [←𝓒,𝒻,𝕛,Ἒ,Ἒ,
   ϫ.mpr (Ki π a À),ϫ.mpr hπ,ὕ,
   ὕ]
 exact ó (·*card Q) (Ĩ 2)
end
section
variable {d m : ℕ} {Q : ê} [ð Q] [ò Q]
def Kk (π : ä d →* Q) (c : ì Q) (L : ä d →* c.ú)
   (À : c.İ.comp L=π) : ä d →* Ĉ where
 toFun u := .ofAdd ((ņ π c u).2-(L u).2)
 map_one' := by rw [map_one,map_one];exact sub_self (0 : ï)
 map_mul' u v:=by
   have ñ (w : ä d) : (L w).1=π w:=Ō À w
   change (ņ π c (u*v)).2-(L (u*v)).2=(ņ π c u).2-(L u).2+((ņ π c v).2-(L v).2)
   rw [jV,ù]
   change _-((L u).2+(L v).2+c.1 (L u).1 (L v).1)=_
   rw [ñ,ñ];abel
lemma Wi (π : ä d →* Q) (hπ : õ π) (À : card Q=2^m)
   (Á : card (Q ⧸ frattini Q)=2^d) (c : ì Q) (L : ä d →* c.ú)
   (Â : c.İ.comp L=π) (w : π.ker) : ((ὴ π c).val w).toAdd=(L w.1).2 :=
 ἷ.mp (show (ņ π c w.1).2-(L w.1).2=0 from
   jC π hπ À Á (Kk π c L Â) w.2)
def Vb (Q : ê) [ð Q] : ì Q :=
 ⟨0,fun _↦rfl,fun _↦rfl,fun _ _ _↦by simp [ĭ]⟩
def yS : Q →* (Vb Q).ú where
 toFun x:=(x,0)
 map_one' := rfl
 map_mul' x y:=Ś rfl (by change (0:ï)=0+0+0;simp)
lemma v2 (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) (Á : card (Q ⧸ frattini Q)=2^d) :
   õ (fun x : ÿ Q↦ὴ π (ſ x)):=by
 intro a
 by_cases Ë : a=1
 · subst a
   obtain ⟨x,e,Ë⟩:=wj (Vb Q)
   let L:=(e.toMonoidHom.comp yS).comp π
   have Â : (ſ x).İ.comp L=π :=
     ń (fun u↦Ë (yS (π u)))
   refine ⟨x,ö (ń (fun w ↦ ?_))⟩
   change ((ὴ π (ſ x)).val w).toAdd=0
   rw [Wi π hπ À Á _ L Â w]
   have h : L w.1=1:=by change (e.toMonoidHom.comp yS) (π w.1)=1;rw [show π w.1=1 from w.2,map_one]
   exact ó (fun z : (ſ x).ú↦z.2) h
 · let N:=𝒻 π a
   let E:=ä d ⧸ N
   let p:=ą N
   let k : E →* Q:=ώ N π (fun _ ⟨w,_,h⟩↦h ▸ w.2)
   have Ã : õ k:=fun y↦by obtain ⟨w,rfl⟩:=hπ y;exact ⟨p w,rfl⟩
   have Ä : card E=2^(m+1):=(JI π hπ a Ë).trans (by rw [À,ϊ,ř])
   have Å : card k.ker=2:=by simpa using ἢ Ι Ä À k Ã
   obtain ⟨x,e,Ì⟩:=w6 k Ã (𝒲 k.ker Å) Å
   let L:=e.toMonoidHom.comp p
   have Â : (ſ x).İ.comp L=π := ń (fun u↦Ì (p u))
   refine ⟨x,ö (ń (fun w ↦ ?_))⟩
   change ((ὴ π (ſ x)).val w).toAdd=(a.1 w).toAdd
   rw [Wi π hπ À Á _ L Â w]
   have Æ : (L w.1).2=0 ↔ (a.1 w).toAdd=0:=by
     have Ç : (L w.1).1=1:=(Ō Â w.1).trans w.2
     have È : (L w.1).2=0 ↔ L w.1=1:=⟨fun h↦Ś Ç h,fun h↦ó (fun z : (ſ x).ú↦z.2) h⟩
     rw [È,show L w.1=1 ↔ p w.1=1 from ⟨fun h↦e.injective (h.trans e.map_one.symm),fun h↦by change e (p w.1)=1;rw [h,e.map_one]⟩]
     rw [QuotientGroup.mk'_apply,ī]
     constructor
     · rintro ⟨v,Ê,h⟩
       have É : v=w:=ö h
       exact É ▸ Ê
     · exact fun h↦⟨w,h,rfl⟩
   rcases ϑ (L w.1).2 with h|h
   · exact h.trans (Æ.mp h).symm
   · exact h.trans ((ϑ (a.1 w).toAdd).resolve_left (fun z↦by have:=Æ.mpr z;rw [h] at this;exact (by decide : (1:ï)≠0) this)).symm
lemma vV (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) (Á : card (Q ⧸ frattini Q)=2^d) : Đ Q=ὃ π := by
 apply ť (kT π hπ)
 let _:=Ř (fun a : ğ Q↦a.1.val) (fun _ _ e↦ö (ö e))
 let _:=ŭ _ (Ŋ ((ŕ Q).range))
 let _:=Ń (ÿ Q)
 let _:=Ń (Ľ (ĩ π))
 have Â:=Ϛ _ (v2 π hπ À Á)
 change card (Ľ (ĩ π)) ≤ card (ÿ Q) at Â
 have Ã := Ἧ (K:=ï) (V:=ÿ Q)
 have Ä := Ἧ (K:=ï) (V:=Ľ (ĩ π))
 rw [←é,Ἰ] at Ã Ä
 rw [Ã,Ä] at Â
 exact (ã).mp Â
end
section
def 𝖆 {d : ℕ} (i : î d) : Ὦ d →* Ĉ where
 toFun w := .ofAdd (w.toAdd i)
 map_one' := rfl
 map_mul' _ _:=rfl
variable {d m : ℕ} {Q : ê} [ð Q] [ò Q]
lemma VD (π : ä d →* Q) (hπ : õ π) (À : card Q=2^m)
   (Á : card (Q ⧸ frattini Q)=2^d) :
   ∃ h : Ũ π →* Ϩ d,õ h:=by
 let F:=έ d
 let Â:=ë.϶ (Ć (ὲ d))
 have Ã (w : π.ker) : (F w.1).ñ=0:=by
   funext j
   exact jC π hπ À Á ((𝖆 j).comp (Â.comp F)) w.2
 have Ä (w : π.ker) : F w.1 ∈ center (Ϩ d):=by
   have h : (⟨0,(F w.1).ă⟩ : Ϩ d)=F w.1:=ë.ext (Ã w).symm rfl
   exact h ▸ ë.wR _
 let Å (j : î (d*(d+1)/2)) : π.ker →* Ĉ:={
   toFun w := .ofAdd ((F w.1).ă j)
   map_one' := ó (fun v : Ϩ d↦ofAdd (v.ă j)) F.map_one
   map_mul' u v:=by
     change (F (u.1*v.1)).ă j=(F u.1).ă j+(F v.1).ă j
     rw [ù,ë.Vy,Ã u,map_zero];simp }
 have Æ (j : î (d*(d+1)/2)) (g : ä d) (w : π.ker) :
     Å j (ϧ π g w)=Å j w:=by
   change ofAdd ((F (g*w.1*g⁻¹)).ă j)=_
   rw [ù,ù,map_inv,à (Ä w) (F g),Ź]
   rfl
 have Ç : ἂ π ≤ F.ker:=by
   rintro _ ⟨w,È,rfl⟩
   apply ë.ext (Ã w)
   funext j
   let a : ĩ π := ⟨Å j,Æ j⟩
   exact ó (fun v : Ċ (ἥ π)↦v.toAdd (Additive.ofMul a)) (show ἁ π w=1 from È)
 let h:=ώ _ F Ç
 refine ⟨h,fun z ↦ ?_⟩
 obtain ⟨w,rfl⟩:=KV d z
 exact ⟨ą _ w,rfl⟩
lemma Zg (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) (Á : card (Q ⧸ frattini Q)=2^d) :
   ĥ ((Ũ π ⧸ ø (Ũ π)) ≃* Ϩ d):=by
 obtain ⟨h,Æ⟩:=VD π hπ À Á
 have Â:=(ἱ _).mp
   ((ᾛ h Æ).trans (ZM d))
 let g:=ώ _ h Â
 have Ã : õ g:=fun z↦by obtain ⟨x,rfl⟩:=Æ z;exact ⟨ą _ x,rfl⟩
 have Ä:=kK π hπ À
 rw [←wq d] at Ä
 have Å:=ᾙ π hπ
 rw [À,←û] at Å
 let _:=ᾬ (Å ▸ ᾄ (ź _))
 exact ⟨ἃ g ((ύ g).2
   ⟨Ã,ť Ä (Ϛ g Ã)⟩)⟩
lemma Zr (π : ä d →* Q) (hπ : õ π)
   {s : ℕ} (À : card Q=2^(d+s)) (Á : card (Q ⧸ frattini Q)=2^d) :
   Đ Q+s=d*(d+1)/2+ἦ π := by
 obtain ⟨e⟩:=Zg π hπ À Á
 have h:=(ø (Ũ π)).card_eq_card_quotient_mul_card_subgroup
 rw [ᾙ π hπ,À,(Ķ e.toEquiv).trans (wq d),yw π hπ À,←û,←û] at h
 have h' := ᾮ (by decide : 2 ≤ 2) h
 rw [vV π hπ À Á]
 omega
end
def ἔ (d s t : ℕ):=s+t-d/2
def ϕ (d s t : ℕ) :=
 let w:=t-(d/2-1000)
 let U:=2*ἔ d s t+12
 (2*s+1)*w*(s+w)+50*U*(U+1)
lemma Ww {d s t : ℕ} (hd : 2000 ≤ d) :
   let Δ := ἔ d s t
   ϕ d s t ≤ 3*(Δ+1001)^3+50*(2*Δ+12)*(2*Δ+13):=by
 let Δ := ἔ d s t
 let w:=t-(d/2-1000)
 have À : (2*s+1)*w*(s+w) ≤ 3*(Δ+1001)^3:=by
   by_cases h : w=0
   · simp [h]
   · have Á : s+w ≤ Δ+1001:=by dsimp [w,Δ,ἔ] at *; omega
     have Â : 2*s+1 ≤ 3*(Δ+1001):=by omega
     nlinarith only [(ġ (ġ Â (show w≤Δ+1001 by omega)) Á)]
 exact ᾱ À _
section
open CategoryTheory
variable {d s : ℕ} (R : ᾞ d s)
lemma KE (i : ℕ) (x : ρ R) : Ĵ (ĝ d s) i x ≤ (2*s+1)*s+2*s*i:=by
 by_cases hi : i=x.Ŕ
 · subst i
   have À : ø x.ć ≤ x.ϵ.ker:=by
     intro u Â
     have h:=Ὧ x.ϵ x.Ĳ ⟨u,Â,rfl⟩
     rwa [R.℃] at h
   have Á:=ἢ Ι x.ė R.ė x.ϵ x.Ĳ
   rw [(ť x.ὠ À)] at Á
   simpa only [Ĵ,if_true] using Qs x.ė (J9 x R.℃ R.⅋)
     Á (Υ R.š x) (R.Ĳ.comp x.Ĳ) (ℑ R.š R.὞ x)
 · simp [Ĵ,hi]
lemma WZ (i : ℕ) (x : ρ R) : (ũ i x).card ≤ 2^(ĝ d s+Ĵ (ĝ d s) i x):=by
 by_cases hi : i=x.Ŕ
 · subst i;rw [wa];exact Y2 _ _
 · classical
   simp [ũ,hi]
lemma ßv (i : ℕ) {x y : ρ R} (À : y∈ũ i x) :
   Ĵ (ĝ d s) (i+1) y ≤ Ĵ (ĝ d s) i x+y.ϐ ∧
   (y.ᾶ=false → Ĵ (ĝ d s) (i+1) y+1 ≤ Ĵ (ĝ d s) i x) ∧
   0 < Ĵ (ĝ d s) i x:=by
 obtain ⟨Â,z,hz⟩:=ℐ.mp À
 have Á:=Wv R x z
 have h:=Yb À Á (fun a Ã↦kw R x a (Ã ▸ 𝖕 _))
 exact ⟨h.1,h.2,by simpa [Ĵ,Â] using Nat.sub_pos_of_lt Á⟩
lemma Qo : card (R.ć ⧸ frattini R.ć)=2^d:=by
 have À:=𝓽 R.š R.Ĳ
 have h:=(Ķ À.toEquiv).trans (Ὤ d)
 rwa [R.὞,←ϒ R.ė] at h
lemma J0 (π : ä d →* R.ć) (hπ : õ π) :
   Ĵ (ĝ d s) 0 (Ἠ R.ė)=ἦ π := by
 have h:=Zr π hπ R.ė (Qo R)
 have hs:=jI R.š R.Ĳ R.὞ R.℃ R.⅋ (Ἠ R.ė)
 rw [show Ĵ (ĝ d s) 0 (Ἠ R.ė)=Đ R.ć-(d*(d+1)/2-s) by simp [Ĵ,Ἠ,ĝ];rfl]
 omega
lemma ßw (π : ä d →* R.ć) (hπ : õ π)
   {t Δ : ℕ} (À : 10000 ≤ d) (Á : s ≤ d) (hΔ : 1000*Δ ≤ d+1000) (Â : 2*(s+t) ≤ d+2*Δ+1) :
   let w:=t-(d/2-1000)
   let U:=2*Δ+12
   (ο R.ć (d+s) t).ncard ≤
     (d+3)^t*2^(t*(ĝ d s+ἦ π)+(2*s+1)*w*(s+w)+50*U*(U+1)):=by
 have h:=Zv ũ (Ĵ (ĝ d s)) (fun _ _ y↦y.ϐ) (ὢ R)
   (b:=ĝ d s) À Á hΔ Â (fun i _ x↦KE R i x) (fun i _ x↦WZ R i x)
   (fun i _ x y Ã↦(ßv R i Ã).1)
   (fun i _ x y Ã↦ßm i Ã R.š R.Ĳ R.὞)
   (fun i _ x↦Y8 R i x) (fun i _ x↦ßn R x (by omega)) (fun i _ x r j↦JT R (r:=r) (j:=j) x)
   (Ἠ R.ė)
 rw [J0 R π hπ] at h
 exact (Jf R.ė t).trans h
lemma Xg (π : ä d →* R.ć) (hπ : õ π)
   (hν : ἦ π=0) (j : ℕ) : ο R.ć (d+s) (j+1)=∅ := by
 apply Set.eq_empty_iff_forall_notMem.mpr
 rintro _ ⟨G,À,⟨f,Á,Â⟩,_⟩
 exact kN π hπ R.ė hν j À f Á Â
end
section
open CategoryTheory
lemma Q5 (Q : ê) [ð Q] [ò Q] {m : ℕ} (À : card Q=2^m) (t : ℕ) :
   (ο Q m t).Finite:=by
 let v:=Ἠ À
 apply (Ί 𝒟 ũ t 0 v).finite_toSet.subset
 rintro _ ⟨G,Á,⟨f,Â,Ã⟩,rfl⟩
 exact 𝔷 t v Á f Â Ã
end
section
variable {P : ê} [ð P] [ò P]
lemma QH {m : ℕ} (À : card P=2^m) :
   ∃ e : P ⧸ frattini P ≃* (P ⧸ ø P) ⧸ frattini (P ⧸ ø P),∀ x : P,
     e (ą (frattini P) x) =
     ą (frattini (P ⧸ ø P)) (ą (ø P) x):=by
 let π := ą (ø P)
 let φ := (ą (frattini (P ⧸ ø P))).comp π
 have hπ := ď (ø P)
 obtain ⟨b,Ä⟩:=((Α À).to_quotient (ø P)).exists_card_eq
 have Á : (frattini P).map π=frattini (P ⧸ ø P):=by
   rw [ϒ À,ϒ Ä]
   exact ŝ π hπ
 have Â : π.ker ≤ frattini P:=by
   rw [Ŀ,ϒ À]
   exact 𝒶 P
 have Ã : φ.ker=frattini P:=by
   rw [←𝖊,Ŀ,←Á,𝔆 Â]
 let e:=(𝓊 Ã.symm).trans
   (𝓽 φ ((ď _).comp hπ))
 exact ⟨e,fun _↦rfl⟩
lemma kA {m d s : ℕ} (À : card P=2^m)
   (Á : (frattini P).index=2^d) (Â : card (frattini (P ⧸ ø P))=2^s) :
   ∃ B : V d →+ V d →+ V s,
     ĥ (ë B ≃* (P ⧸ ø P)):=by
 obtain ⟨b,Æ⟩:=((Α À).to_quotient (ø P)).exists_card_eq
 have Ã:=Ὶ P
 dsimp at Ã
 rw [←ϒ Æ] at Ã
 obtain ⟨e,_⟩:=QH À
 obtain ⟨w⟩:=ϣ Ã.2 Â
 have Ä : card ((P ⧸ ø P) ⧸ frattini (P ⧸ ø P))=2^d :=
   (Ķ e.toEquiv).symm.trans Á
 have Å (x : (P ⧸ ø P) ⧸ frattini (P ⧸ ø P)) : x*x=1:=by
   obtain ⟨y,rfl⟩:=ď (frattini (P ⧸ ø P)) x
   rw [←ù]
   apply (ī _).mpr
   rw [ϒ Æ]
   exact Ĥ ⟨y,rfl⟩
 obtain ⟨Ç⟩:=ϣ Å Ä
 let S:=Kp (frattini (P ⧸ ø P)) Ã.1 w Ç
 obtain ⟨σ,B,hσ,È⟩:=S.jm
 exact ⟨B,⟨S.Wy σ B hσ È⟩⟩
end
section
open CategoryTheory
abbrev Ĺ (n : ℕ):=y5 n
instance (n : ℕ) : ò (Ĺ n):=(vN n).to_subtype
def Ė {n : ℕ} (c : Ĺ n) : ĵ:=c.2.choose
lemma Ὀ {n : ℕ} (c : Ĺ n) : card (Ė c)=n:=c.2.choose_spec.1
end
def Ū (m d : ℕ) : Prop :=
 1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d
def ό {m : ℕ} (c : Ĺ (2^m)) :=
 Nat.log 2 (frattini (Ė c)).index
def Η (m d s : ℕ):={c : Ĺ (2^m) //
 (frattini (Ė c)).index=2^d ∧
 card (frattini (Ė c ⧸ ø (Ė c)))=2^s}
instance (m d s : ℕ) : Κ (Η m d s):=by
 unfold Η
 exact Ń _
section
variable {G : Type*} [ð G] {q n s : ℕ}
def Ŏ (i : î q) : î (n+q):=Fin.natAdd n i
def ţ (i : î n) : î (n+q):=Fin.castAdd q i
end
def Č {d t : ℕ} (M : Ĕ (î d) (î t) K) (x : V d) (w : V t) : K :=
 x ⬝ᵥ M.mulVec w
def zz {d t : ℕ} (M : Ĕ (î d) (î t) K) (F : Q d t) : Prop :=
 ∀ x y z : V d,Č M x (polar F y z) =
   Č M y (polar F x z) - Č M z (polar F x y)
lemma ℘ {d t : ℕ} (M : Ĕ (î d) (î t) K) (i : î d) (w : V t) :
   Č M (Ġ i) w=M.mulVec w i:=by
 simp [Č,Ġ,dotProduct,ἆ]
def ϖ {q s : ℕ} (v : Ŵ (î (q+s))) (w : V (q+s)) : ś q s :=
 (fun i↦w (v (ᾷ (.inl i))),fun j↦w (v (ᾷ (.inr j))))
def Ὁ {q s : ℕ} (v : Ŵ (î (q+s))) : ś q s →ₗ[K] V (q+s) where
 toFun p:=fun j↦Sum.elim p.1 p.2 (finSumFinEquiv.symm (v.symm j))
 map_add' x y:=by funext j; simp only [⅃]; cases finSumFinEquiv.symm (v.symm j) <;> rfl
 map_smul' c x:=by funext j; simp only [𝔰]; cases finSumFinEquiv.symm (v.symm j) <;> rfl
lemma 𝒼 {q s : ℕ} (v : Ŵ (î (q+s))) (w : V (q+s)) :
   Ὁ v (ϖ v w)=w:=by
 funext j
 have À (z : î q ⊕ î s) :
     Sum.elim (ϖ v w).1 (ϖ v w).2 z=w (v (ᾷ z)):=by
   cases z <;> rfl
 change Sum.elim _ _ _=w j
 rw [À]
 simp
lemma ßx {q s : ℕ} (v : Ŵ (î (q+s))) : è (ϖ v) :=
 fun _ _ h↦(𝒼 v _).symm.trans ((ó (Ὁ v) h).trans (𝒼 v _))
def Y1 {n k : ℕ} (r : î k → î n) : V n →ₗ[K] V k where
 toFun x:=x ∘ r
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def ᾠ {n q s : ℕ} (M : Ĕ (î (n+q)) (î (q+s)) K)
   (u : Ŵ (î (n+q))) (v : Ŵ (î (q+s))) : ś q s →+ V q :=
 ((Y1 (u ∘ Ŏ)).comp (M.mulVecLin.comp (Ὁ v))).toAddMonoidHom
def ῝ {n q s : ℕ} (M : Ĕ (î (n+q)) (î (q+s)) K)
   (u : Ŵ (î (n+q))) (v : Ŵ (î (q+s))) (i : î n) : ś q s →+ K :=
 ((LinearMap.proj (u (ţ i))).comp (M.mulVecLin.comp (Ὁ v))).toAddMonoidHom
lemma YJ {n q s : ℕ} (M : Ĕ (î (n+q)) (î (q+s)) K)
   (u : Ŵ (î (n+q))) (v : Ŵ (î (q+s))) (w : V (q+s)) (i : î q) :
   ᾠ M u v (ϖ v w) i=Č M (Ġ (u (Ŏ i))) w:=by
 rw [℘]
 change M.mulVec (Ὁ v (ϖ v w)) _=_
 rw [𝒼]
 rfl
lemma QO {n q s : ℕ} (M : Ĕ (î (n+q)) (î (q+s)) K)
   (u : Ŵ (î (n+q))) (v : Ŵ (î (q+s))) (w : V (q+s)) (i : î n) :
   ῝ M u v i (ϖ v w)=Č M (Ġ (u (ţ i))) w:=by
 rw [℘]
 change M.mulVec (Ὁ v (ϖ v w)) _=_
 rw [𝒼]
lemma ßy {n q s : ℕ} (M : Ĕ (î (n+q)) (î (q+s)) K)
   (u : Ŵ (î (n+q))) (v : Ŵ (î (q+s))) (x : V q) :
   ᾠ M u v (x,0)=(M.submatrix (u ∘ Ŏ) (fun i : î q↦v (ᾷ (.inl i)))).mulVec x:=by
 funext i
 change ∑ j,M (u (Ŏ i)) j*Ὁ v (x,0) j=_
 let f (j : î (q+s)):=M (u (Ŏ i)) j*Ὁ v (x,0) j
 change ∑ j,f j=_
 rw [← Equiv.sum_comp v f,← Equiv.sum_comp ᾷ (fun j↦f (v j)),Fintype.sum_sum_type]
 simp [f,Ὁ,Matrix.mulVec,dotProduct,Matrix.submatrix]
lemma Xi {n q s : ℕ} (M : Ĕ (î (n+q)) (î (q+s)) K) (h : q ≤ M.rank) :
   ∃ u : Ŵ (î (n+q)),∃ v : Ŵ (î (q+s)),
     è (fun x : V q↦ᾠ M u v (x,0)):=by
 obtain ⟨Ä,Å,Æ⟩:=XD M h
 let À (i : î q) : î (q+s):=ᾷ (.inl i)
 have Á : è (@Ŏ q n):=by
   intro i j h
   exact ´ (Nat.add_left_cancel (show n+i.1=n+j.1 from ó Fin.val h))
 obtain ⟨u,Ç⟩:=𝕑 (@Ŏ q n) Ä Á Ä.injective
 obtain ⟨v,È⟩:=𝕑 À Å
   (finSumFinEquiv.injective.comp Sum.inl_injective) Å.injective
 have Â : u ∘ Ŏ=Ä:=funext Ç
 have Ã : (fun i : î q↦v (ᾷ (.inl i)))=Å:=funext È
 refine ⟨u,v,fun x y e ↦ ?_⟩
 simp only [ßy,Â,Ã] at e
 exact Matrix.mulVec_injective_iff_isUnit.mpr Æ e
def Ἢ {q n t : ℕ} (u : Ŵ (î (n+q))) (F : Q (n+q) t) (i j : î (n+q)) :=
 polar F (Ġ (u i)) (Ġ (u j))
def 𝒽 {q n s t : ℕ} (u : Ŵ (î (n+q))) (f : V t → ś q s)
   (F : Q (n+q) t) : ξ q n s :=
 (Sum.elim
   (fun z↦f (Ἢ (q:=q) (n:=n) u F (Ŏ z.1) (Ŏ (low z))))
   (fun z↦f (Ἢ (q:=q) (n:=n) u F (Ŏ z.1) (ţ z.2))),
   fun z↦f (Ἢ (q:=q) (n:=n) u F (ţ z.1) (ţ (low z))))
lemma Zb {X : ê} {k : ℕ} {f g : î k → î k → X}
   (À : ∀ i j,f i j=f j i) (Á : ∀ i j,g i j=g j i) (Â : ∀ i,f i i=g i i)
   (Ã : ∀ a : ἣ k,f a.1 (low a)=g a.1 (low a)) :
   ∀ i j,f i j=g i j:=by
 have Ä (i j : î k) (h : j < i) : f i j=g i j:=Ã ⟨i,⟨j.1,h⟩⟩
 intro i j
 rcases Ὰ i j with h | rfl | h
 · exact (À i j).trans ((Ä j i h).trans (Á j i))
 · exact Â i
 · exact Ä i j h
set_option maxHeartbeats 1400000 in
lemma Qg {q n s t : ℕ} (u : Ŵ (î (n+q))) (f : V t → ś q s)
   (À : è f) {F G : Q (n+q) t} (⅏ : ∀ i,F (Ġ i)=G (Ġ i))
   (h : 𝒽 (q:=q) (n:=n) (s:=s) u f F=𝒽 (q:=q) (n:=n) (s:=s) u f G) : F=G:=by
 let P:=Ἢ (q:=q) (n:=n) u F
 let T:=Ἢ (q:=q) (n:=n) u G
 have Á (i j) : P i j=P j i:=Ⅎ F _ _
 have Â (i j) : T i j=T j i:=Ⅎ G _ _
 have Ã (i) : P i i=T i i:=by simp only [P,T,Ἢ,𝕬,⅏]
 have Ä (ij : ἣ q) : P (Ŏ ij.1) (Ŏ (low ij))=T (Ŏ ij.1) (Ŏ (low ij)) :=
   À (ó (fun z : ξ q n s↦z.1 (.inl ij)) h)
 have Å (ij : ἣ n) : P (ţ ij.1) (ţ (low ij))=T (ţ ij.1) (ţ (low ij)) :=
   À (ó (fun z : ξ q n s↦z.2 ij) h)
 have Ὴ (i : î q) (j : î n) : P (Ŏ i) (ţ j)=T (Ŏ i) (ţ j) :=
   À (ó (fun z : ξ q n s↦z.1 (.inr (i,j))) h)
 have Æ (i j : î q) : P (Ŏ i) (Ŏ j)=T (Ŏ i) (Ŏ j) :=
   Zb (f:=fun i j↦P (Ŏ i) (Ŏ j)) (g:=fun i j↦T (Ŏ i) (Ŏ j))
     (fun _ _↦Á _ _) (fun _ _↦Â _ _) (fun _↦Ã _) Ä i j
 have Ç (i j : î n) : P (ţ i) (ţ j)=T (ţ i) (ţ j) :=
   Zb (f:=fun i j↦P (ţ i) (ţ j)) (g:=fun i j↦T (ţ i) (ţ j))
     (fun _ _↦Á _ _) (fun _ _↦Â _ _) (fun _↦Ã _) Å i j
 have È (i j : î (n+q)) : P i j=T i j:=by
   induction i using 𝔲 with
   | left i =>
     induction j using 𝔲 with
     | left j=>exact Ç i j
     | right j=>exact (Á _ _).trans ((Ὴ j i).trans (Â _ _))
   | right i =>
     induction j using 𝔲 with
     | left j=>exact Ὴ i j
     | right j=>exact Æ i j
 apply xm
 funext z
 rcases z with i | z
 · exact ⅏ i
 · change polar F (Ġ z.1) (Ġ (low z))=polar G (Ġ z.1) (Ġ (low z))
   obtain ⟨i,É⟩:=u.surjective z.1
   obtain ⟨j,Ê⟩:=u.surjective (low z)
   simpa only [P,T,Ἢ,É,Ê] using È i j
lemma VJ {q n s : ℕ} (M : Ĕ (î (n+q)) (î (q+s)) K)
   (u : Ŵ (î (n+q))) (v : Ŵ (î (q+s))) (F : Q (n+q) (q+s))
   (h : zz M F) : Ὑ (ᾠ M u v) (῝ M u v)
     (𝒽 (q:=q) (n:=n) (s:=s) u (ϖ v) F):=by
 intro À c
 change ᾠ M u v (ϖ v (Ἢ (q:=q) u F (ţ À.1) (ţ (low À)))) c =
   ῝ M u v À.1 (ϖ v (Ἢ (q:=q) u F (Ŏ c) (ţ (low À)))) -
   ῝ M u v (low À) (ϖ v (Ἢ (q:=q) u F (Ŏ c) (ţ À.1)))
 rw [YJ,QO,QO]
 exact h _ _ _
lemma W5 {q n s : ℕ} (M : Ĕ (î (n+q)) (î (q+s)) K) (À : q ≤ M.rank) :
   card {F : Q (n+q) (q+s) // zz M F}*2^(q*(n*(n-1)/2)) ≤
     2^((q+s)*ę (n+q)):=by
 obtain ⟨u,v,Â⟩:=Xi M À
 let D:=î (n+q) → V (q+s)
 let C:={z : ξ q n s // Ὑ (ᾠ M u v) (῝ M u v) z}
 let f (x : {F : Q (n+q) (q+s) // zz M F}) : D × C :=
   (fun i↦x.1 (Ġ i),⟨𝒽 (q:=q) (n:=n) (s:=s) u (ϖ v) x.1,
     VJ M u v x.1 x.2⟩)
 have Á : è f:=by
   intro x y e
   apply ö
   apply Qg u (ϖ v) (ßx v)
   · exact Ą (ó Prod.fst e)
   · exact ó (fun z : D × C↦z.2.val) e
 calc
   _ ≤ card (D × C)*2^(q*(n*(n-1)/2)):=đ _ (Ę f Á)
   _=card D*(card C*2^(q*(n*(n-1)/2))):=by rw [Š,ἶ]
   _ ≤ card D*card (ξ q n s):=ċ _ (Xb (ᾠ M u v) (῝ M u v) Â)
   _=_:=by
     simp only [D,V,Ņ,Ĭ,Ĩ,ßq,
       ←ŀ,← û,ę,ι]
lemma Xt {d t q : ℕ} (M : Ĕ (î d) (î t) K) (À : q ≤ M.rank) :
   card {F : Q d t // zz M F}*2^(q*((d-q)*(d-q-1)/2)) ≤ 2^(t*ę d):=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le' (À.trans M.rank_le_height)
 obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le (À.trans M.rank_le_width)
 simpa using W5 M À
abbrev ῞ (d t : ℕ):=Ĕ (î d) (î t) K
section
open MulAction
lemma Xo (d s r : ℕ) :
   card {F : Q d s // ∃ M : ῞ d s,M.rank=r ∧ zz M F} *
      2^(r*((d-r)*(d-r-1)/2)) ≤ 2^(s*ę d+r*(d+s)):=by
 let : ò (Q d s):=Ř _ (@xm d s)
 let E:={M : ῞ d s // M.rank=r}
 let:=Ń E
 let P (a:E):={F : Q d s // zz a.1 F}
 let T:={F : Q d s // ∃ M : ῞ d s,M.rank=r ∧ zz M F}
 let f (x:T) : (a:E) × P a:=⟨⟨x.2.choose,x.2.choose_spec.1⟩,⟨x.1,x.2.choose_spec.2⟩⟩
 have À:=(Ę
   (fun e : E↦(⟨e.1,e.2.le⟩:{M : ῞ d s // M.rank ≤ r}))
   (fun _ _ h↦ö (ó (fun z : {M : ῞ d s // M.rank ≤ r}↦z.1) h))).trans (vL d s r)
 have h:=đ (2^(r*((d-r)*(d-r-1)/2))) (Ę f (fun _ _ e↦ö (ó (fun t : (a:E) × P a↦t.2.val) e)))
 rw [ϭ,𝓥] at h
 have Á (a:E) : card (P a)*2^(r*((d-r)*(d-r-1)/2)) ≤ 2^(s*ę d):=Xt a.1 a.2.ge
 apply (h.trans (ϝ (fun a _↦Á a))).trans
 rw [ὖ,Ϟ,←é,἞,û,ř (2^(s*ę d))]
 exact đ _ À
end
def ℛ {d t : ℕ} (M : Ĕ (î d) (î t) K)
   (a : L d) (b : L t) :=
 (LinearMap.toMatrix' a.symm.toLinearMap)ᵀ * (M*LinearMap.toMatrix' b.symm.toLinearMap)
lemma QD {d t : ℕ} (M : Ĕ (î d) (î t) K) (a : L d) (b : L t)
   (x : V d) (w : V t) :
   Č (ℛ M a b) x w=Č M (a.symm x) (b.symm w):=by
 simp only [Č,ℛ,←Matrix.mulVec_mulVec]
 rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,𝓐,𝓐]
 rfl
lemma KJ {d t : ℕ} (a : L d) (b : L t) (F : Q d t) (x y : V d) :
   polar ((a,b) • F) x y=b (polar F (a.symm x) (a.symm y)):=by
 change b (F (a.symm (x+y))) - b (F (a.symm x)) - b (F (a.symm y))=_
 simp only [polar,map_add,map_sub]
lemma zz.change {d t : ℕ} {M : Ĕ (î d) (î t) K} {F : Q d t}
   (h : zz M F) (a : L d) (b : L t) :
   zz (ℛ M a b) ((a,b) • F):=by
 intro x y z
 simp only [KJ,QD,b.symm_apply_apply]
 exact h _ _ _
section
variable {d t : ℕ}
lemma 𝕂 {k : ℕ} (f g : V k → K) (À : f 0=g 0)
   (Á : ∀u v,f (u+v)=f u+f v) (Â : ∀u v,g (u+v)=g u+g v)
   (Ã : ∀i,f (Ġ i)=g (Ġ i)) (x : V k) : f x=g x:=by
 induction x using 𝓜 with
 | zero=>exact À
 | add u v hu hv=>rw [Á,Â,hu,hv]
 | single i b =>
   rcases (show ∀ b : K,b=0 ∨ b=1 by decide) b with rfl|rfl
   · simpa only [Pi.single_zero] using À
   · exact Ã i
def wP (b : Ċ (V t) →* (Ċ (V d) →* Ĉ)) :
 Ĕ (î d) (î t) K:=fun i j↦(b (.ofAdd (Ġ j)) (.ofAdd (Ġ i))).toAdd
lemma Qz (b : Ċ (V t) →* (Ċ (V d) →* Ĉ)) (x : V d) (w : V t) :
   Č (wP b) x w=(b (.ofAdd w) (.ofAdd x)).toAdd:=by
 let M:=wP b
 apply 𝕂 (fun x↦Č M x w) (fun x↦(b (.ofAdd w) (.ofAdd x)).toAdd) _ _ _ _ x
 · simp [Č]
 · intro u v
   exact add_dotProduct u v _
 · intro u v
   exact ó toAdd ((b (.ofAdd w)).map_mul (.ofAdd u) (.ofAdd v))
 · intro i
   apply 𝕂 (fun w↦Č M (Ġ i) w) (fun w↦(b (.ofAdd w) (.ofAdd (Ġ i))).toAdd) _ _ _ _ w
   · simp [Č]
   · intro u v
     simp only [℘,Matrix.mulVec_add,⅃]
   · intro u v
     exact ó (fun h : Ċ (V d) →* Ĉ↦(h (.ofAdd (Ġ i))).toAdd)
       (b.map_mul (.ofAdd u) (.ofAdd v))
   · intro j
     rw [℘]
     change (∑ k,M i k*(Pi.single j 1 : V t) k)=M i j
     simp [ἆ]
def Ş (F : Q d t) : č K (V t) :=
 span K (range (fun p : V d × V d↦polar F p.1 p.2))
end
section
variable {d t : ℕ} (B : V d →+ V d →+ V t)
def ϗ (w : V t) : ë B:=⟨0,w⟩
def ℜ (x : V d) : ë B:=⟨x,0⟩
lemma Wl (w v : V t) : ϗ B (w+v)=ϗ B w*ϗ B v:=by
 apply ë.ext <;> simp [ϗ]
def ßz (H : Ā (ë B)) : č K (V t) where
 carrier:={w | ϗ B w ∈ H}
 zero_mem' := H.one_mem
 add_mem' hu hv:=by rw [Set.mem_ofPred_eq,Wl];exact H.mul_mem hu hv
 smul_mem' k w hw:=by
   rcases (show ∀ z : K,z=0 ∨ z=1 by decide) k with rfl|rfl
   · rw [ϡ];exact H.one_mem
   · rwa [one_smul]
lemma K0 (x y : V d) :
   ⁅ℜ B x,ℜ B y⁆ = ϗ B (polar (ľ B) x y):=by
 rw [ë.℉]
 apply ë.ext
 · rfl
 · change B x y - B y x=B (x+y) (x+y) - B x x - B y y
   simp only [map_add,ℳ]
   have h (w : V t) : -w=w:=by funext i; exact (show ∀b : K,-b=b by decide) (w i)
   rw [sub_eq_add_neg,h]
   abel
lemma Vs : õ (ë.϶ B) :=
 fun x↦⟨ℜ B x.toAdd,rfl⟩
end
def ή {d t : ℕ} (F : Q d t) : č K (Ĕ (î d) (î t) K) where
 carrier:={M | zz M F}
 zero_mem' := by intro x y z; simp [Č]
 add_mem' := by
   intro M N Á Â x y z
   have À (x : V d) (w : V t) : Č (M+N) x w=Č M x w+Č N x w:=by
     simp only [Č,𝓝,𝓦]
   rw [À,À,À,Á x y z,Â x y z]
   abel
 smul_mem' := by
   intro a M Á
   rcases (show ∀b:K,b=0 ∨ b=1 by decide) a with rfl|rfl
   · rw [ϡ]; intro x y z; simp [Č]
   · rwa [one_smul]
section
variable {d s : ℕ}
def Ŗ (F : Q d s) : ℕ :=univ.sup (fun M : ή F↦M.val.rank)
lemma zz.XF {M : Ĕ (î d) (î s) K} {F : Q d s} (h : zz M F) :
   M.rank ≤ Ŗ F:=by
 let x : ή F:=⟨M,h⟩
 let f (N : ή F):=N.val.rank
 have À:=Finset.le_sup (s:=univ) (b:=x) (f:=f) (ᾃ x)
 exact À
lemma yA (F : Q d s) :
   ∃M : Ĕ (î d) (î s) K,zz M F ∧ M.rank=Ŗ F:=by
 obtain ⟨M,_,h⟩:=Finset.exists_mem_eq_sup univ (𝓖 (α:=ή F))
   (fun M : ή F↦M.val.rank)
 exact ⟨M.val,M.property,h.symm⟩
lemma wn (M : Ĕ (î d) (î s) K) (a : L d) (b : L s) :
   (ℛ M a b).rank=M.rank:=by
 have ĸ {k : ℕ} (e : L k) : IsUnit (LinearMap.toMatrix' e.toLinearMap).det :=
   (Matrix.isUnit_iff_isUnit_det _).mp (LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr e.bijective))
 have À:=ĸ a.symm
 rw [←Matrix.det_transpose] at À
 rw [ℛ,Matrix.rank_mul_eq_right_of_isUnit_det _ _ À,Matrix.rank_mul_eq_left_of_isUnit_det _ _ (ĸ b.symm)]
lemma KM (g : ᾓ d s) (F : Q d s) : Ŗ (g•F)=Ŗ F:=by
 have À (v : ᾓ d s) (G : Q d s) : Ŗ G ≤ Ŗ (v•G):=by
   obtain ⟨M,Á,Â⟩:=yA G
   rw [←Â,←wn M v.1 v.2]
   exact (Á.change v.1 v.2).XF
 exact ť (by simpa using À g⁻¹ (g•F)) (À g F)
end
section
open CategoryTheory
abbrev 𝕃 (d s : ℕ):=V d →+ V d →+ V s
structure Wd {m d s : ℕ} (x : Η m d s) where
 Ě : ᾞ d s
 Ć : 𝕃 d s
 Ὗ : ë Ć ≃* Ě.ć
 Y3 : Ė x.1 →* Ě.ć
 Ĳ : õ Y3
 ὠ : Y3.ker ≤ ø (Ė x.1)
lemma XZ {m d s : ℕ} (x : Η m d s) : ĥ (Wd x):=by
 let P:=Ė x.1
 let K:=ø P
 let Y:=P ⧸ K
 let p:=ą K
 have À:=ď K
 obtain ⟨B,⟨e⟩⟩:=kA (Ὀ x.1) x.2.1 x.2.2
 have Á : card Y=2^(d+s):=by
   rw [←Ķ e.toEquiv,ë.ῄ,û,Ņ,Ĭ,
     Ņ,Ĭ,Ĩ]
 have Â : card (ô Y)=2^s:=by
   rw [←ϒ Á]
   exact x.2.2
 have Ã : card (Y ⧸ ô Y)=2^d:=by
   have h:=(ô Y).card_eq_card_quotient_mul_card_subgroup
   rw [Á,Â,û] at h
   exact 𝕚 (ź _) h.symm
 have Ä (z : Y ⧸ ô Y) : z*z=1:=by
   obtain ⟨y,rfl⟩:=ď (ô Y) z
   rw [←ù]
   exact (ī _).mpr (Ĥ ⟨y,rfl⟩)
 obtain ⟨j⟩:=ϣ Ä Ã
 let f:=j.toMonoidHom.comp (ą (ô Y))
 have ker : f.ker=ô Y:=by
   rw [←Ŀ (ô Y)]
   ext y
   exact j.map_eq_one_iff
 have Å : ø Y=⊥ :=
   (ᾛ p À).symm.trans ((ἱ _).mpr (Ŀ K).ge)
 let R : ᾞ d s:=⟨Ϯ Y,Á,f,j.surjective.comp (ď (ô Y)),ker,Å,Â⟩
 exact ⟨⟨R,B,e,p,À,(Ŀ K).le⟩⟩
def Ϙ {m d s : ℕ} (x : Η m d s) : Wd x :=
 (XZ x).some
def Χ {m d s : ℕ} (x : Η m d s) : ῖ d s :=
 Quotient.mk'' (ľ (Ϙ x).Ć)
lemma YR {d s : ℕ} (B C : 𝕃 d s)
   (h : (Quotient.mk'' (ľ B) : ῖ d s)=Quotient.mk'' (ľ C)) :
   ĥ (ë B ≃* ë C):=by
 obtain ⟨g,À⟩:=𝕨.mp (ℿ h)
 have eq (v : V d) : 𝕁 g C v v=B v v:=ó (fun q : Q d s↦q v) À
 exact ⟨((ßr g C).trans (WU eq)).symm⟩
lemma kG {m d s : ℕ} (x : Η m d s) :
   Ŗ (Χ x).out=Ŗ (ľ (Ϙ x).Ć):=by
 have h : (Quotient.mk'' (Χ x).out : ῖ d s)=Quotient.mk'' (ľ (Ϙ x).Ć) :=
   𝔦 (Χ x)
 obtain ⟨g,À⟩:=𝕨.mp (ℿ h)
 rw [←À,KM]
lemma QI {m d s t : ℕ} (À : d+s+t=m) (x y : Η m d s)
   (h : Χ y=Χ x) :
   y.1.val ∈ ο (Ϙ x).Ě.ć (d+s) t:=by
 obtain ⟨j⟩:=YR _ _ h
 let a:=(Ϙ y).Ὗ.symm.trans (j.trans (Ϙ x).Ὗ)
 let f:=a.toMonoidHom.comp (Ϙ y).Y3
 have ὠ : f.ker ≤ ø (Ė y.1):=by
   intro z Á
   exact (Ϙ y).ὠ (a.map_eq_one_iff.mp Á)
 exact ⟨Ė y.1,À ▸ Ὀ y.1,⟨f,a.surjective.comp (Ϙ y).Ĳ,ὠ⟩,y.1.2.choose_spec.2⟩
lemma XN {m d s t : ℕ} (À : d+s+t=m) (x : Η m d s) :
   (univ.filter (fun y : Η m d s↦Χ y=Χ x)).card ≤
      (ο (Ϙ x).Ě.ć (d+s) t).ncard:=by
 let T:=univ.filter (fun y : Η m d s↦Χ y=Χ x)
 let U:=ο (Ϙ x).Ě.ć (d+s) t
 let:=(Q5 _ (Ϙ x).Ě.ė t).fintype
 let f : ↑T → U:=fun y↦⟨y.1.val.1,QI À x y.1 (Ω.mp y.2).2⟩
 have Á : è f:=by
   intro a b eq
   apply ö
   apply ö
   apply ö
   exact ó (fun z : U↦z.1) eq
 have:=Ę f Á
 rwa [὾,é,῵] at this
end
section
open Polynomial
open scoped Polynomial
variable {E : ê} [Field E] [Algebra K E] [CharP E 2]
def ᾡ {n : ℕ} (c : î n→E) : E[X] :=
 ∑i : î n,monomial (2^i.1) (c i)
omit [Algebra K E] [CharP E 2] in
lemma VH {n : ℕ} (c : î n→E) (i : î n) : (ᾡ c).coeff (2^i.1)=c i:=by
 simp only [ᾡ,finsetSum_coeff,coeff_monomial]
 rw [𝔐 i]
 · simp
 · intro j À
   exact Ἆ (fun eq↦À (´ ((ᾮ æ) eq)))
omit [Algebra K E] [CharP E 2] in
lemma XU {n : ℕ} (c : î n→E) : (ᾡ c).natDegree ≤ 2^(n-1):=by
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact (natDegree_monomial_le _).trans (ß (by omega))
def ᾢ {n : ℕ} : (î n→E) →ₗ[K] E →ₗ[K] E where
 toFun c:=(show E→+E from {
   toFun:=fun x↦∑i,(c i)*(iterateFrobenius E 2 i.1 x)
   map_zero' := by simp
   map_add' := by intro x y;simp [Ἅ,Ϫ] }).toZModLinearMap 2
 map_add' c w:=by ext x;change (∑i,(c i+w i)*_)=_;simp [add_mul,Ϫ]
 map_smul' k c:=by
   rcases (show ∀x:K,x=0 ∨ x=1 by decide) k with rfl|rfl
   · simp only [map_zero,ϡ];ext x;change (∑i,(0 : î n→E) i*_)=(0 : E);simp
   · simp
lemma Jt {n : ℕ} (c : î n→E) (x : E) :
   ᾢ c x=(ᾡ c).eval x:=by
 simp only [ᾡ,eval_finsetSum,eval_monomial]
 rfl
lemma Kj {U : ê} [ĺ U] [Ł K U] [ò U] {n : ℕ}
   (f : U→ₗ[K] E) (À : è f) (c : î n→E) (Á : c≠0) :
   finrank K (((ᾢ c).comp f).ker) ≤ n-1:=by
 have Â : ᾡ c≠0:=fun eq↦Á (funext fun i↦
   (VH c i).symm.trans (by rw [eq,coeff_zero];rfl))
 let h:=(ᾢ c).comp f
 let roots:=(ᾡ c).roots.toFinset
 let g (x : h.ker) : roots:=⟨f x.1,by
   rw [Multiset.mem_toFinset,Polynomial.mem_roots Â]
   exact (Jt c (f x.1)).symm.trans x.2⟩
 have Ã:=Ę g (fun x y Ä↦ö (À (ó Ĝ Ä)))
 rw [υ (K:=K),Ĩ,𝓑] at Ã
 exact (ã).mp
   (Ã.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (XU c))))
end
lemma JB {U W : ê} [ĺ U] [Ł K U] [ò U]
   [ĺ W] [Ł K W] [ò W] (S : č K (U→ₗ[K] W)) (R : ℕ)
   (À : finrank K U ≤ finrank K W) (Á : ∀f:S,finrank K (LinearMap.range f.1) ≤ R) :
   finrank K S ≤ finrank K W*R:=by
 let b:=finrank K U
 let a:=finrank K W
 have Â : finrank K (U→ₗ[K] W)=b*a:=𝕧 _ _ _ _
 by_cases large : b ≤ R
 · exact (ᾲ S).trans (Â.le.trans (by change b*a ≤ a*R;simpa [ř] using ἳ a large))
 have Ã : a≠0:=by change b ≤ a at À;omega
 let E:=GaloisField 2 a
 have Ä : finrank K E=a:=GaloisField.finrank 2 Ã
 obtain ⟨f,Í⟩ : ∃f:U→ₗ[K] E,è f:=(ℬ).mp (by rw [Ä];exact À)
 let q : E≃ₗ[K] W:=℺ (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq Ä)
 let n:=b-R
 let C : (î n→E) →ₗ[K] (U→ₗ[K] W):={
   toFun c:=q.toLinearMap.comp ((ᾢ c).comp f)
   map_add' c z:=by ext x;change q (ᾢ (c+z) (f x))=_;rw [map_add];simp
   map_smul' c z:=by ext x;change q (ᾢ (c • z) (f x))=_;rw [map_smul];simp }
 have Å (c : î n→E) (Ì : c≠0) (hS : C c∈S) : False:=by
   have Æ:=Kj f Í c Ì
   have hr : finrank K ((C c).range) ≤ R:=Á ⟨_,hS⟩
   have Ç:=τ (C c)
   have eq : (C c).ker=((ᾢ c).comp f).ker:=by
     change (q.toLinearMap.comp _).ker=_
     rw [𝖑,q.ker,𝖌]
   rw [eq] at Ç
   dsimp [n] at Æ
   omega
 have È : è (S.mkQ.comp C):=by
   apply ἲ.mp
   apply ῀.mp
   intro c Ì
   by_contra nc
   exact Å c nc ((ύ S).mp (show S.mkQ (C c)=0 from Ì))
 have É:=ὺ È
 have Ê : finrank K (î n→E)=n*a:=by rw [𝕣];simp [Ä]
 rw [Ê] at É
 have Ë:=𝓉 S
 rw [Â] at Ë
 have h:=Nat.sub_add_cancel (le_of_lt (lt_of_not_ge large))
 have e : n*a+R*a=b*a:=by rw [←Ώ,h]
 rw [ř a R]
 omega
lemma Za {a b : ℕ} (h : b ≤ a) (S : č K (Ĕ (î a) (î b) K))
   (R : ℕ) (À : ∀ A:S,A.val.rank ≤ R) : finrank K S ≤ a*R:=by
 let e : Ĕ (î a) (î b) K ≃ₗ[K] ((î b→K)→ₗ[K] î a→K):=Matrix.toLin'
 let P:=S.map e.toLinearMap
 have Á (f:P) : finrank K (LinearMap.range f.1) ≤ R:=by
   obtain ⟨z,Ã,eq⟩:=f.2
   rw [←eq]
   exact À ⟨z,Ã⟩
 have Â:=JB P R (by simpa only [ū] using h) Á
 rw [ū,←(e.submoduleMap S).finrank_eq] at Â
 exact Â
lemma Js {a b : ℕ} (S : č K (Ĕ (î a) (î b) K))
   (R : ℕ) (À : ∀ A:S,A.val.rank ≤ R) : finrank K S ≤ max a b*R:=by
 rcases le_total b a with h|h
 · rw [max_eq_left h];exact Za h S R À
 · rw [max_eq_right h]
   let e:=Matrix.transposeLinearEquiv (î a) (î b) K K
   let P:=S.map e.toLinearMap
   have Á (A:P) : A.val.rank ≤ R:=by
     obtain ⟨z,Â,eq⟩:=A.property
     rw [←eq]
     exact (Matrix.rank_transpose z).le.trans (À ⟨z,Â⟩)
   exact (e.submoduleMap S).finrank_eq.le.trans (Za h P R Á)
section
variable {U W : ê} [ĺ U] [Ł K U] [ĺ W] [Ł K W]
lemma Y7 (x : K) : x+x=0:=(show ∀x:K,x+x=0 by decide) x
lemma YT (A : U→ₗ[K] U→ₗ[K] K) (À : ∀u,A u u=0) (x y : U) : A y x=A x y:=by
 have eq:=À (x+y)
 simp only [map_add,𝓚,À,ň,œ] at eq
 have Á : ∀u v:K,u+v=0→u=v:=by decide
 exact Á _ _ eq
lemma wk (A : U→ₗ[K] U→ₗ[K] K) (À : ∀u,A u u=0) (l : U→ₗ[K] K) (Á : l≠0)
   (Â : ∀x y : U,l x=0→l y=0→A x y=0) (u v : U) (Ã : A u v=1) (x : U) :
   l x=l u*A x v+l v*A u x:=by
 have Ä : ∃w,l w≠0:=by simpa only [ne_eq,LinearMap.ext_iff,LinearMap.zero_apply,not_forall] using Á
 obtain ⟨w,hw⟩:=Ä
 have Å : l w=1:=by rcases (show ∀a:K,a=0 ∨ a=1 by decide) (l w) with h|h <;> tauto
 have Æ (y : U) : l (y+l y • w)=0:=by simp [map_add,map_smul,Å,Y7]
 have Ç (x y : U) : A x y=l x*A w y+l y*A x w:=by
   have h:=Â _ _ (Æ x) (Æ y)
   simp only [map_add,map_smul,𝓚,𝖁,἞,À w,Ὕ,œ] at h
   have e : ∀a b c:K,a+b+c=0→a=b+c:=by decide
   exact e _ _ _ h
 calc l x=l x*A u v:=(mul_one _).symm.trans (ó (l x * ·) Ã.symm)
      _=l u*A x v+l v*A u x:=by
        rw [Ç u v,Ç x v,Ç u x,YT A À w x]
        ring_nf; simp [ç]
lemma yq (A : U→ₗ[K] U→ₗ[K] K) (À : ∀u,A u u=0)
   (u v : U) (Á : A u v=1) :
   card {l : U→ₗ[K] K // l≠0 ∧ ∀x y,l x=0→l y=0→A x y=0}≤3:=by
 let T:={l : U→ₗ[K] K // l≠0 ∧ ∀x y,l x=0→l y=0→A x y=0}
 let P:={p : K×K // p≠0}
 let c (l:T) : P:=⟨(l.1 u,l.1 v),fun zero↦by
   have h:=l.2.2 _ _ (ó Prod.fst zero) (ó Prod.snd zero)
   exact one_ne_zero (Á.symm.trans h)⟩
 have Â : è c:=by
   intro a b eq
   apply ö;apply Ů;intro x
   rw [wk A À _ a.2.1 a.2.2 u v Á x,
       wk A À _ b.2.1 b.2.2 u v Á x]
   rw [show a.1 u=b.1 u from congrArg (fun p:P↦p.1.1) eq,
       show a.1 v=b.1 v from ó (fun p:P↦p.1.2) eq]
 have h:=Ę c Â
 exact h.trans (by rw [é]; decide)
def ł (β : U→ₗ[K] U→ₗ[K] W) (S : č K U) : č K W :=
 span K (range (fun z : S×S↦β z.1.val z.2.val))
def 𝒾 (β : U→ₗ[K] U→ₗ[K] W) (S : č K U) (z : W→ₗ[K] K) : S→ₗ[K] S→ₗ[K] K where
 toFun x:=z.comp ((β x.1).comp S.subtype)
 map_add' a b:=by ext y;change z (β (a.1+b.1) y.1)=_;simp
 map_smul' a b:=by ext y;change z (β (a • b.1) y.1)=_;simp
lemma XC (W : ê) [ĺ W] [Ł K W] [ò W] :
   card {z : W→ₗ[K] K // z≠0}=2^finrank K W-1:=by
 let : ò (W→ₗ[K] K):=Ř Ἁ ω
 let:=Ń (W→ₗ[K] K)
 rw [é,𝓏,
   ←é,υ (K:=K),Ĩ,ἰ]
 simp
lemma x4 [ò U] [ò W] (β : U→ₗ[K] U→ₗ[K] W)
   (À : ∀u,β u u=0) (Á : ł β ⊤=⊤) :
   ∃S : č K U,ł β S=⊤ ∧ finrank K S ≤ finrank K W+1:=by
 let P (n : ℕ) := ∃ S : č K U,ł β S=⊤ ∧ finrank K S=n
 have Â : ∃n,P n:=⟨_,⊤,Á,rfl⟩
 obtain ⟨S,Ì,h8⟩:=Nat.find_spec Â
 refine ⟨S,Ì,?_⟩
 let : ò (S→ₗ[K] K):=Ř Ἁ ω
 let : ò (W→ₗ[K] K):=Ř Ἁ ω
 let A:={a : S→ₗ[K] K // a≠0}
 let B:={b : W→ₗ[K] K // b≠0}
 have Ã (l : A) : ∃z:B,∀x y:S,l.1 x=0→l.1 y=0→𝒾 β S z.1 x y=0:=by
   let H:=l.1.ker
   let D:=H.map S.subtype
   have sm : finrank K D < finrank K S:=by
     rw [←(Submodule.equivMapOfInjective S.subtype S.subtype_injective H).finrank_eq]
     have Ä:=lt_top_iff_ne_top.mpr (fun h↦l.2 (LinearMap.ker_eq_top.mp h))
     exact (𝕍 Ä).trans_eq (ⅇ K S)
   have Å : ł β D ≠ ⊤ := fun e↦by
     have Æ:=Nat.find_min' Â (show P (finrank K D) from ⟨D,e,rfl⟩)
     omega
   obtain ⟨z,É,Í⟩:=(ł β D).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr Å)
   refine ⟨⟨z,É⟩,fun x y Ï Ð↦?_⟩
   exact Í (Ἑ ⟨(⟨x.1,⟨x,Ï,rfl⟩⟩,⟨y.1,⟨y,Ð,rfl⟩⟩),rfl⟩)
 choose select hselect using Ã
 have Ç (z : B) : ∃u v:S,𝒾 β S z.1 u v=1:=by
   by_contra! hn
   have È : ∀u v:S,z.1 (β u.1 v.1)=0:=fun u v↦by
     rcases (show ∀a:K,a=0 ∨ a=1 by decide) (z.1 (β u.1 v.1)) with h|h
     · exact h
     · exact False.elim (hn u v h)
   have É : ł β S ≤ z.1.ker:=Ἓ.mpr (by rintro _ ⟨⟨x,y⟩,rfl⟩;exact È x y)
   rw [Ì] at É
   exact z.2 (LinearMap.ker_eq_top.mp (top_le_iff.mp É))
 have Ê:=𝒴 select 3 (by
   intro z
   obtain ⟨u,v,Î⟩:=Ç z
   let T:={l : S→ₗ[K] K // l≠0 ∧ ∀x y,l x=0→l y=0→𝒾 β S z.1 x y=0}
   let m (x : {l : A // select l=z}) : T:=⟨x.1.val,x.1.2,by have h:=hselect x.1;rw [x.2] at h;exact h⟩
   have Æ:=Ę m (fun _ _ eq↦ö (ö (ó (fun a:T↦a.1) eq)))
   exact Æ.trans (yq (𝒾 β S z.1) (fun x↦by change z.1 (β x.1 x.1)=0;rw [À,map_zero]) u v Î))
 rw [XC,XC] at Ê
 by_contra! g
 have Ë:=𝓘 (n:=2) (by decide) (show finrank K W+2 ≤ finrank K S by omega)
 rw [û] at Ë
 have:=ź (finrank K W)
 omega
end
def ᾣ {d s : ℕ} (F : Q d s) :
   č K ((Ĕ (î d) (î s) K) × ļ K (V s)) where
 carrier:={p | zz p.1 F ∧
   ∀ x y,Č p.1 x (F y)=p.2 (polar F x y)+Č p.1 y (polar F x y)}
 zero_mem' := ⟨(ή F).zero_mem,by intro x y; simp [Č]⟩
 add_mem' := by
   rintro u v ⟨Á,h⟩ ⟨Â,k⟩
   refine ⟨(ή F).add_mem Á Â,?_⟩
   intro x y
   have À (x : V d) (w : V s) : Č (u.1+v.1) x w=Č u.1 x w+Č v.1 x w:=by
     simp only [Č,𝓝,𝓦]
   change Č (u.1+v.1) _ _=(u.2 _+v.2 _)+Č (u.1+v.1) _ _
   rw [À,À,h,k];abel
 smul_mem' := by
   rintro k ⟨u,v⟩ h
   rcases (show ∀x:K,x=0 ∨ x=1 by decide) k with rfl|rfl
   · rw [ϡ]; exact ⟨(ή F).zero_mem,by intro x y; simp [Č]⟩
   · rwa [one_smul]
section
variable {d s : ℕ} (F : Q d s)
def ℞ (M : Ĕ (î d) (î s) K) (x : V d) : ļ K (V s) :=
 (dotProductBilin K K x).comp M.mulVecLin
lemma 𝒿 (x y : V d) : polar F x y∈Ş F :=
 Ἑ ⟨(x,y),rfl⟩
def ᾤ : ᾣ F →ₗ[K] (V d → Ş F → K) where
 toFun p x y:=Č p.1.1 x y.1
 map_add' a b:=by funext x y;change Č (a.1.1+b.1.1) x y.1=_; simp only [Č,𝓝,𝓦];rfl
 map_smul' c a:=by
   rcases (show ∀ c:K,c=0 ∨ c=1 by decide) c with rfl|rfl
   · simp only [ϡ,RingHom.id_apply];funext x y;simp [Č]
   · simp
def 𝓀 : V d →ₗ[K] (V s ⧸ Ş F) where
 toFun x:=(Ş F).mkQ (F x)
 map_add' x y:=by
   rw [←map_add]
   apply (Ἐ _).mpr
   have h : F (x+y)-(F x+F y)=polar F x y:=by dsimp [polar];abel
   rw [h];exact 𝒿 F x y
 map_smul' c x:=by
   rcases (show ∀ c:K,c=0 ∨ c=1 by decide) c with rfl|rfl <;> simp
lemma QT (À : span K (range (F : V d → V s))=⊤) :
   õ (𝓀 F):=by
 apply ℴ.mp
 apply Ἂ
 intro v _
 obtain ⟨w,rfl⟩:=(Ş F).mkQ_surjective v
 have le : span K (range (F : V d → V s)) ≤ (𝓀 F).range.comap (Ş F).mkQ:=by
   apply Ἓ.mpr
   rintro _ ⟨x,rfl⟩
   exact ⟨x,rfl⟩
 exact le (À.symm ▸ (show w∈(⊤ : č K (V s)) from trivial))
lemma v0 {W : ê} [ĺ W] [Ł K W] (B : č K W)
   {k : ℕ} (b : Ὸ (î k) K (W ⧸ B)) (w : î k→W) (À : ∀ i,B.mkQ (w i)=b i)
   (h : W→ₗ[K]K) (Á : B ≤ h.ker) (Â : ∀i,h (w i)=0) : h=0:=by
 let L:=B.liftQ h Á
 have Ã : L=0:=by
   apply b.ext
   intro i
   rw [←À]
   exact Â i
 apply Ů
 intro y
 exact Ō Ã (B.mkQ y)
abbrev ßA (k : ℕ):=(((i : î k) × î i.1) ⊕ î k)
def Xv {k : ℕ} (x : î k → V d) : (ᾤ F).ker →ₗ[K] (ßA k → K) where
 toFun a:=Sum.elim (fun z↦Č a.1.val.1 (x z.1) (F (x ⟨z.2.val,lt_trans z.2.isLt z.1.isLt⟩)))
   (fun i↦a.1.val.2 (F (x i)))
 map_add' u v:=by
   funext z;cases z with
   | inl i=>change Č (u.1.val.1+v.1.val.1) _ _=_; simp only [Č,𝓝,𝓦]; rfl
   | inr i=>rfl
 map_smul' c a:=by
   rcases (show ∀ c:K,c=0 ∨ c=1 by decide) c with rfl|rfl
   · simp only [ϡ,RingHom.id_apply];funext z;cases z with
     | inl i=>simp [Č]
     | inr i=>rfl
   · simp
lemma wM (À : span K (range (F : V d → V s))=⊤) :
   let k:=finrank K (V s ⧸ Ş F)
   finrank K ((ᾤ F).ker) ≤ k*(k+1)/2:=by
 let B:=Ş F
 let k:=finrank K (V s ⧸ B)
 let b:=ᾁ K (V s ⧸ B)
 choose x hx using fun i : î k↦QT F À (b i)
 let q (i : î k):=F (x i)
 have Á (i : î k) : B.mkQ (q i)=b i:=hx i
 have Â : è (Xv F x):=by
   apply (𝕤 _).mpr
   intro u Î
   let M:=u.1.val.1
   let δ := u.1.val.2
   have Ã (y : V d) (w : V s) (Ï:w∈B) : Č M y w=0 :=
     Ą (Ą (show ᾤ F u.1=0 from u.2) y) ⟨w,Ï⟩
   have Ä (y z : V d) : Č M y (F z)=δ (polar F y z):=by
     have h:=u.1.2.2 y z
     rw [Ã z _ (𝒿 F y z),œ] at h
     exact h
   have Å (y z : V d) : Č M y (F z)=Č M z (F y):=by
     rw [Ä,Ä,Ⅎ F y z]
   have Æ (y : V d) : Č M y (F y)=0:=by
     rw [Ä,F.polar_self]
     have h : 2 • F y=0:=by
       funext i;change 2 • F y i=0;rw [ⅉ];exact (show ∀a:K,a+a=0 by decide) _
     rw [h,map_zero]
   have Ç (i j : î k) (hj : j < i) : Č M (x i) (q j)=0 :=
     Ą Î (.inl ⟨i,⟨j.1,hj⟩⟩)
   have È (i j : î k) : Č M (x i) (q j)=0:=by
     rcases Ὰ j i with l|rfl|l
     · exact Ç i j l
     · exact Æ (x j)
     · exact (Å (x i) (x j)).trans (Ç j i l)
   have É (i : î k) : ℞ M (x i)=0 :=
     v0 B b q Á _ (fun w Ï↦Ã _ w Ï) (È i)
   have Ê (y : V d) : ℞ M y=0:=by
     apply v0 B b q Á (℞ M y) (fun w Ï↦Ã y w Ï)
     intro i
     exact (Å y (x i)).trans (Ō (É i) (F y))
   have Ë : M=0:=by
     ext i j
     have h:=Ō (Ê (Ġ i)) (Ġ j)
     change Č M (Ġ i) (Ġ j)=0 at h
     rw [℘] at h
     simpa [Matrix.mulVec,dotProduct,Ġ,ἆ,mul_ite] using h
   have le : B ≤ δ.ker:=by
     apply Ἓ.mpr
     rintro _ ⟨⟨y,z⟩,rfl⟩
     exact (Ä y z).symm.trans (Ō (Ê y) (F z))
   have zeroδ := v0 B b q Á δ le (fun i↦Ą Î (.inr i))
   exact ö (ö (Ś Ë zeroδ))
 have Ì:=ὺ Â
 rw [𝓋,←é] at Ì
 rw [᾽,ῐ,Ĭ] at Ì
 have e:=῜ k
 dsimp [ę] at e
 change _ ≤ k*(k+1)/2
 have Í : k*(k+1)=k^2+k:=by ring
 rw [Í,←e];omega
lemma yL {M : Ĕ (î d) (î s) K}
   (h : Ş F ≤ M.mulVecLin.ker) : zz M F:=by
 intro x y z
 have e (u v : V d) : M.mulVec (polar F u v)=0:=h (𝒿 F u v)
 simp only [Č,e,dotProduct_zero,sub_zero]
lemma ZC (À : span K (range (F : V d → V s))=⊤) :
   ∃ M : Ĕ (î d) (î s) K,zz M F ∧ M.rank=finrank K (V s ⧸ Ş F):=by
 let B:=Ş F
 obtain ⟨g,Ã⟩:=(𝓀 F).exists_rightInverse_of_surjective (ℴ.mpr (QT F À))
 have Á:=(show 𝕿 (𝓀 F) g from fun x↦Ō Ã x).injective
 let h:=g.comp B.mkQ
 let M:=LinearMap.toMatrix' h
 have Â : M.mulVecLin=h:=Ů (fun w↦𝓐 h w)
 refine ⟨M,yL F (fun w Ä↦?_),?_⟩
 · change M.mulVecLin w=0
   rw [Â]
   change g (B.mkQ w)=0
   rw [show B.mkQ w=0 from (ύ B).mpr Ä,map_zero]
 · change finrank K M.mulVecLin.range=_
   rw [Â,LinearMap.range_comp_of_range_eq_top g (ℴ.mpr B.mkQ_surjective),Ὺ Á]
def ὶ : V d→ₗ[K] V d→ₗ[K] Ş F where
 toFun x:=(F.polarBilin x).codRestrict _ (fun y↦𝒿 F x y)
 map_add' x y:=Ů (fun w↦ö (Ō (F.polarBilin.map_add x y) w))
 map_smul' c x:=Ů (fun w↦ö (Ō (F.polarBilin.map_smul c x) w))
lemma Jl : ł (ὶ F) ⊤=⊤ := by
 let B:=Ş F
 let U:=ł (ὶ F) ⊤
 have À : B ≤ U.map B.subtype:=Ἓ.mpr (by
   rintro _ ⟨⟨x,y⟩,rfl⟩
   exact ⟨ὶ F x y,Ἑ ⟨(⟨x,ἴ⟩,⟨y,ἴ⟩),rfl⟩,rfl⟩)
 apply Ἂ
 intro w _
 obtain ⟨v,Á,e⟩:=À w.2
 exact ö e ▸ Á
lemma VG {D : č K (V d)} (À : ł (ὶ F) D=⊤)
   (M : Ĕ (î d) (î s) K) (Á : zz M F)
   (Â : ∀x:D,∀w:Ş F,Č M x.1 w.1=0) :
   ∀x : V d,∀w:Ş F,Č M x w.1=0:=by
 intro x
 let L:=(℞ M x).comp (Ş F).subtype
 have Ã : ł (ὶ F) D ≤ L.ker:=by
   apply Ἓ.mpr
   rintro _ ⟨⟨y,z⟩,rfl⟩
   change Č M x (polar F y.1 z.1)=0
   have Ä : Č M y.1 (polar F x z.1)=0:=Â y (ὶ F x z.1)
   have hz' : Č M z.1 (polar F x y.1)=0:=Â z (ὶ F x y.1)
   rw [Á x y.1 z.1,Ä,hz',sub_zero]
 rw [À] at Ã
 exact fun w↦Ã (ἴ)
lemma Jr {D : č K (V d)}
   (M : Ĕ (î d) (î s) K) {ι κ : ê} (A : Ὸ ι K D) (B : Ὸ κ K (Ş F))
   (À : ∀i j,Č M (A i).val (B j).val=0) :
   ∀x:D,∀w:Ş F,Č M x.1 w.1=0:=by
 have Á (i : ι) : (℞ M (A i).val).comp (Ş F).subtype=0 :=
   B.ext (fun j↦À i j)
 intro x w
 let L:=((dotProductBilin K K).flip (M.mulVec w.1)).comp D.subtype
 have e : L=0:=A.ext (fun i↦Ō (Á i) w)
 exact Ō e x
lemma Vt (R : ℕ) (À : ∀M : Ĕ (î d) (î s) K,zz M F→M.rank ≤ R) :
   finrank K ((ᾤ F).range)≤(finrank K (Ş F)+1)*R:=by
 let B:=Ş F
 obtain ⟨D,È,É⟩:=x4 (ὶ F) (fun x↦by
   apply ö;change polar F x x=0
   have Á : x+x=0:=by funext i;exact (show ∀t:K,t+t=0 by decide) _
   simp only [polar,Á,F.map_zero,zero_sub]
   ext i;change -(F x i)-F x i=0;exact (show ∀t:K,-t-t=0 by decide) _)
   (Jl F)
 let a:=finrank K D
 let b:=finrank K B
 let A:=ᾁ K D
 let Z:=ᾁ K B
 let Â := (ᾤ F).range
 let Ã : Â→ₗ[K] Ĕ (î a) (î b) K:={
   toFun:=fun f i j↦f.1 (A i).val (Z j)
   map_add' _ _:=rfl,map_smul' _ _:=rfl }
 have Ä : è Ã:=by
   apply ἲ.mp
   apply ῀.mp
   rintro ⟨_,p,rfl⟩ Ç
   apply ö;funext x w
   exact VG F È p.1.1 p.2.1 (Jr F _ A Z (fun i j↦
     ó (fun m:Ĕ (î a) (î b) K↦m i j) (show Ã _=0 from Ç))) x w
 let X : Ĕ (î a) (î d) K:=fun i↦(A i).val
 let Z' : Ĕ (î s) (î b) K:=fun i j↦(Z j).val i
 have rank (T : Ã.range) : T.val.rank ≤ R:=by
   obtain ⟨⟨_,p,rfl⟩,e⟩:=T.property
   have Å : Ã ⟨ᾤ F p,⟨p,rfl⟩⟩=X*(p.1.1*Z'):=by
     rfl
   rw [←e,Å]
   exact ((Matrix.rank_mul_le_right ..).trans (Matrix.rank_mul_le_left ..)).trans (À _ p.2.1)
 have Æ:=Js (Ã.range) R rank
 rw [Ὺ Ä] at Æ
 exact Æ.trans (đ R (max_le É (𝓩 _)))
end
lemma VK {d s : ℕ} (F : Q d s)
   (À : span K (range (F : V d→V s))=⊤)
   (R : ℕ) (Á : ∀M : Ĕ (î d) (î s) K,zz M F→M.rank ≤ R) :
   finrank K (ᾣ F)≤(s+1)*R:=by
 let b:=finrank K (Ş F)
 let k:=finrank K (V s ⧸ Ş F)
 have h2:=(𝓉 (Ş F)).trans (ū K)
 have Â:=wM F À
 obtain ⟨M,Ä,Å⟩:=ZC F À
 have kr:=Å.ge.trans (Á M Ä)
 have eq:=τ (ᾤ F)
 have Ã : k*(k+1)/2 ≤ k*R:=by
   by_cases z : k=0
   · simp [z]
   apply (Nat.div_le_iff_le_mul_add_pred å).mpr
   nlinarith only [(ċ k (show k+1 ≤ 2*R by omega))]
 calc _=_:=eq.symm
      _ ≤ (b+1)*R+k*R:=Nat.add_le_add (Vt F R Á) (Â.trans Ã)
      _=(s+1)*R:=by rw [←Ώ];congr 1;omega
section
variable {E : Type*} [ð E]
def 𝓁 (x : E) : ô E:=⟨x*x,Ĥ ⟨x,rfl⟩⟩
def Ὂ (x y : E) : ô E:=⟨⁅x,y⁆,ᾚ E (ĕ x y).2⟩
def ί (w : ô E) : ø E:=⟨w.1*w.1,Ĥ (.inl ⟨w,rfl⟩)⟩
def Ļ (w : ô E) (x : E) : ø E:=⟨⁅w.1,x⁆,Ĥ (.inr ⟨(w,x),rfl⟩)⟩
variable (hc : ø E ≤ center E) (hb : ∀ z : ø E,z*z=1)
include hc in
lemma ZR (w : ô E) (x y : E) : Ļ w (x*y)=Ļ w x*Ļ w y:=by
 apply ö
 change ⁅w.1,x*y⁆=⁅w.1,x⁆*⁅w.1,y⁆
 have À:=à (hc (Ļ w y).2) x
 rw [ῧ]
 change x*⁅w.1,y⁆=⁅w.1,y⁆*x at À
 calc ⁅w.1,x⁆*x*⁅w.1,y⁆*x⁻¹ = ⁅w.1,x⁆*(x*⁅w.1,y⁆)*x⁻¹ := by group
      _=_:=by rw [À];group
include hc in
lemma K1 (w v : ô E) (x : E) : Ļ (w*v) x=Ļ w x*Ļ v x:=by
 apply ö
 change ⁅w.1*v.1,x⁆=⁅w.1,x⁆*⁅v.1,x⁆
 have À:=à (hc (Ļ v x).2) w.1
 have hz' := à (hc (Ļ v x).2) ⁅w.1,x⁆
 change w.1*⁅v.1,x⁆=⁅v.1,x⁆*w.1 at À
 rw [Ῠ,À,Ź]
 exact hz'.symm
include hc hb in
lemma kJ (w v : ô E) : Commute w.1 v.1:=by
 have h : ô E ≤ Subgroup.centralizer {w.1}:=by
   apply (ı _).mpr
   rintro _ ⟨g,rfl⟩
   apply 𝕗.mpr
   rintro z À
   obtain rfl:=Set.mem_singleton_iff.mp À
   apply ŏ.mp
   have e:=(ZR hc w g g).trans (hb _)
   exact ó Ĝ e
 exact 𝕗.mp (h v.2) w.1 (Set.mem_singleton _)
def YP (μ : ø E →* Ĉ) : ô E →* Ĉ where
 toFun w := μ (ί w)
 map_one' := by rw [show ί (1:ô E)=1 from Ť (one_mul _),map_one]
 map_mul' w v:=by
   rw [←ù]
   apply ó μ
   apply ö
   exact (Ű _).symm.trans (((kJ hc hb w v).mul_pow 2).trans (by rw [Ű,Ű];rfl))
def ßB (μ : ø E →* Ĉ) : ô E →* (E →* Ĉ) where
 toFun w:={
   toFun x := μ (Ļ w x)
   map_one' := by rw [show Ļ w 1=1 from Ť (by simp [Ļ]),map_one]
   map_mul' x y:=by rw [ZR hc,ù] }
 map_one' := by ext x;change μ (Ļ 1 x)=1;rw [show Ļ (1:ô E) x=1 from Ť (by simp [Ļ]),map_one]
 map_mul' w v:=by ext x;change μ (Ļ (w*v) x)=_;rw [K1 hc,ù];rfl
include hc hb in
lemma VS (μ : ø E →* Ĉ) (x y : E) :
   μ (Ļ (𝓁 y) x)=μ (ί (Ὂ x y))*μ (Ļ (Ὂ x y) y):=by
 let c := ⁅x,y⁆
 let h := ⁅c,y⁆
 have À : h∈center E:=hc (Ļ (Ὂ x y) y).2
 have Á : h⁻¹=h:=ᾭ (ó Ĝ (hb (Ļ (Ὂ x y) y)))
 have Â : y*c*y⁻¹=h*c:=by
   rw [←Á,ᾯ,ὓ];group
 have e : ⁅x,y*y⁆=(c*c)*h:=by
   rw [ῧ]
   calc c*y*c*y⁻¹=c*(y*c*y⁻¹):=by group
        _=_:=by rw [Â,←à À c];group
 have Ã : ⁅y*y,x⁆=⁅x,y*y⁆ := by
   exact ((ᾭ (ó Ĝ (hb (Ļ (𝓁 y) x)))).symm).trans (ᾯ ..)
 rw [←ù]
 exact ó μ (ö (Ã.trans e))
end
section
variable {E : Type*} [ð E] {d s : ℕ}
structure ῟ (E : Type*) [ð E] {d s : ℕ} (F : Q d s) where
 ñ : E →* Ċ (V d)
 ă : ô E →* Ċ (V s)
 ὤ : õ ñ
 Xl : õ ă
 ż : ø E ≤ center E
 ῃ : ∀ z : ø E,z*z=1
 Wh : ∀ w : ô E,w ∈ ă.ker → w.1∈center E ∧ w.1*w.1=1
 zbB : ∀ (w : ô E) (x : E),x∈ñ.ker → Commute w.1 x
 ⅏ : ∀ y,(ă (𝓁 y)).toAdd=F (ñ y).toAdd
 polar : ∀ x y,(ă (Ὂ x y)).toAdd=polar F (ñ x).toAdd (ñ y).toAdd
structure 𝓂 {F : Q d s} (A : ῟ E F) (μ : ø E →* Ĉ)
   (p : Ĕ (î d) (î s) K × ļ K (V s)) : Prop where
 𝔩 : ∀ w x,Č p.1 (A.ñ x).toAdd (A.ă w).toAdd=(μ (Ļ w x)).toAdd
 𝔬 : ∀ w,p.2 (A.ă w).toAdd=(μ (ί w)).toAdd
lemma Z1 {F : Q d s} (A : ῟ E F) (μ : ø E →* Ĉ) :
   ∃ p : ᾣ F,𝓂 A μ p.1:=by
 let T:=ßB A.ż μ
 let S:=YP A.ż A.ῃ μ
 have À (w : ô E) (È : w∈A.ă.ker) : ί w=1:=ö (A.Wh w È).2
 have Á : A.ă.ker ≤ S.ker:=by
   intro w È
   change μ (ί w)=1
   rw [À w È,map_one]
 let δ := A.ă.liftOfSurjective A.Xl (⟨S,Á⟩ : {h : ô E→*Ĉ // A.ă.ker ≤ h.ker})
 let l:=(show V s →+ K from {
   toFun x:=(δ (.ofAdd x)).toAdd
   map_zero' := ó toAdd δ.map_one
   map_add' x y:=ó toAdd (δ.map_mul (.ofAdd x) (.ofAdd y)) }).toZModLinearMap 2
 have Â (w : ô E) : l (A.ă w).toAdd=(μ (ί w)).toAdd :=
   ó (fun h : {h : ô E→*Ĉ // A.ă.ker ≤ h.ker}↦(h.1 w).toAdd)
      ((A.ă.liftOfSurjective A.Xl).left_inv ⟨S,Á⟩)
 have Ã : A.ă.ker ≤ T.ker:=by
   intro w È
   apply ń
   intro x
   change μ (Ļ w x)=1
   rw [show Ļ w x=1 from Ť (ŏ.mpr
     (à (A.Wh w È).1 x).symm),map_one]
 have Ä (w : ô E) : A.ñ.ker≤(T w).ker:=by
   intro x É
   change μ (Ļ w x)=1
   rw [show Ļ w x=1 from Ť (ŏ.mpr (A.zbB w x É).eq),map_one]
 obtain ⟨t,Ê⟩:=y1 A.ă A.Xl A.ñ A.ὤ T Ã Ä
 let M:=wP t
 have Å (w : ô E) (x : E) : Č M (A.ñ x).toAdd (A.ă w).toAdd=(μ (Ļ w x)).toAdd :=
   (Qz t ..).trans (ó toAdd (Ê w x))
 have Æ : zz M F:=by
   intro x y z
   obtain ⟨u,Ë⟩:=A.ὤ (.ofAdd x)
   obtain ⟨v,Ì⟩:=A.ὤ (.ofAdd y)
   obtain ⟨w,È⟩:=A.ὤ (.ofAdd z)
   change (A.ñ u).toAdd=x at Ë;change (A.ñ v).toAdd=y at Ì;change (A.ñ w).toAdd=z at È
   rw [←Ë,←Ì,←È,←A.polar,←A.polar,←A.polar,Å,Å,Å]
   have Ç (a b c : E) : ⁅⁅a,b⁆,c⁆∈center E:=A.ż (Ļ (Ὂ a b) c).2
   have h : Ļ (Ὂ v w) u=Ļ (Ὂ u w) v*(Ļ (Ὂ u v) w)⁻¹ :=
     ö (wA Ç u v w)
   rw [h,ù,map_inv,sub_eq_add_neg];rfl
 refine ⟨⟨(M,l),Æ,?_⟩,⟨Å,Â⟩⟩
 intro x y
 obtain ⟨u,Ë⟩:=A.ὤ (.ofAdd x)
 obtain ⟨v,Ì⟩:=A.ὤ (.ofAdd y)
 change (A.ñ u).toAdd=x at Ë;change (A.ñ v).toAdd=y at Ì
 rw [←Ë,←Ì,←A.polar,←A.⅏,Å,Å,Â]
 exact ó toAdd (VS A.ż A.ῃ μ u v)
lemma Kf {F : Q d s} (A : ῟ E F) {μ η : ø E →* Ĉ}
   {p : Ĕ (î d) (î s) K × ļ K (V s)}
   (À : 𝓂 A μ p) (Á : 𝓂 A η p) : μ=η := by
 let L:=(μ.eqLocus η).map (ø E).subtype
 have Â : ø E ≤ L:=by
   apply (ı _).mpr
   rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
   · exact ⟨ί w,Multiplicative.toAdd.injective ((À.𝔬 w).symm.trans (Á.𝔬 w)),rfl⟩
   · exact ⟨Ļ w x,Multiplicative.toAdd.injective ((À.𝔩 w x).symm.trans (Á.𝔩 w x)),rfl⟩
 apply ń
 intro z
 obtain ⟨w,Ã,eq⟩:=Â z.2
 exact (ö eq : w=z) ▸ Ã
def ZL {F : Q d s} (A : ῟ E F) (μ : ø E →* Ĉ) : ᾣ F :=
 (Z1 A μ).choose
lemma Ji {F : Q d s} (A : ῟ E F) : è (ZL A):=by
 intro μ η À
 have h : 𝓂 A η (ZL A μ).val:=by
   rw [À]
   exact (Z1 A η).choose_spec
 exact Kf A ((Z1 A μ).choose_spec) h
end
section
variable {d s : ℕ} (B : V d →+ V d →+ V s)
lemma ZH {j : ℕ} (x : V j) : x+x=0:=by
 funext i
 exact (show ∀ a : K,a+a=0 by decide) (x i)
lemma 𝓃 (x : ë B) :
   x*x=ϗ B (ľ B x.ñ):=by
 apply ë.ext
 · exact ZH _
 · change x.ă+x.ă+B x.ñ x.ñ=B x.ñ x.ñ
   rw [ZH,ň]
lemma VA (x y : ë B) :
   ⁅x,y⁆=ϗ B (polar (ľ B) x.ñ y.ñ):=by
 rw [←K0,ë.℉,ë.℉]
 rfl
lemma 𝓄 (À : span K (range (ľ B : V d → V s))=⊤) :
   ô (ë B)=(ë.϶ B).ker:=by
 apply ť
 · apply (ı _).mpr
   rintro _ ⟨v,rfl⟩
   exact ZH _
 have h : span K (range (ľ B : V d → V s)) ≤ ßz B (ô (ë B)):=by
   apply Ἓ.mpr
   rintro _ ⟨x,rfl⟩
   change ϗ B (ľ B x)∈ô (ë B)
   exact (𝓃 B (ℜ B x)) ▸ (𝓁 (ℜ B x)).2
 rw [À] at h
 rintro ⟨x,w⟩ (hx:x=0)
 subst x
 exact h (ἴ : w ∈ (⊤ : č K (V s)))
variable {E : Type*} [ð E] (f : E →* ë B) (hf : õ f)
variable (hs : span K (range (ľ B : V d → V s))=⊤)
include hf hs in
lemma 𝓅 (w : ô E) : (f w.1).ñ=0 :=
 (𝓄 B hs ▸ (ŝ f hf).le ⟨w.1,w.2,rfl⟩ :
   f w.1 ∈ (ë.϶ B).ker)
def w8 : ô E →* Ċ (V s) where
 toFun w := .ofAdd (f w.1).ă
 map_one' := by change (f 1).ă=0; rw [f.map_one];rfl
 map_mul' u v:=by
   change (f (u.1*v.1)).ă=(f u.1).ă+(f v.1).ă
   rw [f.map_mul,ë.Vy,𝓅 B f hf hs u,B.map_zero]
   simp
lemma Zy : õ (w8 B f hf hs):=by
 intro w
 have h : ϗ B w.toAdd∈(ô E).map f:=by
   rw [ŝ f hf,𝓄 B hs]
   rfl
 obtain ⟨u,À,eq⟩:=h
 exact ⟨⟨u,À⟩,ó ë.ă eq⟩
def Zt (À : f.ker ≤ center E)
   (Á : ∀ z : f.ker,z*z=1) : ῟ E (ľ B):=by
 let ñ:=(ë.϶ B).comp f
 let ă:=w8 B f hf hs
 have Â : ø E ≤ f.ker:=by
   apply (ı _).mpr
   rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
   · change f (w.1*w.1)=1
     rw [f.map_mul,𝓃,𝓅 B f hf hs w]
     have h : ľ B 0=0:=(ľ B).map_zero
     rw [h];rfl
   · change f ⁅w.1,x⁆=1
     rw [ŋ]
     have c : f w.1∈center (ë B):=by
       have e : f w.1=ϗ B (f w.1).ă :=
         ë.ext (𝓅 B f hf hs w) rfl
       rw [e];exact ë.wR _
     exact ŏ.mpr (à c _).symm
 have ῃ (z : ø E) : z*z=1:=ö (ó (fun v : f.ker↦(v : E)) (Á ⟨z.1,Â z.2⟩))
 refine ⟨ñ,ă,(Vs B).comp hf,Zy B f hf hs,Â.trans À,ῃ,?_,?_,?_,?_⟩
 · intro w Æ
   have eq : f w.1=1:=ë.ext (𝓅 B f hf hs w) (show (f w.1).ă=0 from Æ)
   exact ⟨À eq,ó Ĝ (Á ⟨w.1,eq⟩)⟩
 · intro w x Ç
   have mem : ϗ B (f x).ă∈(ô E).map f:=by
     rw [ŝ f hf,𝓄 B hs];rfl
   obtain ⟨v,È,eq⟩:=mem
   have eq' : f v=f x:=eq.trans (ë.ext (show 0=(f x).ñ from Eq.symm Ç) rfl)
   have Ã : v⁻¹*x∈center E:=À (show f (v⁻¹*x)=1 by rw [f.map_mul,f.map_inv,eq',inv_mul_cancel])
   have Ä:=kJ (Â.trans À) ῃ w ⟨v,È⟩
   have Å : Commute w.1 (v⁻¹*x):=à Ã _
   simpa using Ä.mul_right Å
 · intro x
   change (f (x*x)).ă=ľ B (f x).ñ
   rw [f.map_mul,𝓃];rfl
 · intro x y
   change (f ⁅x,y⁆).ă=polar (ľ B) (f x).ñ (f y).ñ
   rw [ŋ,VA];rfl
end
lemma yI {S : Type*} [ð S] [ò S] {k : ℕ}
   (À : ∀x:S,x*x=1) (῅ : card S=2^k) : 2^k ≤ card (S→*Ĉ):=by
 obtain ⟨i⟩:=ϣ À ῅
 let Á (v : î k → ü 2) : Ċ (î k → ü 2) →* Ĉ:={
   toFun:=fun x↦ofAdd (∑j,v j*x.toAdd j)
   map_one' := by change (∑j,v j*0)=0; simp
   map_mul' := fun x y↦by
     simp [Ἅ,Ϫ] }
 let Â (v : î k → ü 2) : S →* Ĉ:=(Á v).comp i.toMonoidHom
 have Ã (v : î k→ü 2) (j : î k) : Â v (i.symm (ofAdd (Pi.single j 1))) =
     ofAdd (v j):=by
   change (∑l : î k,v l*((i (i.symm (ofAdd (Pi.single j 1)))).toAdd l))=_
   rw [i.apply_symm_apply]
   simp [ἆ,mul_ite]
   rfl
 have Ä : è Â:=by
   intro v w h
   funext j
   have h' := ó (fun g : S →* Ĉ↦g (i.symm (ofAdd (Pi.single j 1)))) h
   exact (Ã v j).symm.trans (h'.trans (Ã w j))
 let _:=Ř (fun g : S→*Ĉ↦(g : S→Ĉ)) ω
 simpa only [Ņ,Ĩ,Ĭ] using Ῥ _ Ä
lemma y0 {d s t : ℕ} (B : V d →+ V d →+ V s)
   (À : span K (range (ľ B : V d → V s))=⊤)
   (π : ä t →* ë B) (hπ : õ π) :
   ἦ π ≤ finrank K (ᾣ (ľ B)):=by
 let _ : ò (ë B):=ᾂ _ (ë.℈ B).symm
 have Á : card (ë B)=2^(d+s):=by simp [ë.ῄ,V,←Nat.pow_add]
 have Â:=ᾙ π hπ
 rw [Á,←û] at Â
 let _ : ò (Ũ π):=ᾬ (Â ▸ ᾄ (ź _))
 let A:=Zt B (ᾘ π) (Kc π hπ) À (𝒵 π) (yH π)
 let _ : ò (ļ K (V s)):=Ř (fun l : ļ K (V s)↦(l : V s→K)) ω
 have h:=(yI A.ῃ (yw π hπ Á)).trans
   (Ę (ZL A) (Ji A))
 let _ : Κ (ᾣ (ľ B)):=Ń _
 have Ã:=Ἧ (K:=K) (V:=ᾣ (ľ B))
 rw [←é,Ἰ] at Ã
 apply (ã).mp
 exact h.trans_eq Ã
lemma Ws {d s t : ℕ} (B : V d →+ V d →+ V s)
   (À : span K (range (ľ B : V d→V s))=⊤)
   (π : ä t→* ë B) (hπ : õ π)
   (R : ℕ) (Á : ∀M : Ĕ (î d) (î s) K,zz M (ľ B)→M.rank ≤ R) :
   ἦ π≤(s+1)*R :=
 (y0 B À π hπ).trans (VK (ľ B) À R Á)
section
variable {d r s : ℕ} {Q V : ê} [ð Q] [ð V] [ò Q] [ò V]
def vM {m : ℕ} (c : ὀ 2 m) : î (m*(m+1)/2) → ä m:=by
 let _:=Ń (Μ m)
 let _:=Ń (ϴ m)
 let À : Μ m ≃ î m:=ὼ (by rw [←é,J8])
 let Á : ϴ m ≃ î (m*(m+1)/2):=ὼ (by rw [←Nat.card_eq_fintype_card,← ZS];simp)
 exact fun j↦FreeGroup.freeGroupCongr À (ὁ c (Á.symm j))
def ßC {m : ℕ} (c : ὀ 2 m) : ἒ c ≃* Ď (vM c):=by
 let _:=Ń (Μ m)
 let _:=Ń (ϴ m)
 let À : Μ m ≃ î m:=ὼ (by rw [←é,J8])
 let Á : ϴ m ≃ î (m*(m+1)/2):=ὼ (by rw [←Nat.card_eq_fintype_card,← ZS];simp)
 have Â : range (vM c)=(FreeGroup.freeGroupCongr À) '' range (ὁ c):=by
   ext x
   constructor
   · rintro ⟨j,rfl⟩
     exact ⟨_,⟨Á.symm j,rfl⟩,rfl⟩
   · rintro ⟨_,⟨j,rfl⟩,rfl⟩
     exact ⟨Á j,by change (FreeGroup.freeGroupCongr À) (ὁ c (Á.symm (Á j)))=_; rw [Á.symm_apply_apply]⟩
 change _ ≃* PresentedGroup (range _)
 rw [Â]
 exact PresentedGroup.equivPresentedGroup _ À
lemma yn (À : card V=2^d) (Á : card Q=2^(d+s))
   (f : Q →* V) (Â : õ f) (hΦ : f.ker ≤ frattini Q) :
   ∃ R : î (d*(d+1)/2+s*d) → ä d,ĥ (Ď R ≃* Q):=by
 obtain ⟨c,g,Ç⟩:=JF Ι d V À
 let _:=XS (p:=2) (by decide) d c
 let R:=vM c
 let Ã:=ßC c
 let _:=ᾂ (ἒ c) Ã.toEquiv
 have Ä : card (ἒ c)=2^d :=
   ť (YI (by decide) d c) (À ▸ Ϛ g Ç)
 have Å : card (Ď R)=2^d:=(Ķ Ã.symm.toEquiv).trans Ä
 obtain ⟨a,v,È⟩:=Ko R Å (g.comp Ã.symm.toMonoidHom) (Ç.comp Ã.symm.surjective) À s Á f Â hΦ
 let _:=Q2 R s a
 have H : card (Ď (γ R a))=card Q:=by
   apply ť _ (Ϛ v È)
   simpa only [Å,Á,û] using W8 R s a
 let Æ:=ἃ v ((ύ v).2 ⟨È,H⟩)
 have h : ∃ R' : î (ὂ d (d*(d+1)/2) s) → ä d,ĥ (Ď R' ≃* Q):=⟨γ R a,⟨Æ⟩⟩
 rw [← 𝕀 d (d*(d+1)/2) s]
 exact h
end
section
variable {d s : ℕ} (R : ᾞ d s) (B : V d →+ V d →+ V s)
lemma Yx (À : card (ô (ë B))=2^s) :
   span K (range (ľ B : V d→V s))=⊤ := by
 let _:=ᾂ _ (ë.℈ B).symm
 let W:=span K (range (ľ B : V d→V s))
 let Á : Ċ (V s) →* ë B :=
   { toFun:=fun u↦ϗ B u.toAdd,map_one' := rfl,map_mul' := fun u v↦Wl B _ _ }
 let H:=W.toAddSubgroup.toSubgroup.map Á
 have Â : ô (ë B) ≤ H:=by
   apply (ı _).mpr
   rintro _ ⟨x,rfl⟩
   exact ⟨ofAdd (ľ B x.ñ),
     (Ἑ ⟨x.ñ,rfl⟩ : ľ B x.ñ∈W),(𝓃 B x).symm⟩
 let p:=ë.϶ B
 have Ã : H ≤ p.ker:=by rintro _ ⟨w,À,rfl⟩;rfl
 have Ä : card (ë B)=2^(d+s):=by simp [ë.ῄ,V,←Nat.pow_add]
 have hc' := ἢ Ι Ä (Ὤ d) p (Vs B)
 have eq:=𝕖 (Â.trans Ã) (by omega)
 apply eq_top_iff.mpr
 intro w _
 have Å:=Â (eq.ge (show ϗ B w∈p.ker from rfl))
 obtain ⟨u,Æ,Ç⟩:=Å
 have e : u.toAdd=w:=ó ë.ă Ç
 exact e ▸ Æ
lemma X7 {P Q : ê} [ð P] [ð Q] (e : P≃*Q) (m t : ℕ) :
   ο P m t=ο Q m t:=by
 have À {A C : ê} [ð A] [ð C] (e : A≃*C) :
     ο A m t⊆ο C m t:=by
   rintro v ⟨G,h,⟨f,Á,Â⟩,Ã⟩
   refine ⟨G,h,⟨e.toMonoidHom.comp f,e.surjective.comp Á,?_⟩,Ã⟩
   exact fun x Ä↦Â (e.injective ((show e (f x)=1 from Ä).trans e.map_one.symm))
 exact Set.Subset.antisymm (À e) (À e.symm)
lemma ßD (R : ᾞ d s) : ∃π : ä d→*R.ć,õ π := by
 obtain ⟨S,⟨e⟩⟩:=yn (Ὤ d) R.ė R.š R.Ĳ
   (R.὞ ▸ ᾎ R.ė)
 exact ⟨e.toMonoidHom.comp (Ϝ (range S)),e.surjective.comp (ℯ _)⟩
lemma jE (e : ë B≃*R.ć) :
   (∀t,0 < t→(ο R.ć (d+s) t).Nonempty→0 < Ŗ (ľ B)) ∧
   ∀ {t Δ : ℕ},10000 ≤ d → s ≤ d → 1000*Δ ≤ d+1000 → 2*(s+t) ≤ d+2*Δ+1 →
     let w:=t-(d/2-1000)
     let U:=2*Δ+12
     (ο R.ć (d+s) t).ncard ≤
       (d+3)^t*2^(t*(ĝ d s+(s+1)*Ŗ (ľ B))+(2*s+1)*w*(s+w)+50*U*(U+1)):=by
 let _:=ᾂ R.ć e.symm.toEquiv
 have À:=Ķ (e.subgroupMap (ô _)).toEquiv
 change card (ô (ë B))=card ((ô _).map e.toMonoidHom) at À
 rw [ŝ e.toMonoidHom e.surjective,R.⅋] at À
 have Á:=Yx B À
 have Â : ø (ë B)=⊥ := by
   apply ᾿.mpr
   intro x Æ
   have h:=Ὧ e.toMonoidHom e.surjective ⟨x,Æ,rfl⟩
   rw [R.℃] at h
   exact ὗ.mpr (e.injective ((ὗ.mp h).trans e.map_one.symm))
 let M : ᾞ d s:=⟨Ϯ (ë B),((Ķ e.toEquiv).trans R.ė),ë.϶ B,Vs B,
   (𝓄 B Á).symm,Â,À⟩
 obtain ⟨π,hπ⟩:=ßD M
 have Ã:=Ws B Á π hπ (Ŗ (ľ B)) (fun _ h↦h.XF)
 have Ä (t : ℕ) : ο M.ć (d+s) t=ο R.ć (d+s) t:=X7 e _ _
 constructor
 · rintro (_|j) Ç È
   · omega
   · by_contra! h
     have Å : ἦ π=0:=by rw [𝔍 h,Nat.mul_zero] at Ã;exact 𝔍 Ã
     rw [←Ä,Xg M π hπ Å] at È
     exact Set.not_nonempty_empty È
 · intro t Δ É Ê hΔ Ç
   rw [←Ä]
   apply (ßw M π hπ É Ê hΔ Ç).trans
   gcongr <;> first | exact Ã | decide
end
section
open CategoryTheory Filter
lemma Xm {n : ℕ} {a b : Ĺ n}
   (e : Ė a ≃* Ė b) : a=b:=by
 apply ö
 rw [← a.2.choose_spec.2,← b.2.choose_spec.2]
 exact Ᾰ ⟨InducedCategory.isoMk (F:=ᾀ)
   (MulEquiv.toGrpIso (X:=(Ė a).toGrp) (Y:=(Ė b).toGrp) e)⟩
lemma ßE (d s : ℕ) : card (P d s)=2^(s*ę d):=by
 have À : card (Ζ d)=ę d:=by
   rw [Ζ,᾽,ῐ,Ĭ]
   unfold ę
   omega
 rw [P,Ņ,À,V,Ņ,
   Ĭ,Ĩ,← ŀ]
lemma Jw (m d : ℕ) (hdm : d ≤ m) :
   ({c : Ĺ (2^m) | ø (Ė c) = ⊥ ∧
     (frattini (Ė c)).index=2^d}).ncard ≤ 2^((m - d)*ę d):=by
 let S : Ŝ (Ĺ (2^m)):={c | ø (Ė c) = ⊥ ∧
   (frattini (Ė c)).index=2^d}
 have À (c : S) : ∃ a : P d (m - d),
     ĥ (G a ≃* Ė c.1):=by
   let P:=Ė c.1
   let K:=ø P
   have Á:=Ὀ c.1
   have Â : K = ⊥ := c.2.1
   have Ã:=c.2.2
   let Ä:=(𝓊 Â).trans QuotientGroup.quotientBot
   have Å:=(Ķ Ä.toEquiv).trans Á
   have Æ : card (frattini P)=2^(m - d):=by
     have Ç:=(frattini P).index_mul_card
     rw [Ã,Á,show m=d+(m - d) by omega,û] at Ç
     exact 𝔇 (ź d) Ç
   have È : Function.Injective (ą K):=by
     rw [← MonoidHom.ker_eq_bot_iff,Ŀ,Â]
   have É : card (frattini (P ⧸ K))=2^(m - d):=by
     rw [ϒ Å,
       ← ŝ (ą K) (ď K),
       ← Ķ (Subgroup.equivMapOfInjective (ô P) (ą K) È).toEquiv,
       ← ϒ Á]
     exact Æ
   obtain ⟨B,⟨Î⟩⟩:=kA Á Ã É
   exact ⟨Ϸ B+ϸ B,⟨(jg B).symm.trans (Î.trans Ä)⟩⟩
 let f (c : S) : P d (m - d):=(À c).choose
 have Ê : è f:=by
   intro a b Í
   obtain ⟨Ï⟩:=(À a).choose_spec
   obtain ⟨Ð⟩:=(À b).choose_spec
   have Ë : G (f a) ≃* G (f b):=Í ▸ MulEquiv.refl _
   exact ö (Xm (Ï.symm.trans (Ë.trans Ð)))
 have Ì:=Ę f Ê
 rw [὾,ßE] at Ì
 exact Ì
lemma Kl {m d : ℕ} (À : d ≤ m) : 27*((m-d)*ę d) ≤ 2*m^3+4*m^2 := by
  suffices 27*(m-d)*(d^2+d) ≤ 4*m^3+8*m^2 by
    have : 2*(27*((m-d)*ę d)) = 27*(m-d)*(d^2+d) := by rw [show 2*(27*((m-d)*ę d))=27*(m-d)*(2*ę d) by ring, (῜ d)]
    omega
  zify [À]; nlinarith [Ἃ (3*(d:ℤ)-2*m), Ἃ (2*(d:ℤ)-m), Γ (Ἃ (3*(d:ℤ)-2*m)) (show (0:ℤ)≤3*d+m by positivity)]
lemma VE (m : ℕ) :
   ({c : Ĺ (2^m) | ø (Ė c) = ⊥}).ncard^27 ≤
     2^(2*m^3+4*m^2+27*m):=by
 let À : Ŝ (Ĺ (2^m)):={c | ø (Ė c) = ⊥}
 let S (d : î (m+1)) : Ŝ (Ĺ (2^m)) :=
   {c | ø (Ė c) = ⊥ ∧ (frattini (Ė c)).index=2^d.1}
 have Á (c : À) : ∃ d : î (m+1),c.1 ∈ S d:=by
   obtain ⟨d,Ë⟩:=((Α (Ὀ c.1)).to_quotient (frattini (Ė c.1))).exists_card_eq
   change (frattini (Ė c.1)).index=2^d at Ë
   have Â : 2^d ≤ 2^m:=by
     have Ã:=(frattini (Ė c.1)).index_mul_card
     rw [Ë,Ὀ c.1] at Ã
     exact Ᾱ (ź m) ⟨_,Ã.symm⟩
   have h8:=(ã).mp Â
   exact ⟨⟨d,by omega⟩,c.2,Ë⟩
 let g (c : À) : (d : î (m+1)) × S d:=⟨(Á c).choose,⟨c.1,(Á c).choose_spec⟩⟩
 have Ä : è g:=fun a b Î ↦
   ö (ó (fun z : (d : î (m+1)) × S d↦z.2.val) Î)
 have Â : À.ncard ≤ ∑ d : î (m+1),(S d).ncard:=by
   have Å:=Ę g Ä
   rw [὾,ϭ] at Å
   simpa only [὾] using Å
 obtain ⟨Ì,_,Í⟩:=𝔉 (univ : į (î (m+1)))
   (fun d↦(S d).ncard) 𝓖
 have Æ : À.ncard ≤ (m+1)*(S Ì).ncard:=by
   have Ç:=𝔈 univ (fun d↦(S d).ncard) ((S Ì).ncard) Í
   simpa only [Ϟ,ϟ,἞] using Â.trans Ç
 have È:=Nat.lt_succ_iff.mp Ì.isLt
 have É : (S Ì).ncard^27 ≤ 2^(2*m^3+4*m^2):=by
   calc (S Ì).ncard^27 ≤ (2^((m - Ì.1)*ę Ì.1))^27 :=
         ž (Jw m Ì.1 È) 27
     _=2^(27*((m - Ì.1)*ę Ì.1)):=by rw [← ŀ,ř]
     _ ≤ 2^(2*m^3+4*m^2):=ß (Kl È)
 have Ê : (m+1)^27 ≤ 2^(27*m):=by
   calc (m+1)^27 ≤ (2^m)^27:=ž ῴ 27
     _=2^(27*m):=by rw [← ŀ,ř]
 calc À.ncard^27 ≤ ((m+1)*(S Ì).ncard)^27:=ž Æ 27
   _=(m+1)^27*(S Ì).ncard^27:=῾ ..
   _ ≤ 2^(27*m)*2^(2*m^3+4*m^2):=ġ Ê É
   _=2^(2*m^3+4*m^2+27*m):=by rw [← û,Ό]
lemma VI {d s t r : ℕ} (hd : 10000 ≤ d) (hr : 1 ≤ r) (hrs : r ≤ s) (hst : 100*(s+t) ≤ 51*d) :
    s*ę d+r*(d+s)+t*(ĝ d s+(s+1)*r) ≤ (s+t)*ę d+r*((d-r)*(d-r-1)/2) := by
  have h1 : 2*(d+s+t*(s+1)) ≤ (d-r)*(d-r-1) := by
    refine le_trans ?_ (ġ (by omega : d-s ≤ d-r) (by omega : d-s-1 ≤ d-r-1))
    zify [show s ≤ d by omega, show 1 ≤ d-s by omega]
    have : 100*(((d:ℤ)-s)*(d-s-1)-2*(d+s+t*(s+1))) = 3*(10*(s:ℤ)-5*d)^2+d*(25*d-2*s-600)+2*s*(51*d-100*(s+t))+100*(3*d-s-2*t) := by ring
    nlinarith [Ἃ (10*(s:ℤ)-5*d)]
  have À : d+s+t*(s+1) ≤ (d-r)*(d-r-1)/2 := (` (by decide)).mpr (by linarith)
  have Á : ĝ d s ≤ ę d := by have := ZD d; unfold ĝ ę at *; omega
  nlinarith [ċ r À, ċ t Á]
lemma Q3 {d s t r : ℕ} (À : 10000 ≤ d) (Á : 1 ≤ r) (Â : r ≤ s)
   (Ã : 100*(s+t) ≤ 51*d) (S : į (ῖ d s))
   (Ä : ∀ o ∈ S,Ŗ o.out=r) :
   S.card*2^(t*(ĝ d s+(s+1)*r)) ≤ 2^((s+t)*ę d):=by
 let Å:={F : Q d s // ∃ M : ῞ d s,M.rank=r ∧ zz M F}
 let f (o : S) : Å :=
   ⟨o.1.out,by
     obtain ⟨M,Ê,Ë⟩:=yA o.1.out
     exact ⟨M,Ë.trans (Ä o.1 o.2),Ê⟩⟩
 have Æ : è f:=by
   intro a b É
   have h : a.1.out=b.1.out:=ó Ĝ É
   apply ö
   rw [← 𝔦 a.1,← 𝔦 b.1,h]
 have Ç : S.card ≤ card Å:=by
   have h:=Ę f Æ
   rwa [é,῵] at h
 have È:=(đ _ Ç).trans (Xo d s r)
 apply ῭ (c:=2^(r*((d - r)*(d - r - 1) / 2))) _ (ź _)
 calc S.card*2^(t*(ĝ d s+(s+1)*r))*2^(r*((d - r)*(d - r - 1) / 2))
     = (S.card*2^(r*((d - r)*(d - r - 1) / 2)))*2^(t*(ĝ d s+(s+1)*r)):=by ring
   _ ≤ 2^(s*ę d+r*(d+s))*2^(t*(ĝ d s+(s+1)*r)) :=
       đ _ È
   _=2^(s*ę d+r*(d+s)+t*(ĝ d s+(s+1)*r)):=(û ..).symm
   _ ≤ 2^((s+t)*ę d+r*((d - r)*(d - r - 1) / 2)) :=
       ß (VI À Á Â Ã)
   _=2^((s+t)*ę d)*2^(r*((d - r)*(d - r - 1) / 2)):=û ..
lemma Zj {d s t : ℕ} (À : 10000 ≤ d) (Á : 0 < t)
   (Â : Ū (d+s+t) d) :
   card (Η (d+s+t) d s) ≤
     d*(d+3)^t*2^(ϕ d s t+(s+t)*ę d):=by
 have Ã : 1000*ἔ d s t ≤ d+1000:=by
   unfold Ū at Â; unfold ἔ; omega
 have Ä : 2*(s+t) ≤ d+2*ἔ d s t+1:=by
   unfold Ū at Â; unfold ἔ; omega
 have Å : s ≤ d:=by
   unfold Ū at Â; omega
 have Æ : 100*(s+t) ≤ 51*d:=by
   unfold Ū at Â; omega
 let T:=(univ : į (Η (d+s+t) d s)).image Χ
 have Ç : card (Η (d+s+t) d s) =
     ∑ o ∈ T,(univ.filter (fun y : Η (d+s+t) d s↦Χ y=o)).card:=by
   rw [é,← Ϟ,𝕩]
   rw [← 𝕒 (fun x Ñ↦Finset.mem_image_of_mem Χ Ñ)]
   apply 𝔢 rfl
   intro o _
   rw [𝕩]
 have È (o : ῖ d s) (Ò : o ∈ T) :
     (univ.filter (fun y : Η (d+s+t) d s↦Χ y=o)).card ≤
       ((d+3)^t*2^ϕ d s t) *
         2^(t*(ĝ d s+(s+1)*Ŗ o.out)):=by
   obtain ⟨x,_,rfl⟩:=Ἔ.mp Ò
   let M:=Ϙ x
   have É:=(jE M.Ě M.Ć M.Ὗ).2 À Å Ã Ä
   dsimp at É
   have Ê:=(XN (t:=t) rfl x).trans (by
     simpa only [ϕ,ῶ,M] using É)
   rw [← kG x] at Ê
   calc _ ≤ (d+3)^t*2^(t*(ĝ d s+(s+1)*Ŗ (Χ x).out)+ϕ d s t):=Ê
     _=((d+3)^t*2^ϕ d s t)*2^(t*(ĝ d s+(s+1)*Ŗ (Χ x).out)):=by
         rw [û]; ring
 have Ë (o : ῖ d s) (Ò : o ∈ T) : Ŗ o.out ∈ Icc 1 s:=by
   obtain ⟨x,_,rfl⟩:=Ἔ.mp Ò
   have Ì : 0 < Ŗ (Χ x).out:=by
     rw [kG x]
     let M:=Ϙ x
     exact (jE M.Ě M.Ć M.Ὗ).1 t Á ⟨x.1.val,QI rfl x x rfl⟩
   obtain ⟨P,_,Ð⟩:=yA (Χ x).out
   exact Finset.mem_Icc.mpr ⟨Ì,Ð.ge.trans P.rank_le_width⟩
 have Í : ∑ o ∈ T,2^(t*(ĝ d s+(s+1)*Ŗ o.out)) ≤ d*2^((s+t)*ę d):=by
   rw [← 𝕒 Ë]
   have Î (r : ℕ) (hr : r ∈ Icc 1 s) :
       ∑ o ∈ T.filter (fun o↦Ŗ o.out=r),
         2^(t*(ĝ d s+(s+1)*Ŗ o.out)) ≤ 2^((s+t)*ę d):=by
     have Ï : ∑ o ∈ T.filter (fun o↦Ŗ o.out=r),
         2^(t*(ĝ d s+(s+1)*Ŗ o.out)) =
         (T.filter (fun o↦Ŗ o.out=r)).card*2^(t*(ĝ d s+(s+1)*r)):=by
       rw [𝔢 rfl (fun o Ò↦by rw [(Ω.mp Ò).2])]
       simp
     rw [Ï]
     exact Q3 À (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 Æ _
       (fun o Ò↦(Ω.mp Ò).2)
   calc _ ≤ ∑ _r ∈ Icc 1 s,2^((s+t)*ę d):=ϝ Î
     _=(Icc 1 s).card*2^((s+t)*ę d):=by simp
     _ ≤ d*2^((s+t)*ę d):=ἳ _ (by rw [Nat.card_Icc]; omega)
 rw [Ç]
 calc _ ≤ ∑ o ∈ T,((d+3)^t*2^ϕ d s t) *
           2^(t*(ĝ d s+(s+1)*Ŗ o.out)):=ϝ È
   _=((d+3)^t*2^ϕ d s t) *
         ∑ o ∈ T,2^(t*(ĝ d s+(s+1)*Ŗ o.out)):=(Finset.mul_sum ..).symm
   _ ≤ ((d+3)^t*2^ϕ d s t)*(d*2^((s+t)*ę d)) :=
       ċ _ Í
   _=d*(d+3)^t*2^(ϕ d s t+(s+t)*ę d):=by rw [û]; ring
lemma y7 {d s t : ℕ} (À : 10000000 ≤ d) (Á : Ū (d+s+t) d) :
    (d*(d+3)^t*2^(ϕ d s t+(s+t)*ę d))^27 ≤ 2^(2*(d+s+t)^3+100*(d+s+t)^2) := by
  have Â : s+t ≤ d := by unfold Ū at Á; omega
  have Ã : (d+3)^t ≤ 2^(d^2) := by
    have Ä : d+3 ≤ 2^d := by
      have Å : 3 ≤ d := by omega
      clear Á Â À
      induction d, Å using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [ϊ]; omega
    calc (d+3)^t ≤ (2^d)^t := ž Ä t
      _ = 2^(d*t) := (ŀ ..).symm
      _ ≤ 2^(d^2) := ß (by rw [sq]; exact ċ d (by omega))
  have Æ : d*(d+3)^t*2^(ϕ d s t+(s+t)*ę d) ≤ 2^(d+d^2+ϕ d s t+(s+t)*ę d) := by
    calc _ ≤ 2^d*2^(d^2)*2^(ϕ d s t+(s+t)*ę d) := đ _ (ġ ῴ.le Ã)
      _ = _ := by simp only [← û, add_assoc]
  refine (ž Æ 27).trans ?_
  rw [← ŀ, ὜]
  refine ß ?_
  have Ç := Ww (d:=d) (s:=s) (t:=t) (by omega); dsimp at Ç
  set z := s+t; set Δ := ἔ d s t
  suffices hN : 54*(d+d^2)+54*(3*(Δ+1001)^3+50*(2*Δ+12)*(2*Δ+13))+27*z*(d^2+d) ≤ 4*(d+z)^3+200*(d+z)^2 by
    have : 2*(27*(z*ę d)) = 27*z*(d^2+d) := by rw [show 2*(27*(z*ę d))=27*z*(2*ę d) by ring, (῜ d)]
    have : d+s+t = d+z := by omega
    rw [this]; nlinarith
  have h5 : 54*((d:ℤ)+d^2)+27*d*z ≤ 100*((d:ℤ)+z)^2 := by zify at À Â; nlinarith
  have hi : 4*((d:ℤ)+z)^3-27*z*((d:ℤ)^2+d) = (2*(z:ℤ)-d)^2*(z+4*d)-27*d*z := by ring
  by_cases hle : z ≤ d/2
  · have hΔ : Δ = 0 := by dsimp [Δ, ἔ, z]; omega
    rw [hΔ]; zify at À; nlinarith [Γ (Ἃ (2*(z:ℤ)-d)) (show (0:ℤ)≤z+4*d by positivity)]
  · have È : 500*(2*z-d) ≤ d := by unfold Ū at Á; omega
    have hΔ2 : 2*Δ ≤ (2*z-d)+1 := by dsimp [Δ, ἔ, z]; omega
    have É : d ≤ 2*z := by omega
    zify [É] at À Â È hΔ2 ⊢
    set u : ℤ := 2*z-d
    have h1 : (2*(Δ:ℤ)+2002)^3 ≤ (u+2003)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : (u+2003)^3 ≤ 4*u^3+4*2003^3 := by nlinarith [Γ (Ἃ (u-2003)) (show (0:ℤ)≤u+2003 by linarith)]
    have Å : 648*u^3 ≤ 8*u^2*(z+4*d) := by nlinarith [𝕟 È (Ἃ u)]
    have h6 : 21600*(2*(Δ:ℤ)+12)*(2*Δ+13) ≤ 2*(d:ℤ)^2 := by nlinarith
    nlinarith [Ἃ u]
lemma VC {m : ℕ} (c : Ĺ (2^m)) (À : ø (Ė c) ≠ ⊥) :
   ∃ d s t,d=ό c ∧ 0 < t ∧ d+s+t=m ∧
     (frattini (Ė c)).index=2^d ∧
     card (frattini (Ė c ⧸ ø (Ė c)))=2^s:=by
 let P:=Ė c
 let K:=ø P
 let Y:=P ⧸ K
 have Á:=Α (Ὀ c)
 obtain ⟨d,Å⟩:=(Á.to_quotient (frattini P)).exists_card_eq
 change (frattini P).index=2^d at Å
 obtain ⟨s,Æ⟩:=((Á.to_quotient K).to_subgroup (frattini Y)).exists_card_eq
 obtain ⟨t,Ç⟩:=(Á.to_subgroup K).exists_card_eq
 obtain ⟨B,⟨e⟩⟩:=kA (Ὀ c) Å Æ
 have Â : card Y=2^(d+s):=by
   rw [← Ķ e.toEquiv,ë.ῄ,û,Ņ,Ĭ,
     Ņ,Ĭ,Ĩ]
 change card K=2^t at Ç
 have Ã:=K.one_lt_card_iff_ne_bot.mpr À
 have Ä:=K.card_eq_card_quotient_mul_card_subgroup
 change card P=card Y*card K at Ä
 rw [Ὀ c,Â,Ç,← û] at Ä
 exact ⟨d,s,t,by unfold ό; rw [Å,𝔵 æ],
   Nat.pos_of_ne_zero (by rintro rfl; rw [Ç] at Ã; norm_num at Ã),
   (ᾮ æ Ä).symm,Å,Æ⟩
lemma QG {m : ℕ} (hm : 20000000 ≤ m) :
   ({c : Ĺ (2^m) | Ū m (ό c) ∧
     ø (Ė c) ≠ ⊥}).ncard^27 ≤
     2^(2*m^3+100*m^2+54*m):=by
 let À : Ŝ (Ĺ (2^m)):={c | Ū m (ό c) ∧
   ø (Ė c) ≠ ⊥}
 let Á (i : î (m+1) × î (m+1)) :=
   {x : Η m i.1.val i.2.val // i.1.val+i.2.val < m ∧ Ū m i.1.val}
 have Â (c : À) : ∃ i : î (m+1) × î (m+1),
     (i.1.val+i.2.val < m ∧ Ū m i.1.val) ∧
     ((frattini (Ė c.1)).index=2^i.1.val ∧
       card (frattini (Ė c.1 ⧸ ø (Ė c.1)))=2^i.2.val):=by
   obtain ⟨d,s,t,Ï,É,Å,Ð,Æ⟩:=VC c.1 c.2.2
   exact ⟨(⟨d,by omega⟩,⟨s,by omega⟩),⟨by dsimp; omega,by dsimp; exact Ï ▸ c.2.1⟩,Ð,Æ⟩
 let f (c : À) : (i : î (m+1) × î (m+1)) × Á i :=
   ⟨(Â c).choose,⟨⟨c.1,(Â c).choose_spec.2⟩,(Â c).choose_spec.1⟩⟩
 have Ã : è f:=fun a b Ó ↦
   ö (ó (fun z : (i : î (m+1) × î (m+1)) × Á i↦z.2.val.1) Ó)
 have Ä : À.ncard ≤ ∑ i : î (m+1) × î (m+1),card (Á i):=by
   have h:=Ę f Ã
   rwa [὾,ϭ] at h
 obtain ⟨Ñ,_,Ò⟩:=𝔉 (univ : į (î (m+1) × î (m+1)))
   (fun i↦card (Á i)) 𝓖
 have Å : À.ncard ≤ (m+1)^2*card (Á Ñ):=by
   have Æ:=𝔈 univ (fun i↦card (Á i)) (card (Á Ñ)) Ò
   rw [Ϟ,Fintype.card_prod,ϟ,἞,← sq] at Æ
   exact Ä.trans Æ
 have Ç : card (Á Ñ)^27 ≤ 2^(2*m^3+100*m^2):=by
   by_cases hact : Ñ.1.val+Ñ.2.val < m ∧ Ū m Ñ.1.val
   · let d:=Ñ.1.val
     let s:=Ñ.2.val
     let t:=m - (d+s)
     have È : d+s+t=m:=by dsimp [t]; omega
     have É : 0 < t:=by dsimp [t]; omega
     have Ê : 10000000 ≤ d:=by
       have he:=hact.2.1
       omega
     have Ë : card (Á Ñ) ≤ card (Η (d+s+t) d s):=by
       rw [È]
       exact Ę Ĝ ῰
     have hh' : Ū (d+s+t) d:=by rw [È]; exact hact.2
     have Ì:=Zj (by omega : 10000 ≤ d) É hh'
     have Í:=y7 Ê hh'
     rw [È] at Í
     exact (ž (Ë.trans Ì) 27).trans Í
   · have : Ἱ (Á Ñ):=⟨fun z↦hact z.2⟩
     simp
 have Î : ((m+1)^2)^27 ≤ 2^(54*m):=by
   calc ((m+1)^2)^27 ≤ ((2^m)^2)^27 :=
         ž (ž ῴ 2) 27
     _=2^(54*m):=by rw [← ŀ,← ŀ]; congr 1; ring
 calc À.ncard^27 ≤ ((m+1)^2*card (Á Ñ))^27:=ž Å 27
   _=((m+1)^2)^27*card (Á Ñ)^27:=῾ ..
   _ ≤ 2^(54*m)*2^(2*m^3+100*m^2):=ġ Î Ç
   _=2^(2*m^3+100*m^2+54*m):=by rw [← û,Ό]
lemma Qw : ∀ᶠ m : ℕ in Filter.atTop,
    ({c : Ĺ (2^m) | Ū m (ό c)} : Ŝ (Ĺ (2^m))).ncard^27 ≤ 2^(2*m^3+216*(m+1)^2) := by
  refine eventually_atTop.mpr ⟨20000000, fun m Ä ↦ ?_⟩
  let C : Ŝ (Ĺ (2^m)) := {c | Ū m (ό c)}
  let À : Ŝ (Ĺ (2^m)) := {c | ø (Ė c) = ⊥}
  let Á : Ŝ (Ĺ (2^m)) := {c | Ū m (ό c) ∧ ø (Ė c) ≠ ⊥}
  have h5 : C.ncard ≤ À.ncard + Á.ncard :=
    (𝖒 (fun c Å ↦ by by_cases h : ø (Ė c) = ⊥; exact Or.inl h; exact Or.inr ⟨Å, h⟩) (Set.toFinite _)).trans (𝖓 À Á)
  have h0 := (VE m).trans (ß (by nlinarith : 2*m^3+4*m^2+27*m ≤ 2*m^3+100*m^2+54*m))
  have h1 := QG Ä
  let v := max À.ncard Á.ncard
  have Â : v^27 ≤ 2^(2*m^3+100*m^2+54*m) := by
    grind
  have Ã : C.ncard ≤ 2*v := by have := le_max_left À.ncard Á.ncard; have := le_max_right À.ncard Á.ncard; omega
  calc C.ncard^27 ≤ (2*v)^27 := ž Ã 27
    _ = 2^27*v^27 := ῾ ..
    _ ≤ 2^27*2^(2*m^3+100*m^2+54*m) := ċ _ Â
    _ = 2^(2*m^3+100*m^2+54*m+27) := by rw [← û]; ring_nf
    _ ≤ _ := ß (by nlinarith [Ὓ m])
end
lemma 𝖗 (r : ℕ) : card (ŧ r)=2^r-1:=by
 rw [é,𝓏]
 simp
section
open CategoryTheory
instance (d r j : ℕ) : ò (Ϧ d r j):=by
 induction j with
 | zero=>exact inferInstanceAs (ò Unit)
 | succ j ih=>exact inferInstanceAs (ò (Ϧ d r j × ŧ (ὂ d r j)))
lemma Jj (d r j : ℕ) :
   card (Ϧ d r j) = ∏ i ∈ ϯ j,(2^(r+i*d)-1):=by
 induction j with
 | zero=>simp [Ϧ]
 | succ j À =>
   change card (Ϧ d r j × ŧ (ὂ d r j))=_
   rw [Š,À,𝖗,𝕀,𝔋]
variable {d r m : ℕ} {Q G : ê} [ð Q] [ð G] [ò Q] [ò G]
def ℟ (m j : ℕ) (Q : ê) [ð Q] : Ŝ (⅍ (isIsomorphicSetoid ĵ)) :=
 {x | ∃ G : ĵ,card G=2^(m+j) ∧
   (∃ f : G →* Q,õ f ∧ f.ker ≤ frattini G) ∧ Quotient.mk _ G=x}
end
section
variable {q n s : ℕ} {G : Type*} [ð G]
abbrev ĳ (G : Type*) [ð G]:=(⊤ : Ā G).lowerCentralSeries 2
def 𝓲 (x y z : G) : ĳ G :=
 ⟨⁅⁅x,y⁆,z⁆,ὑ
   (ὑ (Ϭ x) (Ϭ y)) (Ϭ z)⟩
end
section
variable {G : Type*} [ð G]
lemma Qy (N : Ā G) [N.Normal] (h : ∀ x y z : G,⁅⁅x,y⁆,z⁆ ∈ N) :
   ĳ G ≤ N:=by
 let f:=ą N
 have À : õ f:=ď _
 have Á : ⁅(⊤ : Ā (G ⧸ N)),⊤⁆ ≤ center (G ⧸ N):=by
   refine ΅.mpr ?_
   intro x _ y _
   obtain ⟨a,rfl⟩:=À x
   obtain ⟨b,rfl⟩:=À y
   apply á
   intro z
   obtain ⟨c,rfl⟩:=À z
   apply Eq.symm
   apply ŏ.mp
   rw [← ŋ f,← ŋ f]
   exact (ī _).mpr (h _ _ _)
 have Â:=Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr Á
 have Ã:=(Ὥ f À 2).trans Â
 exact (ἱ (ĳ G)).mp Ã |>.trans (by rw [Ŀ])
def ş (w : þ G) (x : G) : ĳ G :=
 ⟨⁅(w:G),x⁆,ὑ w.2 (Ϭ x)⟩
lemma wZ {w : G} (h : w ∈ center G) (x : G) :
 x*w*x⁻¹ = w:=by rw [à h x,Ź]
lemma Xz (À : ĳ G ≤ center G) (a b : þ G) (x : G) :
   ş (a*b) x=ş a x*ş b x:=by
 apply ö
 change ⁅(a:G)*b,x⁆ = ⁅(a:G),x⁆ * ⁅(b:G),x⁆
 have Á : ⁅(b:G),x⁆ ∈ center G:=À (ş b x).2
 rw [Ῠ,wZ Á]
 exact à (À (ş a x).2) _
lemma Q1 (À : ĳ G ≤ center G) (a : þ G) (x y : G) :
   ş a (x*y)=ş a x*ş a y:=by
 apply ö
 change ⁅(a:G),x*y⁆ = ⁅(a:G),x⁆ * ⁅(a:G),y⁆
 have Á : ⁅(a:G),y⁆ ∈ center G:=À (ş a y).2
 rw [ῧ,mul_assoc ⁅(a:G),x⁆ x,mul_assoc ⁅(a:G),x⁆,wZ Á]
def YG (À : ĳ G ≤ center G) (Á : ĳ G →* Ċ ï) :
   þ G →* (G →* Ċ ï) where
 toFun a :=
   { toFun x:=Á (ş a x)
     map_one' := by rw [show ş a 1=1 by apply Ť; exact 𝔃 _]; exact Á.map_one
     map_mul' x y:=by rw [Q1 À,ù] }
 map_one' := by
   apply ń
   intro x
   change Á (ş 1 x)=1
   rw [show ş 1 x=1 by apply Ť; exact 𝕝 _,map_one]
 map_mul' a b:=by
   apply ń
   intro x
   change Á (ş (a*b) x)=Á (ş a x)*Á (ş b x)
   rw [Xz À,ù]
end
section
variable {E Q : Type*} [ð E] [ð Q]
def Ἣ (f : E →* Q) (À : õ f) : þ E →* þ Q :=
 (f.comp (þ E).subtype).codRestrict _ (fun w↦(Ὥ f À 1).le (show f w.1 ∈ (þ E).map f from ⟨w.1,w.2,rfl⟩))
lemma ZE (f : E →* Q) (À : õ f) :
   õ (Ἣ f À):=by
 intro w
 have h : w.1 ∈ (þ E).map f:=(Ὥ f À 1).symm ▸ w.2
 obtain ⟨v,Á,Â⟩:=h
 exact ⟨⟨v,Á⟩,ö Â⟩
lemma X4 (f : E →* Q) (À : õ f) (x y : E) :
   Ἣ f À (ĕ x y)=ĕ (f x) (f y) :=
 ö (ŋ f x y)
end
abbrev ℠ (G : Type*) [ð G]:=(⊤ : Ā G).lowerCentralSeries 2
lemma YF {G : Type*} [ð G] :
   ℠ G = ⊥ ↔ commutator G ≤ center G:=by
 change ⁅commutator G,(⊤ : Ā G)⁆ = ⊥ ↔ _
 rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
 simp [Subgroup.centralizer_univ]
lemma yY (G : Type*) [ð G] :
   commutator (G ⧸ ℠ G) ≤ center (G ⧸ ℠ G):=by
 apply YF.mp
 let q:=ą (℠ G)
 have À : (⊤ : Ā G).map q = ⊤ := by
   rw [←ϛ,ϫ]
   exact ď _
 have Á:=(⊤ : Ā G).map_lowerCentralSeries q 2
 rw [À] at Á
 change (⊤ : Ā (G ⧸ ℠ G)).lowerCentralSeries 2 = ⊥
 rw [← Á]
 exact (ἱ _).mpr (by rw [Ŀ])
def ů {G : Type*} [ð G] {d : ℕ} (N : Ā G) (x : î d → G) : Ā G :=
 N ⊔ closure (range x)
lemma Xu {G : Type*} [ð G] [ò G] {d : ℕ} (N : Ā G) [N.Normal]
   (x : î d → G) (n : î d → ℕ) (À : ∀ i,0 < n i) (Á : ∀ i,x i^n i ∈ N) (hcomm : ∀ i j,⁅x i,x j⁆ ∈ N) :
   card (ů N x) ≤ (∏ i,n i)*card N:=by
 let π := ą N
 let S:=ů N x
 let f := π.comp S.subtype
 let H (i : î d):=zpowers (π (x i))
 have Â {g : G} (h : g ∈ N) : π g=1:=(ī _).mpr h
 have Ã : Pairwise fun i j ↦ ∀ z w : G ⧸ N,z ∈ H i → w ∈ H j → Commute z w:=by
   intro i j _ z w É Ê
   obtain ⟨m,rfl⟩:=É
   obtain ⟨n,rfl⟩:=Ê
   have Ä : Commute (π (x i)) (π (x j)) :=
     ŏ.mp <| (ŋ π _ _).symm.trans (Â (hcomm i j))
   exact Ä.zpow_zpow _ _
 let p:=Subgroup.noncommPiCoprod Ã
 have Å : S ≤ p.range.comap π := by
   apply sup_le
   · intro z É
     change π z ∈ p.range
     rw [Â É]
     exact p.range.one_mem
   · rw [ı]
     rintro _ ⟨i,rfl⟩
     rw [show p.range = ⨆ i,H i from Subgroup.noncommPiCoprod_range]
     exact (le_iSup H i) (ℷ _)
 have Æ : f.range ≤ p.range:=by
   rintro z ⟨w,rfl⟩
   exact Å w.2
 have Ç : card p.range ≤ ∏ i,n i:=by
   apply (Ϛ _ p.rangeRestrict_surjective).trans
   rw [ῼ]
   apply ᾰ
   intro i _
   rw [Ἕ]
   apply Ᾱ (À i)
   exact 𝕥 <| (Ϗ π _ _).symm.trans (Â (Á i))
 have È : card f.ker ≤ card N:=by
   let m (z : f.ker) : N:=⟨z.1.val,(ī _).mp z.2⟩
   apply Ę m
   intro z w Ê
   apply ö
   exact ö (ó (fun q : N↦q.1) Ê)
 rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
   Ķ (QuotientGroup.quotientKerEquivRange f).toEquiv]
 apply ġ _ È
 exact (Ę _ (ℰ Æ)).trans Ç
lemma Q8 {G J : Type*} [ð G] [ð J] {d : ℕ}
   (N : Ā G) (x : î d → G) (f : G →* J) :
   (ů N x).map f=ů (N.map f) (fun i↦f (x i)):=by
 rw [ů,ů,𝓢,Ŭ,← Β]
 rfl
abbrev Ὃ (d : ℕ):=(i : î d) × î i.1
def Ὄ {d : ℕ} (p : Ὃ d) : î d:=⟨p.2.val,p.2.isLt.trans p.1.isLt⟩
section
def Ὅ (P : ê) [ð P] (N : ℕ) := ∀ (Y : ê) [ð Y] [ò Y],
 ϰ 2 Y → ∀ f : P →* Y,õ f → card Y ≤ N
variable {d r m N : ℕ} {P : ê} [ð P]
lemma JC (R : î r → ä d) (À : Ὅ (Ď R) N) (c : ŧ r) :
   Ὅ (Ď (ἀ R c)) (N*2):=by
 intro Y _ _ Å h Æ
 let f:=h.comp (QR R c)
 have Á:=Æ.comp (v6 R c)
 let u:=f (z R c.1)
 have Â : u ∈ center Y:=by
   apply á
   intro y
   obtain ⟨w,rfl⟩:=Á y
   exact (ù f _ _).symm.trans ((ó f (à (Wk R c.1) w)).trans (ù f _ _))
 let Z:=zpowers u
 let _:=ᾕ u Â
 have Ã : card Z ≤ 2:=by
   rw [show card Z=orderOf u by exact Ἕ _]
   apply orderOf_le_of_pow_eq_one (by decide)
   exact (Ϗ f _ _).symm.trans ((ó f (𝓭 R c.1)).trans f.map_one)
 let L:=zpowers (z R c.1)
 let ψ := QuotientGroup.map L Z f (ἄ.mpr (ℷ _))
 have Ä : õ ψ := by
   intro w
   obtain ⟨y,rfl⟩:=ď Z w
   obtain ⟨x,rfl⟩:=Á y
   exact ⟨ą L x,rfl⟩
 let π := ψ.comp (Ὣ R c.1)
 have hπ := Ä.comp (x8 R c.1)
 rw [Z.card_eq_card_quotient_mul_card_subgroup]
 exact ġ (À (Y ⧸ Z) (Å.to_quotient Z) π hπ) Ã
lemma 𝕄 (R : î r → ä d) (À : Ὅ (Ď R) N)
   (j : ℕ) (c : Ϧ d r j) : Ὅ (Ď (γ R c)) (N*2^j):=by
 induction j with
 | zero=>change Ὅ (Ď R) (N*2^0); rw [ᾊ,mul_one];exact À
 | succ j Á =>
   rw [ϊ,←ἶ]
   exact JC _ (Á c.1) c.2
lemma X9 {E F : ê} [ð E] [ð F] [ò E] [ò F]
   (À : Ὅ P (2^m)) (Á : card E=2^m) (Â : card F=2^m)
   (f : P →* E) (g : P →* F) (Ã : õ f) (Ä : õ g) :
   ĥ (E ≃* F):=by
 let D:=(f.prod g).range
 have Å:=Α (show card (E × F)=2^(m+m) by
   rw [Š,Á,Â,û])
 have Æ:=À D (Å.to_subgroup _) _ (f.prod g).rangeRestrict_surjective
 let fst:=(𝔮 E F).comp D.subtype
 let snd:=(𝔯 E F).comp D.subtype
 have Ç : õ fst:=by
   intro y;obtain ⟨x,rfl⟩:=Ã y;exact ⟨(f.prod g).rangeRestrict x,rfl⟩
 have È : õ snd:=by
   intro y;obtain ⟨x,rfl⟩:=Ä y;exact ⟨(f.prod g).rangeRestrict x,rfl⟩
 have É:=ť (Æ.trans_eq Á.symm) (Ϛ fst Ç)
 let a:=ἃ fst ((ύ fst).2 ⟨Ç,É⟩)
 let b:=ἃ snd ((ύ snd).2 ⟨È,(É.trans (Á.trans Â.symm))⟩)
 exact ⟨a.symm.trans b⟩
end
section
variable {F Q : ê} [ð F] [ð Q]
lemma yG {Y : ê} [ð Y] [ò Y] (À : ϰ 2 Y)
   (N : Ā Y) [N.Normal] (Á : N≠⊥) : ∃ (B : N →* Ĉ),
     õ B ∧ ∀ (g : Y) (r : N),B ⟨g*r.1*g⁻¹,(Ἀ : N.Normal).conj_mem _ r.2 _⟩=B r:=by
 obtain ⟨m,Ê⟩:=À.exists_card_eq
 obtain ⟨k,Ë⟩:=(À.to_quotient N).exists_card_eq
 have h4 : k < m:=by
   have Â:=N.card_eq_card_quotient_mul_card_subgroup
   rw [Ê,Ë] at Â
   have Ã : 1 < card N:=by
     have : Nontrivial N:=N.nontrivial_iff_ne_bot.mpr Á
     exact Finite.one_lt_card
   exact lt_of_not_ge (fun Î↦by
     have H:=(ß Î).trans_lt
       (show 2^k < 2^k*card N by simpa only [𝓪] using Nat.mul_lt_mul_of_pos_left Ã (ź k))
     exact H.ne Â)
 let j:=m-(k+1)
 have Ä : m=k+(j+1):=by dsimp [j];omega
 obtain ⟨U,q,b,Â,Ì,eq,Í⟩:=vi Ë j (Ê.trans (ó (2^·) Ä))
   (ą N) (ď N)
 have Å : card b.ker=2:=by simpa using ἢ Ι Í Ë b Ì
 have Æ:=𝒲 b.ker Å
 have Ç (r : N) : q r.1 ∈ b.ker:=by
   change (b.comp q) r.1=1
   rw [eq]
   exact (ī _).mpr r.2
 let f:=(q.comp N.subtype).codRestrict b.ker Ç
 have È : õ f:=by
   intro r
   obtain ⟨g,É⟩:=Â r.1
   have hg':=(ī _).mp (by
     change ą N g=1;rw [←eq,ℵ,É];exact r.2)
   exact ⟨⟨g,hg'⟩,ö É⟩
 let c : b.ker ≃* Ĉ:=mulEquivOfPrimeCardEq Å (Ĩ 2)
 refine ⟨c.toMonoidHom.comp f,c.surjective.comp È,?_⟩
 intro g r
 apply ó c
 apply ö
 change q (g*r.1*g⁻¹)=q r.1
 rw [ù,ù,map_inv,à (Æ (Ç r)) (q g),Ź]
lemma Qq (π : F →* Q) {Y : ê} [ð Y] [ò Y] (À : ϰ 2 Y)
   (f : F →* Y) (Á : õ f) (Â : ¬π.ker ≤ f.ker) :
   ∃ a : ĩ π,a≠1 ∧ ∀r : π.ker,f r.1=1 → a.1 r=1:=by
 let N := π.ker.map f
 let _:=Subgroup.Normal.map (Ἀ : π.ker.Normal) f Á
 have Ã : N≠⊥ := by
   intro È
   apply Â
   intro x É
   exact ὗ.mp (È ▸ (show f x∈N from ⟨x,É,rfl⟩))
 obtain ⟨χ,hχ,Æχ⟩:=yG À N Ã
 let Ä := (f.comp π.ker.subtype).codRestrict N (fun r↦⟨r.1,r.2,rfl⟩)
 have Å : õ Ä := by
   rintro ⟨_,r,Ê,rfl⟩
   exact ⟨⟨r,Ê⟩,rfl⟩
 let a := χ.comp Ä
 have Æ (g : F) (r : π.ker) : a (ϧ π g r)=a r:=by
   apply Eq.trans _ (Æχ (f g) (Ä r))
   apply ó χ
   apply ö
   change f (g*r.1*g⁻¹)=f g*f r.1*(f g)⁻¹
   simp
 refine ⟨⟨a,Æ⟩,?_,?_⟩
 · intro È
   obtain ⟨r,Ê⟩:=(hχ.comp Å) (ofAdd 1)
   have Ç:=ó (fun u : ĩ π ↦ (u.1 r).toAdd) È
   change (a r).toAdd=0 at Ç
   change a r=ofAdd 1 at Ê
   rw [Ê] at Ç
   exact (by decide : (1 : ü 2) ≠0) Ç
 · intro r Ê
   have h : Ä r=1:=ö Ê
   change χ (Ä r)=1
   rw [h,χ.map_one]
end
section
open CategoryTheory
variable {d r m : ℕ} {Q G : ê} [ð Q] [ð G] [ò Q] [ò G]
omit [ò Q] in
lemma KI (R : î r → ä d) (À : Ὅ (Ď R) (2^m))
   (Á : Ď R →* Q) (Â : õ Á) (Ã : card Q=2^m)
   (j : ℕ) (Ä : card G=2^(m+j)) (f : G →* Q) (Å : õ f)
   (hΦ : f.ker ≤ frattini G) :
   ∃ c : Ϧ d r j,∃ v : Ď (γ R c) →* G,õ v:=by
 induction j generalizing G with
 | zero =>
   let e:=ἃ f ((ύ f).2 ⟨Å,Ä.trans Ã.symm⟩)
   exact ⟨(),e.symm.toMonoidHom.comp Á,e.symm.surjective.comp Â⟩
 | succ j Ò =>
   have Æ:=ἢ Ι Ä Ã f Å
   obtain ⟨u,Î,Ï,Ð⟩:=ℎ Ι (Α Ä) f.ker
     (Æ ▸ ᾅ 2 (ℼ j))
   let N:=zpowers u
   let _:=ᾕ u Ï
   let π := ą N
   have hπ := ď N
   have Ç:=ἄ.mpr Î
   let F:=ώ N f Ç
   have È : õ F:=fun x↦by
     obtain ⟨a,rfl⟩:=Å x
     exact ⟨π a,rfl⟩
   have É : F.ker ≤ frattini (G ⧸ N):=by
     intro w Í
     obtain ⟨a,rfl⟩:=hπ w
     exact (K hπ) (hΦ (show a∈f.ker from Í))
   have Ê:=Ῑ å Ð (k:=m+j) Ä
   obtain ⟨c,g,Ñ⟩:=Ò Ê F È É
   have Ë (v : Ď (γ R c) →* G) (hv : õ v) : False:=by
     have h:=𝕄 R À j c G (Α Ä) v hv
     rw [←û,Ä] at h
     exact (𝓙 æ (show m+j < m+(j+1) by omega)).not_ge h
   have Ì:=(Ŀ N).le.trans (Ç.trans hΦ)
   obtain ⟨t,w,Í⟩:=jN (γ R c) g Ñ Ë π hπ Ì u Ð Ï (Ŀ N)
   exact ⟨(c,t),w,Í⟩
omit [ò Q] in
lemma yt (R : î r → ä d) (À : Ὅ (Ď R) (2^m))
   (q : Ď R →* Q) (Á : õ q) (Â : card Q=2^m) (j : ℕ) :
   (℟ m j Q).ncard ≤ ∏ i ∈ ϯ j,(2^(r+i*d)-1):=by
 let S:=℟ m j Q
 have Ã (x : S) : ∃ (Y : ĵ) (c : Ϧ d r j) (v : Ď (γ R c) →* Y),
     Quotient.mk _ Y=x.1 ∧ card Y=2^(m+j) ∧ õ v:=by
   obtain ⟨Y,Ç,⟨f,È,É⟩,eq⟩:=x.2
   obtain ⟨c,v,Ê⟩:=KI R À q Á Â j Ç f È É
   exact ⟨Y,c,v,eq,Ç,Ê⟩
 choose Y c v eq hc Ê using Ã
 have Ä : è c:=by
   intro x y Æ
   have Å : ∃ f : Ď (γ R (c x)) →* Y y,õ f:=Æ ▸ ⟨v y,Ê y⟩
   obtain ⟨f,È⟩:=Å
   have b:=𝕄 R À j (c x)
   rw [←û] at b
   obtain ⟨e⟩:=X9 b (hc x) (hc y) (v x) f (Ê x) È
   apply ö
   rw [←eq x,←eq y]
   apply Ᾰ
   exact ⟨InducedCategory.isoMk (F:=ᾀ) e.toGrpIso⟩
 exact (Ę c Ä).trans (Jj d r j).le
end
lemma kv {K A I : Type*} [Field K] [ĺ A] [Ł K A]
   [FiniteDimensional K A] (À : I → ļ K A)
   (Á : ∀ x : A,(∀ i,À i x=0) → x=0) :
   ∃ select : î (finrank K A) → I,
     è (fun x : A↦fun j↦À (select j) x):=by
 let W:=span K (range À)
 have Â : W.dualCoannihilator = ⊥ := by
   apply ῀.mp
   intro x Æ
   apply Á
   intro i
   exact (𝔁 x).mp Æ _ (Ἑ ⟨i,rfl⟩)
 have Ã : finrank K W=finrank K A:=by
   have eq:=𝓼 W
   rw [Â] at eq
   simpa using eq
 obtain ⟨f,Ç,È,_⟩:=Submodule.exists_fun_fin_finrank_span_eq K (range À)
 choose j hj using Ç
 let Ä:=finCongr Ã
 refine ⟨fun k↦j (Ä.symm k),fun x y É ↦ ?_⟩
 have Å : span K (range f) ≤ (Module.Dual.eval K A (x-y)).ker:=by
   apply Ἓ.mpr
   rintro _ ⟨k,rfl⟩
   change f k (x-y)=0
   rw [← hj k,map_sub,ἷ]
   simpa only [Ä.symm_apply_apply] using (Ą É (Ä k))
 apply ἷ.mp
 apply Á
 intro i
 apply Å
 rw [È]
 exact Ἑ ⟨i,rfl⟩
section
variable {d m : ℕ} {Q : ê} [ð Q] [ò Q]
lemma wl (π : ä d →* Q) (hπ : õ π) :
   ∃ R : î (ὃ π) → ä d,Ὅ (Ď R) (card Q) ∧
     ∃ q : Ď R →* Q,õ q:=by
 obtain ⟨S,È⟩:=kv (ὰ π) (wH π)
 let R:=fun j↦(S j).val
 have À : Subgroup.normalClosure (range R) ≤ π.ker:=by
   apply Å
   rintro _ ⟨j,rfl⟩
   exact (S j).2
 let q:=ώ _ π À
 have Á : õ q:=fun y↦by
   obtain ⟨x,rfl⟩:=hπ y
   exact ⟨Ϝ _ x,rfl⟩
 refine ⟨R,?_,q,Á⟩
 intro Y _ _ Æ f Ç
 let F:=f.comp (Ϝ (range R))
 have Â:=Ç.comp (ℯ _)
 have Ã : π.ker ≤ F.ker:=by
   by_contra bad
   obtain ⟨a,É,Ê⟩:=Qq π Æ F Â bad
   apply É
   have H : (fun j↦ὰ π (S j) (Additive.ofMul a))=(fun j↦ὰ π (S j) 0):=by
     funext j
     apply ó toAdd
     apply Ê
     exact (ó f (Ῐ R j)).trans f.map_one
   exact È H
 let ψ := π.liftOfSurjective hπ ⟨F,Ã⟩
 have Ä:=(π.liftOfSurjective hπ).left_inv (⟨F,Ã⟩ : {u : ä d →* Y // π.ker ≤ u.ker})
 have Å : õ ψ := by
   intro y
   obtain ⟨x,rfl⟩:=Â y
   exact ⟨π x,ó (fun u : {u : ä d →* Y // π.ker ≤ u.ker}↦u.1 x) Ä⟩
 exact Ϛ ψ Å
lemma kO (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) (j : ℕ) :
   (℟ m j Q).ncard ≤ ∏ i ∈ ϯ j,(2^(ὃ π+i*d)-1):=by
 obtain ⟨R,Á,q,Â⟩:=wl π hπ
 exact yt R (À ▸ Á) q Â À j
end
section
def Θ (Q : Type*) [ð Q] : Ā (þ Q →* (Q →* Ĉ)) where
 carrier:={t | ∀ x y z : Q,t (ĕ y z) x =
   t (ĕ x z) y*(t (ĕ x y) z)⁻¹}
 one_mem' := by intros _ _ _; change (1:Ĉ)=1*1⁻¹; simp
 mul_mem' := by
   intro a b À Á x y z
   change a _ _*b _ _=(a _ _*b _ _)*(a _ _*b _ _)⁻¹
   rw [À x y z,Á x y z]
   simp only [ᾈ]
   ac_rfl
 inv_mem' := by
   intro a À x y z
   change (a _ _)⁻¹ = (a _ _)⁻¹*((a _ _)⁻¹)⁻¹
   rw [À x y z]
   simp only [ᾈ]
   ac_rfl
instance zaD (Q : Type*) [ð Q] [ò Q] : ò (Θ Q) :=
 Ř (fun t : Θ Q↦fun (w : þ Q) (x : Q)↦t.1 w x)
   (fun _ _ h↦ö (ń fun w↦ń fun x↦Ą (Ą h w) x))
variable {E Q : Type*} [ð E] [ð Q]
lemma ῠ (f : E →* Q) (À : õ f)
   (Á : f.ker ≤ center E) (Â : ĳ E ≤ center E)
   (Ã : ĳ E →* Ĉ) :
   ∃ t : Θ Q,∀u v,t.1 (Ἣ f À u) (f v)=Ã (ş u v):=by
 let a:=YG Â Ã
 have Ä (w : þ E) : f.ker ≤ (a w).ker:=by
   intro x Ç
   change Ã (ş w x)=1
   rw [show ş w x=1 from Ť (ŏ.mpr
     (à (Á Ç) _)),map_one]
 have Å : (Ἣ f À).ker ≤ a.ker:=by
   intro w È
   apply ń
   intro x
   change Ã (ş w x)=1
   rw [show ş w x=1 from Ť (ŏ.mpr
     (à (Á (show w.1 ∈ f.ker from ó Ĝ È)) x).symm),map_one]
 obtain ⟨t,É⟩:=y1 (Ἣ f À) (ZE f À) f À a Å Ä
 have Æ (x y z : E) : t (ĕ (f x) (f y)) (f z)=Ã (𝓲 x y z):=by
   rw [←X4 f À,É];rfl
 refine ⟨⟨t,?_⟩,É⟩
 intro x y z
 obtain ⟨x,rfl⟩:=À x
 obtain ⟨y,rfl⟩:=À y
 obtain ⟨z,rfl⟩:=À z
 rw [Æ,Æ,Æ,←map_inv,←ù]
 exact ó Ã (ö (wA (fun a b c↦Â (𝓲 a b c).2) x y z))
lemma Yw {t u : Θ Q} (f : E→*Q) (À : õ f)
   (h : ∀w x,t.1 (Ἣ f À w) (f x)=u.1 (Ἣ f À w) (f x)) : t=u:=by
 apply ö
 apply ń
 intro w
 apply ń
 intro x
 obtain ⟨w,rfl⟩:=ZE f À w
 obtain ⟨x,rfl⟩:=À x
 exact h w x
def xN (f : E→*Q) (À : õ f)
   (Á : f.ker ≤ center E) (Â : ĳ E ≤ center E) :
   (ĳ E →* Ĉ) →* Θ Q where
 toFun mu:=(ῠ f À Á Â mu).choose
 map_one' := by
   apply Yw f À
   intro w x
   exact (ῠ f À Á Â 1).choose_spec w x
 map_mul' a b:=by
   apply Yw f À
   intro w x
   exact ((ῠ f À Á Â (a*b)).choose_spec w x).trans (congrArg₂ (·*·)
     ((ῠ f À Á Â a).choose_spec w x).symm
     ((ῠ f À Á Â b).choose_spec w x).symm)
lemma kD (f : E→*Q) (À : õ f)
   (Á : f.ker ≤ center E) (Â : ĳ E ≤ center E)
   (Ã : ĳ E →* Ĉ) (w : þ E) (x : E) :
   (xN f À Á Â Ã).val (Ἣ f À w) (f x)=Ã (ş w x) :=
 (ῠ f À Á Â Ã).choose_spec _ _
lemma ym (f : E→*Q) (À : õ f)
   (Á : f.ker ≤ center E) (Â : ĳ E ≤ center E) :
   è (xN f À Á Â):=by
 intro a b h
 let K:=a.eqLocus b
 let N:=K.map (ĳ E).subtype
 have Ã : N ≤ center E:=by rintro _ ⟨w,_,rfl⟩;exact Â w.2
 let _ : N.Normal:=⟨fun x Ç y↦by simpa [à (Ã Ç) y] using Ç⟩
 have Ä:=Qy N (fun x y z↦by
   refine ⟨𝓲 x y z,?_,rfl⟩
   change a (ş (ĕ x y) z)=b (ş (ĕ x y) z)
   rw [←kD f À Á Â,←kD f À Á Â,h])
 apply ń
 intro w
 obtain ⟨u,Å,Æ⟩:=Ä w.2
 exact (ö Æ) ▸ (show a u=b u from Å)
lemma Qu [ò Q] (f : E→*Q) (À : õ f)
   (Á : f.ker ≤ center E) (Â : ĳ E ≤ center E) :
   card (ĳ E→* Ĉ) ≤ card (Θ Q) :=
 Ę _ (ym f À Á Â)
end
section
lemma Wx (x : Ĉ) : x*x=1:=(show ∀x : ü 2,x+x=0 by decide) _
instance za2 (Q : Type*) [ð Q] : Ł (ü 2) (Ľ (Θ Q)) :=
 AddCommGroup.zmodModule (fun u↦by
   rw [ⅉ]
   apply ö
   apply ń
   intro w
   apply ń
   intro x
   apply Wx)
variable {E Q : Type*} [ð E] [ð Q]
lemma wp [ò E] [ò Q]
   (f : E→*Q) (À : õ f) (Á : f.ker ≤ center E)
   (Â : ĳ E ≤ center E) {k : ℕ}
   (Ã : ∀ w : ĳ E,w*w=1) (῅ : card (ĳ E)=2^k) :
   k ≤ finrank (ü 2) (Ľ (Θ Q)):=by
 obtain ⟨i⟩:=ϣ Ã ῅
 let Ä (v : î k → ü 2) : Ċ (î k → ü 2) →* Ĉ:={
   toFun:=fun x↦ofAdd (∑j,v j*x.toAdd j)
   map_one' := by change (∑j,v j*0)=0; simp
   map_mul' := fun x y↦by
     simp [Ἅ,Ϫ] }
 let Å (v : î k → ü 2) : ĳ E →* Ĉ:=(Ä v).comp i.toMonoidHom
 have Æ (v : î k→ü 2) (j : î k) : Å v (i.symm (ofAdd (Pi.single j 1))) =
     ofAdd (v j):=by
   change (∑l : î k,v l*((i (i.symm (ofAdd (Pi.single j 1)))).toAdd l))=_
   rw [i.apply_symm_apply]
   simp [ἆ,mul_ite]
   rfl
 have Ç : è Å:=by
   intro v w h
   funext j
   have h' := ó (fun g : ĳ E →* Ĉ↦g (i.symm (ofAdd (Pi.single j 1)))) h
   exact (Æ v j).symm.trans (h'.trans (Æ w j))
 let _ : ò (ĳ E→*Ĉ):=Ř (fun g : ĳ E→*Ĉ↦(g : ĳ E → Ĉ)) ω
 have È:=(Ę _ Ç).trans (Qu f À Á Â)
 let _ : Κ (Ľ (Θ Q)):=Ń _
 have É:=Ἧ (K:=ü 2) (V:=Ľ (Θ Q))
 rw [←é,Ἰ] at É
 apply (ã).mp
 rw [←É]
 change 2^k ≤ card (Θ Q)
 simpa only [Ņ,Ĩ,Ĭ] using È
end
section
variable {G Q : Type*} [ð G] [ð Q]
def Ἲ (D : Ā G) : Ā G :=
 closure (range (fun x : D↦x.1*x.1))
lemma ßF (D : Ā G) (f : G→*Q) : (Ἲ D).map f=Ἲ (D.map f):=by
 rw [Ἲ,Ŭ,Ἲ]
 apply ó Subgroup.closure
 ext x
 constructor
 · rintro ⟨_,⟨v,rfl⟩,rfl⟩
   exact ⟨⟨f v.1,⟨v.1,v.2,rfl⟩⟩,(f.map_mul ..).symm⟩
 · rintro ⟨v,rfl⟩
   obtain ⟨y,À,Á⟩:=v.2
   exact ⟨y*y,⟨⟨y,À⟩,rfl⟩,by rw [ù,Á]⟩
lemma ßG (D : Ā G) : (ô D).map D.subtype=Ἲ D:=by
 rw [ô,Ŭ,Ἲ,←Β]
 rfl
lemma Kg {x z y : G} (À : z∈center G) : ⁅x*z,y⁆=⁅x,y⁆ := by
 rw [Ῠ,ŏ.mpr (à À _).symm]
 simp
lemma YV {x z y : G} (À : z∈center G) : ⁅x,y*z⁆=⁅x,y⁆ := by
 rw [ῧ,ŏ.mpr (à À _)]
 simp
lemma Wz (H N : Ā G) [N.Normal] (À : N ≤ center G) :
   ⁅H⊔N,H⊔N⁆=⁅H,H⁆ := by
 refine ť (΅.mpr ?_) (ώ ᾇ ᾇ)
 intro x Á y Â
 obtain ⟨u,Ã,v,Ä,rfl⟩:=𝓌.mp Á
 obtain ⟨c,Å,b,Æ,rfl⟩:=𝓌.mp Â
 rw [Kg (À Ä),YV (À Æ)]
 exact ὑ Ã Å
lemma WJ (H N : Ā G) [N.Normal] (À : N ≤ center G)
   (Á : ∀v∈N,v*v=1) (Â : commutator G≤ ⁅H,H⁆⊔N)
   (Ã : commutator G ≤ ⁅H,H⁆⊔ (⁅commutator G,⊤⁆ ⊔ Ἲ (commutator G))) :
   commutator G≤⁅H,H⁆ := by
 let L:=H⊔N
 let : L.Normal:=𝓿 G
   (Â.trans (sup_le_sup_right H.commutator_le_self N))
 let : (⁅H,H⁆ : Ā G).Normal:=(Wz H N À) ▸ (Ἀ : (⁅L,L⁆ : Ā G).Normal)
 have Ä : ⁅commutator G,(⊤ : Ā G)⁆ ≤ ⁅H,H⁆ := by
   apply ΅.mpr
   intro x Æ y _
   obtain ⟨u,Ç,v,È,rfl⟩:=𝓌.mp (Â Æ)
   rw [Kg (À È)]
   exact Subgroup.commutator_top_right_le_iff.mpr Ἀ
     (ὑ Ç (Ϭ y))
 have Å : Ἲ (commutator G)≤⁅H,H⁆ := by
   apply (ı _).mpr
   rintro _ ⟨x,rfl⟩
   obtain ⟨u,Ç,v,È,É⟩:=𝓌.mp (Â x.2)
   change x.1*x.1∈⁅H,H⁆
   rw [←É,←Ű,(show Commute u v from à (À È) _).mul_pow,
     Ű v,Á v È,mul_one]
   exact 𝔧 _ Ç _
 exact Ã.trans (sup_le ᾋ (sup_le Ä Å))
lemma YA {G : Type*} [ð G] [ò G] {m : ℕ}
   (À : card G=2^m) (H : Ā G)
   (Á : commutator G ≤ ⁅H,H⁆⊔(⁅commutator G,⊤⁆⊔Ἲ (commutator G))) :
   ⁅H,H⁆=commutator G:=by
 induction m generalizing G with
 | zero =>
   let _:=(𝔅.mp (show card G=1 from À)).1
   exact 𝓞 _ _
 | succ m Ï =>
   obtain ⟨j,Ë,Ì⟩:=𝕏 À (𝔳 m)
   obtain ⟨t,Í⟩:=exists_prime_orderOf_dvd_card' (G:=center G) 2
     (Ì ▸ ᾅ _ (ᾄ Ë))
   let u:=t.1
   have Â:=t.2
   have Ã:=(𝔒 t).trans Í
   let N:=zpowers u
   let _ : N.Normal:=⟨fun n Î g↦by
     have h:=à ((ἄ.mpr Â) Î) g
     rwa [h,Ź]⟩
   let q:=ą N
   have Ä : (⊤ : Ā G).map q=⊤ := by
     rw [←ϛ,ϫ];exact ᾫ _
   have Å : (commutator G).map q=commutator (G⧸N):=by
     rw [commutator_def,ὒ,Ä];rfl
   have Æ:=ℹ (f:=q) Á
   simp only [𝓢,ὒ,ßF,Å,Ä] at Æ
   have Ç : card (G ⧸ N)=2^m:=by
     have h:=N.card_mul_index
     rw [𝓒,show card N=2 from (Ἕ u).trans Ã,
       À,pow_succ'] at h
     omega
   have le : (commutator G).map q ≤ (⁅H,H⁆ : Ā G).map q:=by rw [Å,ὒ,(Ï Ç (H.map q) Æ)]
   have È:=𝔂.mp le
   rw [𝓕,Ŀ] at È
   apply ť (ώ ᾌ ᾌ)
   refine WJ H N (ἄ.mpr Â) ?_ È Á
   intro v Ê
   let a : N:=⟨v,Ê⟩
   have É:=pow_card_eq_one' (x:=a)
   rw [((Ἕ u).trans Ã),Ű] at É
   exact ó (fun w:N↦w.1) É
lemma Xc {G : Type*} [ð G] [ò G] (À : ϰ 2 G)
   (H : Ā G) (Á : commutator G ≤ (commutator H).map H.subtype ⊔
     (ĳ G ⊔ (ô (commutator G)).map (commutator G).subtype)) :
   (commutator H).map H.subtype=commutator G:=by
 obtain ⟨m,Â⟩:=À.exists_card_eq
 rw [𝓍,ßG] at *
 exact YA Â H Á
end
lemma Vm {G : Type*} [ð G] (H : Ā G)
   (À : (commutator H).map H.subtype=commutator G) :
   (ĳ H).map H.subtype=ĳ G:=by
 rw [𝓍] at À
 let : H.Normal:=𝓿 G (À ▸ H.commutator_le_self)
 let K:=⁅⁅H,H⁆,H⁆
 rw [𝕓,←ϛ,H.range_subtype]
 refine ť (ώ À.le ᾌ) ?_
 let q:=ą K
 let U:=H.map q
 have Á : (⊤ : Ā G).map q=⊤ := by
   rw [←ϛ,ϫ]
   exact ď _
 have Â : ⁅⁅U,U⁆,U⁆=⊥ := by
   rw [←ὒ,←ὒ]
   apply (ἱ _).mpr
   exact (Ŀ K).ge
 have Ã : commutator (G⧸K)=⁅U,U⁆ := by
   have h:=ó (Subgroup.map q) À
   rwa [commutator_def,ὒ,ὒ,Á,eq_comm] at h
 have left:=(ώ ᾌ ᾋ :
   ⁅U,⊤⁆ ≤ commutator (G⧸K)).trans Ã.le
 have z : ⁅⁅U,U⁆,(⊤ : Ā (G⧸K))⁆=⊥ := Subgroup.commutator_commutator_eq_bot_of_rotate
   (᾿.mpr ((ώ left ᾋ).trans Â.le))
   (᾿.mpr ((ώ ((Subgroup.commutator_comm ..).le.trans left) ᾋ).trans Â.le))
 apply (show ⁅commutator G,⊤⁆≤q.ker → ⁅commutator G,⊤⁆≤K from fun h↦h.trans (Ŀ K).le)
 apply (ἱ _).mp
 rw [←À,ὒ,ὒ,Á]
 exact z
section
variable {d h k : ℕ}
abbrev Ψ (d h : ℕ):=î h→V d
def ᾥ (A : V d→ₗ[K] ļ K (V d)) (x : Ψ d h) : č K (ļ K (V d)) :=
 span K (range (fun i↦A (x i)))
lemma wB (d h : ℕ) : card (Ψ d h)=2^(d*h):=by
 simp only [Ψ,V,Ņ,Ĭ,Ĩ,ŀ]
lemma Xp (A : V d→ₗ[K] ļ K (V d)) (x : Ψ d h) :
   finrank K (span K (range (fun i↦A.rangeRestrict (x i))))=finrank K (ᾥ A x):=by
 let T:=span K (range (fun i↦A.rangeRestrict (x i)))
 have eq : T.map A.range.subtype=ᾥ A x:=by
   simp only [T,𝔛,←Β]
   rfl
 exact (Submodule.equivMapOfInjective A.range.subtype A.range.subtype_injective T).finrank_eq.trans (ó (fun S : č K (ļ K (V d))↦finrank K S) eq)
lemma Yk (A : V d→ₗ[K] ļ K (V d)) (h k : ℕ) :
   let r:=finrank K A.range
   card {x : Ψ d h // finrank K (ᾥ A x) ≤ k} ≤
     2^(k*(r+h)+(finrank K A.ker)*h):=by
 let R:=A.range
 let X:={x : Ψ d h // finrank K (ᾥ A x) ≤ k}
 let C:=(V k→ₗ[K] R) × Ψ k h × (î h→A.ker)
 let À:=Function.surjInv A.surjective_rangeRestrict
 have Á (w : R) : A (À w)=w.1:=ó Ĝ (Function.rightInverse_surjInv A.surjective_rangeRestrict w)
 have Â (x : X) : ∃p:C,∀i,x.1 i=À (p.1 (p.2.1 i))+(p.2.2 i).val:=by
   let T:=span K (range (fun i↦A.rangeRestrict (x.1 i)))
   have Ã : finrank K T ≤ finrank K (V k):=by
     rw [ū];exact (Xp A x.1).le.trans x.2
   obtain ⟨f,É⟩:=ℬ.mp Ã
   obtain ⟨g,Ê⟩:=f.exists_leftInverse_of_injective (ἲ.mpr É)
   let Ä (i : î h) : T:=⟨A.rangeRestrict (x.1 i),Ἑ ⟨i,rfl⟩⟩
   have Å (i) : T.subtype (g (f (Ä i)))=A.rangeRestrict (x.1 i):=ó Ĝ (Ō Ê (Ä i))
   let z (i) : A.ker:=⟨x.1 i-À (A.rangeRestrict (x.1 i)),by rw [𝔞,map_sub,Á,ἷ];rfl⟩
   exact ⟨(T.subtype.comp g,fun i↦f (Ä i),z),fun i↦by simp only [𝖀,Å,z];abel⟩
 choose c hc using Â
 have Æ : è c:=by
   intro x y e
   exact ö (funext fun i↦(hc x i).trans ((ó (fun p:C↦À (p.1 (p.2.1 i))+(p.2.2 i).val) e).trans (hc y i).symm))
 let : ò (ļ K (V d)):=Ř Ἁ ω
 let : ò (V k→ₗ[K] R):=Ř Ἁ ω
 have Ç:=Ę c Æ
 have È : card C=2^(k*(finrank K R+h)+finrank K A.ker*h):=by
   simp only [C,Š,Ņ,Ĭ,υ (K:=K) (V:=A.ker),υ (K:=K) (V:=V k→ₗ[K] R),Ĩ,
     𝕧,ū,←ŀ,←û]
   congr 1;ring
 exact Ç.trans È.le
lemma YX (A : V d→ₗ[K] ļ K (V d)) (x : Ψ d h) (high : k ≤ finrank K (ᾥ A x)) :
   card {y:Ψ d h // ∀i j,A (x i) (y j)=0}≤2^((d-k)*h):=by
 let T:=ᾥ A x
 let C:=T.dualCoannihilator
 let X:={y:Ψ d h // ∀i j,A (x i) (y j)=0}
 let À (y:X) (j : î h) : C:=⟨y.1 j,by
   rw [𝔁]
   intro l Ä
   let g:=Module.Dual.eval K (V d) (y.1 j)
   have le : T ≤ g.ker:=Ἓ.mpr (by rintro _ ⟨i,rfl⟩;exact y.2 i j)
   exact le Ä⟩
 have Á : è À:=fun x y e↦ö (funext (fun j↦ó Ĝ (Ą e j)))
 have Â:=𝓼 T
 rw [ū] at Â
 change finrank K T+finrank K C=d at Â
 change k ≤ finrank K T at high
 have Ã:=Ę À Á
 rw [Ņ,Ĭ,υ (K:=K) (V:=C),Ĩ,←ŀ] at Ã
 exact Ã.trans (ß (đ h (by omega)))
end
abbrev ᾦ (d k : ℕ):=Ψ d (2*k) × Ψ d (2*k)
def ῡ {d k : ℕ} (A : V d→ₗ[K] ļ K (V d)) (z : ᾦ d k) : Prop := ∀i j,A (z.1 i) (z.2 j)=0
lemma W6 {X I : ê} [ò X] [Κ I] (p : I→X→Prop) :
   card {x:X // ∃i,p i x}≤∑i : I,card {x:X // p i x}:=by
 choose f hf using fun x:{x:X // ∃i,p i x}↦x.2
 let g (x : {x:X // ∃i,p i x}) : (i : I) × {x:X // p i x}:=⟨f x,x.1,hf x⟩
 exact (Ę g (fun x y e↦ö (ó (fun z : (i : I) × {x:X // p i x}↦z.2.val) e))).trans_eq ϭ
lemma XB {d k : ℕ} (A : V d→ₗ[K] ļ K (V d))
   (À : 4*k ≤ finrank K A.range) :
   card {z:ᾦ d k // ῡ A z}*2^(2*k*k) ≤ 2*card (ᾦ d k):=by
 let h:=2*k
 let r:=finrank K A.range
 let n:=finrank K A.ker
 have Á : r+n=d:=(τ A).trans (ū K)
 let Â (x : Ψ d h):=finrank K (ᾥ A x) ≤ k
 let L:={x : Ψ d h // Â x}
 let H:={x : Ψ d h // ¬Â x}
 let Z:={z : ᾦ d k // ῡ A z}
 let Y (x : H):={y : Ψ d h // ∀i j,A (x.1 i) (y j)=0}
 let C:=(L × Ψ d h) ⊕ ((x : H) × Y x)
 let Ã (z:Z) : C:=if m:Â z.1.1 then .inl (⟨z.1.1,m⟩,z.1.2)
   else .inr ⟨⟨z.1.1,m⟩,⟨z.1.2,z.2⟩⟩
 let Ä : C→ᾦ d k:=Sum.elim (fun x↦(x.1.val,x.2)) (fun x↦(x.1.val,x.2.val))
 have left (z : Z) : Ä (Ã z)=z.1:=by by_cases m:Â z.1.1 <;> simp [Ã,Ä,m]
 have Å:=Ę Ã (fun x y e↦ö ((left x).symm.trans ((ó Ä e).trans (left y))))
 have Æ : card L ≤ 2^(k*(r+h)+n*h):=Yk A h k
 let:=Ń H
 have Ç : card ((x : H) × Y x) ≤ 2^(d*h)*2^((d-k)*h):=by
   rw [ϭ]
   calc _ ≤ ∑_x : H,2^((d-k)*h):=ϝ (fun x _↦YX A x.1 (by have:=x.2;unfold Â at this;omega))
        _=card H*2^((d-k)*h):=by simp [←Nat.card_eq_fintype_card]
        _ ≤ _:=đ _ ((Ę (fun x:H↦x.1) ῰).trans_eq (wB d h))
 apply (đ _ Å).trans
 rw [᾽,Š,wB,Ώ]
 rw [Š,wB]
 conv_rhs=>rw [two_mul]
 apply Nat.add_le_add
 · grw [Æ]
   rw [←û,←û,←û]
   apply ß
   dsimp [h];nlinarith only [ἳ k À,congrArg (·*(2*k)) Á]
 · grw [Ç]
   rw [←û,←û,←û]
   apply ß
   have È : k ≤ d:=by change 4*k ≤ r at À;omega
   have e:=Nat.sub_add_cancel È
   dsimp [h];nlinarith only [congrArg (·*(2*k)) e]
lemma yv {d k b : ℕ} {I : ê} [Κ I]
   (A : I→V d→ₗ[K] ļ K (V d)) (À : card I ≤ 2^b) (Á : b+1 < 2*k*k) :
   ∃z : ᾦ d k,∀i,4*k ≤ finrank K (A i).range→¬ῡ (A i) z:=by
 let H:={i : I // 4*k ≤ finrank K (A i).range}
 let X:=ᾦ d k
 have Â:=ϝ (s:=univ) (fun i _↦XB (A (i:H).val) i.2)
 rw [←𝓥] at Â
 simp only [ὖ,Ϟ,←Nat.card_eq_fintype_card,἞] at Â
 by_contra! fail
 have Ã (x:X) : ∃i:H,ῡ (A i.1) x:=by obtain ⟨i,Ç,h⟩:=fail x;exact ⟨⟨i,Ç⟩,h⟩
 have Ä:=W6 (X:=X) (fun i:H↦ῡ (k:=k) (A i.1))
 have Å : card X ≤ card {x:X // ∃i:H,ῡ (A i.1) x} :=
   Ę (fun x:X↦⟨x,Ã x⟩) (fun _ _ e↦ó Ĝ e)
 have Æ : 2^b*2 < 2^(2*k*k):=by rw [←ϊ];exact 𝓙 (by decide) Á
 have:=Nat.mul_lt_mul_of_pos_right ((đ _ ((Ę (fun x:H↦x.1) ῰).trans À)).trans_lt Æ) (ᾼ (α:=X))
 nlinarith only [((đ _ (Å.trans Ä)).trans Â),this]
abbrev ϙ (d b : ℕ):=V d→ₗ[K] V d→ₗ[K] V b
def ϩ (d b σ : ℕ):={β : ϙ d b //
 (∀x,β x x=0) ∧ ł β ⊤=⊤ ∧ (∃S,ł β S=⊤ ∧ finrank K S=σ) ∧
 ∀S,ł β S=⊤→σ ≤ finrank K S}
def push {U W Z : ê} [ĺ U] [Ł K U] [ĺ W] [Ł K W]
   [ĺ Z] [Ł K Z] (f : W→ₗ[K] Z) (β : U→ₗ[K] U→ₗ[K] W) : U→ₗ[K] U→ₗ[K] Z where
 toFun x:=f.comp (β x)
 map_add' x y:=Ů (fun z↦by change f (β (x+y) z)=_;rw [map_add,𝓚,map_add];rfl)
 map_smul' c x:=Ů (fun z↦by change f (β (c • x) z)=_;rw [map_smul,𝖁,map_smul];rfl)
lemma V8 {U W Z : ê} [ĺ U] [Ł K U] [ĺ W] [Ł K W]
   [ĺ Z] [Ł K Z] (f : W→ₗ[K] Z) (β : U→ₗ[K] U→ₗ[K] W) (S : č K U) :
   ł (push f β) S=(ł β S).map f:=by
 simp only [ł,𝔛,←Β];rfl
lemma V3 {U W : ê} [ĺ U] [Ł K U] [ĺ W] [Ł K W]
   (β : U→ₗ[K] U→ₗ[K] W) {S T : č K U} (h : S ≤ T) : ł β S ≤ ł β T:=by
 apply Submodule.span_mono
 rintro _ ⟨⟨x,y⟩,rfl⟩
 exact ⟨(⟨x.1,h x.2⟩,⟨y.1,h y.2⟩),rfl⟩
lemma Jm {d b σ : ℕ} (β : ϩ d b σ) (S : č K (V d)) :
   σ ≤ finrank K S+finrank K (ł β.val S).dualAnnihilator+1:=by
 let T:=ł β.val S
 let q:=T.mkQ
 let A:=push q β.val
 have À (x) : A x x=0:=by change q (β.val x x)=0;rw [β.property.1,map_zero]
 have Á : ł A ⊤=⊤ := by
   rw [V8,β.property.2.1,𝖜,ℴ]
   exact T.mkQ_surjective
 let : ò (V b ⧸ T):=ŭ _ T.mkQ_surjective
 obtain ⟨U,È,É⟩:=x4 A À Á
 let P:=ł β.val (S⊔U)
 have Â : P=⊤ := by
   have Ã : T ≤ P:=V3 _ ᾇ
   have Ä : (ł β.val U).map q=⊤ := (V8 q β.val U).symm.trans È
   have Å : P.map q=⊤ := Ἂ (Ä.ge.trans (Submodule.map_mono (V3 _ Ὼ)))
   have Æ:=ó (Submodule.comap q) Å
   rwa [Submodule.comap_map_eq,Submodule.ker_mkQ,sup_eq_left.mpr Ã,Submodule.comap_top] at Æ
 have h7 := β.property.2.2.2 _ Â
 have h6:=𝕋 S U
 have Ç : finrank K (V b ⧸ T)=finrank K T.dualAnnihilator:=(Subspace.quotEquivAnnihilator T).finrank_eq
 change finrank K U ≤ finrank K (V b ⧸ T)+1 at É
 rw [Ç] at É
 change σ ≤ finrank K S+finrank K T.dualAnnihilator+1
 omega
lemma xO {d b σ k : ℕ} (β : ϩ d b σ)
   (À : b+1 < 2*k*k) :
   ∃ T : č K (ļ K (V b)),
     σ ≤ 4*k+finrank K T+1 ∧ ∀f∈T,finrank K (push f β.val).range < 4*k:=by
 let : ò (ļ K (V b)):=Ř Ἁ ω
 let:=Ń (ļ K (V b))
 have card : card (ļ K (V b))=2^b:=by rw [υ (K:=K),ἰ,ū,Ĩ]
 obtain ⟨z,Ä⟩:=yv (d:=d) (fun f:ļ K (V b)↦push f β.val) card.le À
 let Á := span K (range z.1)
 let Â := span K (range z.2)
 let S:=Á⊔Â
 let T:=ł β.val S
 have h4 : finrank K Á ≤ 2*k:=(𝕼 _).trans_eq (ϟ _)
 have h3 : finrank K Â ≤ 2*k:=(𝕼 _).trans_eq (ϟ _)
 have hS : finrank K S ≤ 4*k:=by have h:=𝕋 Á Â;change finrank K (Á⊔Â : č K (V d)) ≤ 4*k;omega
 have Ã:=Jm β S
 change σ ≤ finrank K S+finrank K T.dualAnnihilator+1 at Ã
 refine ⟨T.dualAnnihilator,by change σ ≤ 4*k+finrank K T.dualAnnihilator+1;omega,fun f Å↦?_⟩
 by_contra! big
 apply Ä f big
 intro i j
 apply (T.mem_dualAnnihilator f).mp Å
 exact Ἑ ⟨(⟨z.1 i,(show Á ≤ S from ᾇ) (Ἑ ⟨i,rfl⟩)⟩,
   ⟨z.2 j,(show Â ≤ S from Ὼ) (Ἑ ⟨j,rfl⟩)⟩),rfl⟩
section
def Ī (G : Type*) [ð G] : Ā G :=
 ĳ G ⊔ (ô (commutator G)).map (commutator G).subtype
variable {G J : Type*} [ð G] [ð J]
lemma xx (G : Type*) [ð G] : Ī G ≤ commutator G:=by
 refine sup_le ?_ ?_
 · exact Subgroup.commutator_le_left (commutator G) ⊤
 · rintro _ ⟨w,_,rfl⟩;exact w.2
lemma vq (f : G→*J) (À : (commutator G).map f=commutator J)
   (Á : (ĳ G).map f=ĳ J) : (Ī G).map f=Ī J:=by
 let a:=(f.comp (commutator G).subtype).codRestrict (commutator J) (fun w↦À ▸
   (show f w.1∈(commutator G).map f from ⟨w.1,w.2,rfl⟩))
 have Â : õ a:=by
   intro w
   obtain ⟨v,Ã,Ä⟩:=À.ge w.2
   exact ⟨⟨v,Ã⟩,ö Ä⟩
 rw [Ī,Ī,𝓢,Á,𝓡,←ŝ a Â,𝓡]
 rfl
lemma kY (f : G→*J) (À : õ f) :
   (Ī G).map f=Ī J :=
 vq f (Ὥ f À 1) (Ὥ f À 2)
instance (G : Type*) [ð G] : (Ī G).Characteristic :=
 𝓾.mpr fun e↦(kY e.toMonoidHom e.surjective).le
lemma w0 (H : Ā G) (À : (commutator H).map H.subtype=commutator G) :
   (Ī H).map H.subtype=Ī G :=
 vq _ À (Vm H À)
lemma 𝓆 (G : Type*) [ð G] :
   let Q:=G ⧸ Ī G
   þ Q ≤ center Q ∧ ∀w:þ Q,w*w=1:=by
 let q:=ą (Ī G)
 have sq:=ď (Ī G)
 have À : (Ī G).map q=⊥ := (ἱ _).mpr (Ŀ _).ge
 rw [kY q sq] at À
 refine ⟨?_,?_⟩
 · intro w Á
   apply á
   intro x
   exact (ŏ.mp (ὗ.mp (À ▸
     ((show ĳ _ ≤ Ī (G⧸Ī G) from ᾇ) (show ⁅w,x⁆∈ĳ (G⧸Ī G) from ὑ Á (Ϭ x)) :
       ⁅w,x⁆∈Ī (G⧸Ī G))))).symm
 · intro w
   apply ö
   apply ὗ.mp
   rw [←À]
   apply (show (ô (þ (G⧸Ī G))).map (þ _).subtype ≤ Ī _ from Ὼ)
   exact ⟨w*w,Ĥ ⟨w,rfl⟩,rfl⟩
end
lemma JD {E F : Type*} [ð E] [ð F] [ò E] [ò F] {d : ℕ}
   (T : Ā (E×F)) (x : î d → E×F)
   (À : ů (T.map (𝔮 E F)) (fun i↦(x i).1)=⊤)
   (Á : ů (T.map (𝔯 E F)) (fun i↦(x i).2)=⊤)
   (Â : card (ů T x) ≤ card E) (Ã : card (ů T x) ≤ card F) :
   ĥ (E ≃* F):=by
 let S:=ů T x
 let a:=(𝔮 E F).comp S.subtype
 let b:=(𝔯 E F).comp S.subtype
 have Ä : õ a:=by
   intro y
   change y∈a.range
   rw [῱,𝓔,Q8]
   exact À ▸ (show y∈(⊤ : Ā E) from trivial)
 have Å : õ b:=by
   intro y
   change y∈b.range
   rw [῱,𝓔,Q8]
   exact Á ▸ (show y∈(⊤ : Ā F) from trivial)
 exact ⟨(ἃ a (Ä.bijective_of_nat_card_le Â)).symm.trans
   (ἃ b (Å.bijective_of_nat_card_le Ã))⟩
lemma kk {G : Type*} [ð G] [ò G] {d : ℕ} (T : Ā G)
   (x : î d → G) (Ğ : î d→ℕ) (À : ∀ i,0 < Ğ i) (Á : ∀ i,x i ∈ Subgroup.normalizer T)
   (Â : ∀ i,x i^Ğ i ∈ T) (Ã : ∀ i j,⁅x i,x j⁆ ∈ T) :
   card (ů T x) ≤ (∏ i,Ğ i)*card T:=by
 let N:=Subgroup.normalizer (T : Ŝ G)
 let U:=T.subgroupOf N
 let y (i : î d) : N:=⟨x i,Á i⟩
 have Ä (i : î d) : y i^Ğ i ∈ U:=Â i
 have Å (i j : î d) : ⁅y i,y j⁆ ∈ U:=Ã i j
 have Æ:=Xu U y Ğ À Ä Å
 have Ç : U.map N.subtype=T:=Subgroup.map_subgroupOf_eq_of_le T.le_normalizer
 have È : (ů U y).map N.subtype=ů T x:=(Q8 ..).trans (by rw [Ç];rfl)
 calc
   _=card (ů U y):=È ▸ ℭ N.subtype_injective
   _ ≤ (∏ i,Ğ i)*card U:=Æ
   _=_:=ó ((∏ i,Ğ i) * ·) (Ķ (Subgroup.subgroupOfEquivOfLe T.le_normalizer).toEquiv)
abbrev ς (n t : ℕ):=(î n × î t) ⊕ Ὃ n
structure ἕ (H E : Type*) [ð H] [ð E] (n : ℕ) where
 Ē : H →* E
 x : î n→E
 ⅁ : ů Ē.range x=⊤
def ῢ {H E : Type*} [ð H] [ð E] {n t : ℕ} (m : ἕ H E n)
   (ñ : î t→H) (Ğ : î n→ℕ) (À : î n→H) (Á : ς n t→H) : Prop :=
 (∀i,m.x i^Ğ i=m.Ē (À i)) ∧
 (∀i j,⁅m.x i,m.Ē (ñ j)⁆=m.Ē (Á (.inl (i,j)))) ∧
 (∀z : Ὃ n,⁅m.x z.1,m.x (Ὄ z)⁆=m.Ē (Á (.inr z)))
lemma jL {H E J : Type*} [ð H] [ð E] [ð J]
   [ò H] [ò E] [ò J] {n t : ℕ} (m : ἕ H E n) (m' : ἕ H J n)
   (ñ : î t→H) (À : closure (range ñ)=⊤)
   (Ğ : î n→ℕ) (Á : ∀i,0 < Ğ i) (Â : î n→H) (Ã : ς n t→H)
   (Ä : ῢ m ñ Ğ Â Ã) (Å : ῢ m' ñ Ğ Â Ã)
   (Æ : (∏i,Ğ i)*card H ≤ card E) (Ç : (∏i,Ğ i)*card H ≤ card J) :
   ĥ (E≃*J):=by
 let f:=m.Ē.prod m'.Ē
 let T:=f.range
 let x (i : î n):=(m.x i,m'.x i)
 have È : closure (range (f ∘ ñ))=T:=by
   rw [Β,←Ŭ,À,←f.range_eq_map]
 have É (i : î n) : x i∈Subgroup.normalizer T:=by
   let c:=(𝔴 (x i)).toMonoidHom
   have le : T.map c ≤ T:=by
     calc
       T.map c=closure (c '' range (f ∘ ñ)):=by rw [←Ŭ,È]
       _ ≤ T := ?_
     apply (ı _).mpr
     rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
     change x i*f (ñ j)*(x i)⁻¹∈T
     have eq : x i*f (ñ j)*(x i)⁻¹=⁅x i,f (ñ j)⁆*f (ñ j):=by rw [ὓ];group
     rw [eq]
     exact T.mul_mem ⟨Ã (.inl (i,j)),Ś (Ä.2.1 i j).symm (Å.2.1 i j).symm⟩ ⟨ñ j,rfl⟩
   exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr (𝕖 le
     (ℭ (𝔴 (x i)).injective).ge)
 have 𝒡 (i : î n) : x i^Ğ i∈T:=⟨Â i,Ś (Ä.1 i).symm (Å.1 i).symm⟩
 have Ê (z : Ὃ n) : ⁅x z.1,x (Ὄ z)⁆∈T :=
   ⟨Ã (.inr z),Ś (Ä.2.2 z).symm (Å.2.2 z).symm⟩
 have Ë (i j : î n) : ⁅x i,x j⁆∈T:=by
   rcases Ὰ i j with h|rfl|h
   · rw [←ᾯ];exact T.inv_mem (Ê ⟨j,⟨i.1,h⟩⟩)
   · simp [T.one_mem]
   · exact Ê ⟨i,⟨j.1,h⟩⟩
 have Ì:=(kk T x Ğ Á É 𝒡 Ë).trans
   (ċ _ (Ϛ _ f.rangeRestrict_surjective))
 apply JD T x _ _ (Ì.trans Æ) (Ì.trans Ç)
 · change ů (f.range.map _) m.x=⊤
   rw [←῱];exact m.⅁
 · change ů (f.range.map _) m'.x=⊤
   rw [←῱];exact m'.⅁
lemma Kt (n t : ℕ) : card (ς n t)=n*t+n*(n-1)/2:=by
 rw [ς,᾽,Š,Ĭ,Ĭ]
 congr 1
 rw [Ὃ,ϭ]
 simp only [Ĭ]
 exact (ℱ (fun i : ℕ↦i) n).trans (ῲ n)
lemma KS {H V : Type*} [ð H] [ð V] [ò H] (π : H→*V) (v : V) :
   card {w : H // π w=v}≤card π.ker:=by
 by_cases h : ĥ {w : H // π w=v}
 · let z:=h.some
   let T (w : {w : H // π w=v}) : π.ker:=⟨w.1*z.1⁻¹,by
     change π (_*_)=1;rw [ù,map_inv,w.2,z.2,ἇ]⟩
   exact Ę T (fun a b e↦ö (𝓣 (ó (fun k : π.ker↦k.1) e)))
 · let _ : Ἱ {w : H // π w=v}:=᾵.mp h
   simp
lemma vA {I H V : ê} [ð H] [ò H] [ð V] {n t : ℕ}
   (E : I→ê) [∀i,ð (E i)] [∀i,ò (E i)] (Ž : ∀i,ἕ H (E i) n)
   (ñ : î t→H) (À : closure (range ñ)=⊤)
   (Ğ : î n→ℕ) (Á : ∀i,0 < Ğ i) (π : H→*V) (Â : ς n t→V)
   (w : I→î n→H) (c : I→ς n t→H) (Ã : ∀i z,π (c i z)=Â z)
   (ὡ : ∀i,ῢ (Ž i) ñ Ğ (w i) (c i))
   (ė : ∀i,(∏j,Ğ j)*card H ≤ card (E i))
   (sep : ∀i j,ĥ (E i≃*E j)→i=j) :
   card I ≤ card H^n*card π.ker^(n*t+n*(n-1)/2):=by
 let C (z : ς n t):={v : H // π v=Â z}
 let Ä (i : I) : (î n→H) × ((z : ς n t)→C z) :=
   (w i,fun z↦⟨c i z,Ã i z⟩)
 have Å : è Ä:=by
   intro i j h
   have Æ : w i=w j:=ó Prod.fst h
   have Ç : c i=c j:=funext (fun z↦ó (fun a : (î n→H) × ((z : ς n t)→C z)↦(a.2 z).val) h)
   apply sep i j
   exact jL (Ž i) (Ž j) ñ À Ğ Á (w i) (c i) (ὡ i)
     (Æ ▸ Ç ▸ ὡ j) (ė i) (ė j)
 calc
   _ ≤ card ((î n→H) × ((z : ς n t)→C z)):=Ę _ Å
   _=card H^n*∏ z,card (C z):=by rw [Š,Ņ,Ĭ,ῼ]
   _ ≤ card H^n*∏ _z : ς n t,card π.ker :=
     ċ _ (ᾰ (fun z _↦KS π (Â z)))
   _=_:=by simp only [Finset.prod_const,Ϟ,←Nat.card_eq_fintype_card,Kt]
section
variable {G : ê} [ð G] [ò G] (H : Ā G)
abbrev Ἤ (G : ê) [ð G]:=G ⧸ Ī G
abbrev Ἥ (G : ê) [ð G] : G→*Ἤ G:=ą (Ī G)
abbrev ų:=(H.map (Ἥ G))
def ὸ : H→*ų H:=((Ἥ G).comp H.subtype).codRestrict _ (fun x↦⟨x.1,x.2,rfl⟩)
omit [ò G] in
lemma Z0 : õ (ὸ H):=by
 rintro ⟨_,x,À,rfl⟩
 exact ⟨⟨x,À⟩,rfl⟩
omit [ò G] in
lemma w1 (À : (commutator H).map H.subtype=commutator G) :
   (ὸ H).ker=Ī H:=by
 apply 𝓓 H.subtype_injective
 rw [w0 H À]
 ext x
 constructor
 · rintro ⟨y,Â,rfl⟩
   exact (ī _).mp (ó (fun v:ų H↦v.1) Â)
 · intro Ã
   have Á:=(xx G).trans
     (À ▸ (𝕯 _))
   refine ⟨⟨x,Á Ã⟩,?_,rfl⟩
   exact ö ((ī _).mpr Ã)
omit [ò G] in
lemma Xk (À : (commutator H).map H.subtype=commutator G) :
   (þ (ų H)).map (ų H).subtype=þ (Ἤ G):=by
 have Á : (þ H).map (ὸ H)=þ (ų H):=Ὥ _ (Z0 H) 1
 rw [←Á,𝓡,
   show (ų H).subtype.comp (ὸ H)=(Ἥ G).comp H.subtype from rfl,←𝓡]
 change ((commutator H).map H.subtype).map _=_
 rw [À];exact Ὥ _ (ᾫ _) 1
omit [ò G] in
def jX (À : (commutator H).map H.subtype=commutator G) :
   þ (ų H)≃*þ (Ἤ G) :=
 ((þ (ų H)).equivMapOfInjective (ų H).subtype (ų H).subtype_injective).trans
   (MulEquiv.subgroupCongr (Xk H À))
omit [ò G] in
lemma wJ : þ (ų H) ≤ center (ų H):=by
 intro x Á
 have le : (commutator (ų H)).map (ų H).subtype ≤ commutator (Ἤ G):=by
   rw [𝓍];exact ώ ᾌ ᾌ
 have À : (x:Ἤ G)∈þ (Ἤ G):=le ⟨x,Á,rfl⟩
 apply á
 intro y
 exact ö (à ((𝓆 G).1 À) y.1)
omit [ò G] in
lemma yN (À : (commutator H).map H.subtype=commutator G) :
   ∀w:þ (ų H),w*w=1:=by
 intro w
 apply (jX H À).injective
 rw [ù,map_one]
 exact (𝓆 G).2 _
lemma yi {m : ℕ} (À : card H=2^m)
   (Á : (commutator H).map H.subtype=commutator G) : (ὸ H).ker ≤ frattini H:=by
 rw [w1 H Á,ϒ À]
 exact (xx H).trans (ᾚ H)
end
section
variable {G J W : Type*} [ð G] [ð J] [Ϡ W]
lemma Qd (À : þ J ≤ center J) (x y z : J) :
   ĕ (x*y) z=ĕ x z*ĕ y z:=by
 apply ö
 change ⁅x*y,z⁆=⁅x,z⁆*⁅y,z⁆
 have a:=à (À (ĕ y z).2) x
 have b:=à (À (ĕ x z).2) ⁅y,z⁆
 change x*⁅y,z⁆=⁅y,z⁆*x at a
 change ⁅y,z⁆*⁅x,z⁆=⁅x,z⁆*⁅y,z⁆ at b
 rw [Ῠ,a,Ź,b]
lemma Zk (À : þ J ≤ center J) (x y z : J) :
   ĕ x (y*z)=ĕ x y*ĕ x z:=by
 apply ö
 change ⁅x,y*z⁆=⁅x,y⁆*⁅x,z⁆
 have a:=à (À (ĕ x z).2) y
 change y*⁅x,z⁆=⁅x,z⁆*y at a
 rw [ῧ,mul_assoc ⁅x,y⁆ y,mul_assoc ⁅x,y⁆,a,Ź]
def ßH (q : G→*J) (À : þ J ≤ center J) (a : þ J→*W) :
   G→*(G→*W) where
 toFun x:={
   toFun y:=a (ĕ (q x) (q y))
   map_one' := by rw [q.map_one,show ĕ (q x) 1=1 from Ť (𝔃 _),a.map_one]
   map_mul' y z:=by rw [q.map_mul,Zk À,a.map_mul] }
 map_one' := by
   apply ń;intro y
   change a (ĕ (q 1) (q y))=1
   rw [q.map_one,show ĕ 1 (q y)=1 from Ť (𝕝 _),a.map_one]
 map_mul' x y:=by
   apply ń;intro z
   change a (ĕ (q (x*y)) (q z))=a (ĕ (q x) (q z))*a (ĕ (q y) (q z))
   rw [q.map_mul,Qd À,a.map_mul]
lemma wD {E K : Type*} [ð E] [ð K] (v : E→*K) (À : ∀x:K,x*x=1) :
   ô E ≤ v.ker:=by
 apply (ı _).mpr
 rintro _ ⟨x,rfl⟩
 change v (x*x)=1
 rw [v.map_mul,À]
lemma Xe {d b : ℕ} (p : G→*Ċ (V d)) (À : õ p)
   (Á : p.ker=ô G) (q : G→*J) (sq : õ q) (Â : þ J ≤ center J)
   (a : þ J≃*Ċ (V b)) :
   ∃ β : ϙ d b,(∀x,β x x=0) ∧ ł β ⊤=⊤ ∧
     ∀x y,β (p x).toAdd (p y).toAdd=(a (ĕ (q x) (q y))).toAdd:=by
 let A:=ßH q Â a.toMonoidHom
 have Ã (w : Ċ (V b)) : w*w=1:=by
   apply Multiplicative.toAdd.injective
   funext i
   exact (show ∀z:K,z+z=0 by decide) _
 obtain ⟨B,Æ⟩:=y1 p À p À A (Á ▸ wD A (fun v↦ń fun _↦Ã _))
   (fun x↦Á ▸ wD (A x) Ã)
 let B' : V d→+V d→+V b:={
   toFun x:=(B (.ofAdd x)).toAdditive
   map_zero' := by rw [show ofAdd (0:V d)=1 from rfl,B.map_one];rfl
   map_add' x y:=by rw [show ofAdd (x+y)=ofAdd x*ofAdd y from rfl,B.map_mul];rfl }
 let β : ϙ d b:=(((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom.comp B').toZModLinearMap 2)
 have Ä (x y : G) : β (p x).toAdd (p y).toAdd=(a (ĕ (q x) (q y))).toAdd :=
   ó toAdd (Æ x y)
 refine ⟨β,?_,?_,Ä⟩
 · intro x
   obtain ⟨u,Ç⟩:=À (.ofAdd x)
   have e : (p u).toAdd=x:=ó toAdd Ç
   rw [←e,Ä,show ĕ (q u) (q u)=1 from Ť (commutatorElement_self _),a.map_one]
   rfl
 · let L:=ł β ⊤
   let T : Ā (þ J):={
                                    carrier:={w | (a w).toAdd∈L}
                                    one_mem' := by change (a 1).toAdd∈L; rw [a.map_one]; exact L.zero_mem
                                    mul_mem' := fun {x y} É Ê↦by change (a (x*y)).toAdd∈L;rw [ù];exact L.add_mem É Ê
                                    inv_mem' := fun {x} É↦by change (a x⁻¹).toAdd∈L;rw [map_inv];exact L.neg_mem É }
   have Å : commutator J ≤ T.map (þ J).subtype:=by
     rw [𝕻,ı]
     rintro _ ⟨u,v,rfl⟩
     obtain ⟨x,rfl⟩:=sq u
     obtain ⟨y,rfl⟩:=sq v
     refine ⟨ĕ _ _,?_,rfl⟩
     change (a (ĕ (q x) (q y))).toAdd∈L
     rw [←Ä]
     exact Ἑ ⟨(⟨_,ἴ⟩,⟨_,ἴ⟩),rfl⟩
   apply Ἂ
   intro u _
   let w:=a.symm (.ofAdd u)
   obtain ⟨v,È,e⟩:=Å w.2
   have h:=ö e
   change (a v).toAdd∈L at È
   rw [h,show a w=.ofAdd u from a.apply_symm_apply _] at È
   exact È
end
section
variable {G : ê} [ð G] [ò G] {d b : ℕ}
def ό {d : ℕ} (H : Ā (Ċ (V d))) : č K (V d) where
 carrier:={x | ofAdd x∈H}
 zero_mem' := H.one_mem
 add_mem' := H.mul_mem
 smul_mem' k x hx:=by
   rcases (show ∀k:K,k=0 ∨ k=1 by decide) k with rfl|rfl
   · rw [ϡ];exact H.one_mem
   · rwa [one_smul]
lemma ZJ (À : ϰ 2 G) (p : G→*Ċ (V d))
   (a : þ (G⧸Ī G)≃*Ċ (V b)) (β : ϙ d b)
   (Á : ∀x y,β (p x).toAdd (p y).toAdd=(a (ĕ
     ((ą (Ī G)) x) ((ą (Ī G)) y))).toAdd)
   (H : Ā G) (S : č K (V d)) (Â : ł β S=⊤)
   (Ã : ∀u:S,∃x:H,(p x.1).toAdd=u.1) :
   (commutator H).map H.subtype=commutator G:=by
 let q:=ą (Ī G)
 let D:=(commutator H).map H.subtype
 have hD : D ≤ commutator G:=by
   rw [show D=⁅H,H⁆ from 𝓍 H]
   exact ώ ᾌ ᾌ
 let z:=(D.map q).comap (þ (G⧸Ī G)).subtype
 let W:=ό (z.map a.toMonoidHom)
 have Ä : ł β S ≤ W:=by
   apply Ἓ.mpr
   rintro _ ⟨⟨u,v⟩,rfl⟩
   obtain ⟨x,È⟩:=Ã u
   obtain ⟨y,É⟩:=Ã v
   change β u.1 v.1∈W
   rw [←È,←É,Á]
   refine ⟨ĕ (q x.1) (q y.1),?_,rfl⟩
   exact ⟨⁅x.1,y.1⁆,⟨(ĕ x y).val,(ĕ x y).2,rfl⟩,ŋ q _ _⟩
 rw [Â] at Ä
 have Å : (commutator G).map q ≤ D.map q:=by
   rintro _ ⟨u,Ç,rfl⟩
   let w:=Ἣ q (ď (Ī G)) ⟨u,Ç⟩
   obtain ⟨v,Ê,Ë⟩:=(Ä (ἴ : (a w).toAdd∈⊤))
   rw [a.injective Ë] at Ê
   exact Ê
 apply Xc À H
 have Æ:=𝔂.mp Å
 rw [𝓕,Ŀ] at Æ
 exact Æ
omit [ò G] in
lemma KF (p : G→*Ċ (V d)) (À : õ p)
   (S : č K (V d)) :
   ∃ (H : Ā G) (x : î (finrank K S)→H),
     closure (range x)=⊤ ∧ ό (H.map p)=S:=by
 let B:=ᾁ K S
 choose y hy using fun i↦À (ofAdd (B i).val)
 let H:=closure (range y)
 let x (i) : H:=⟨y i,Ĥ ⟨i,rfl⟩⟩
 have Á : closure (range x)=⊤ := by
   apply 𝓓 H.subtype_injective
   rw [Ŭ,←Β,←ϛ,H.range_subtype]
   rfl
 refine ⟨H,x,Á,ť ?_ ?_⟩
 · let T:=S.toAddSubgroup.toSubgroup
   have le : H.map p ≤ T:=by
     rw [show H=closure (range y) from rfl,Ŭ,ı]
     rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
     rw [hy]
     exact (B i).2
   exact le
 · have Â : span K (range (fun i↦(B i).val))=S:=by
     rw [show (fun i↦(B i).val)=S.subtype ∘ B from rfl,Β,←𝔛,B.span_eq,𝖜,Submodule.range_subtype]
   rw [←Â]
   apply Ἓ.mpr
   rintro _ ⟨i,rfl⟩
   exact ⟨y i,(x i).2,hy i⟩
end
section
variable {G : ê} [ð G] [ò G] {m d b : ℕ}
lemma wV (À : card G=2^m) (p : G→*Ċ (V d)) (Á : õ p)
   (Â : p.ker=ô G) (Ã : card (þ (Ἤ G))=2^b) {t : ℕ}
   (Ε : card (Ī G)=2^t) : d+b+t ≤ m:=by
 let f:=ώ (Ī G) p (Â ▸ (xx G).trans (ᾚ G))
 have Ä : õ f:=by
   intro w
   obtain ⟨u,rfl⟩:=Á w
   exact ⟨(Ἥ G) u,rfl⟩
 have Å:=Abelianization.commutator_subset_ker f
 have Æ : f.ker.index=2^d:=by
   rw [Ἒ,Ῡ f Ä,ὕ]
   change card (î d→ü 2)=_
   rw [Ņ,Ĭ,Ĩ]
 have Ç:=f.ker.index_mul_card
 rw [Æ] at Ç
 have eq:=(Ī G).card_eq_card_quotient_mul_card_subgroup
 rw [À,Ε] at eq
 apply (ã).mp
 rw [û,û]
 exact (đ _ ((ċ _ (Ã ▸ Ę (𝔙 Å) (ℰ Å))).trans_eq Ç)).trans_eq eq.symm
omit [ò G] in
lemma yd (H : Ā G) (À : (commutator H).map H.subtype=commutator G) :
   card (ὸ H).ker=card (Ī G):=by
 rw [w1 H À,←w0 H À,ℭ H.subtype_injective]
lemma WD {A B : Type*} [ð A] [ð B] (f : A→*B) (À : õ f) :
   card A=card B*card f.ker:=by
 rw [←f.ker.index_mul_card,Ἒ,Ῡ f À,ὕ]
end
section
variable {d m : ℕ} {Q : ê} [ð Q] [ò Q]
def ὎ (Q : ê) [ð Q]:=finrank (ü 2) (Ľ (Θ Q))
lemma ku (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) (Á : þ Q ≤ center Q) :
   ∃ (Y : ĵ) (j : ℕ) (f : Y →* Q) (g : ä d →* Y),
     õ f ∧ õ g ∧ ϰ 2 Y ∧ þ Y ≤ center Y ∧
     f.ker ≤ center Y ∧ (∀x:f.ker,x*x=1) ∧ j ≤ ὎ Q ∧
     card (Ũ π)=card Y*2^j:=by
 let φ := ᾘ π
 have hφ := Kc π hπ
 have Â:=ᾙ π hπ
 rw [À,←û] at Â
 let _:=ᾬ (Â ▸ ᾄ (ź _))
 have Ã:=Α Â
 let N:=ĳ (Ũ π)
 have Ä : N≤φ.ker:=by
   apply ΅.mpr
   intro w É x _
   rw [ᾳ,ŋ,ŏ]
   exact (à (Á (Ἣ φ hφ ⟨w,É⟩).2) _).symm
 let Y:=Ũ π ⧸ N
 let h:=ą N
 have Å:=ď N
 let f:=ώ N φ Ä
 have Æ : õ f:=fun z↦by obtain ⟨u,rfl⟩:=hφ z;exact ⟨h u,rfl⟩
 let g:=h.comp (ą (ἂ π))
 have Ç:=Å.comp (ď _)
 have È : f.ker ≤ center Y:=by
   intro u Í
   obtain ⟨w,rfl⟩:=Å u
   have É:=Í
   apply á
   intro z
   obtain ⟨v,rfl⟩:=Å z
   exact (ù h _ _).symm.trans ((ó h (à (𝒵 π É) v)).trans (ù h _ _))
 have Ê (u : f.ker) : u*u=1:=by
   apply ö
   obtain ⟨w,É⟩:=Å u.1
   have hφw : w∈φ.ker:=by change f (h w)=1;rw [É];exact u.2
   change u.1*u.1=1
   rw [←É,←ù,show w*w=1 from congrArg Ĝ (yH π ⟨w,hφw⟩),map_one]
 obtain ⟨j,Î⟩:=(Ã.to_subgroup N).exists_card_eq
 have Ë (u : N) : u*u=1:=ö (ó (fun v : (ᾘ π).ker↦v.1) (yH π ⟨u.1,Ä u.2⟩))
 have Ì:=wp φ hφ (𝒵 π) (Ä.trans (𝒵 π)) Ë Î
 exact ⟨Ϯ Y,j,f,g,Æ,Ç,Ã.to_quotient N,yY _,È,Ê,Ì,
   N.card_eq_card_quotient_mul_card_subgroup.trans (ó (card Y * ·) Î)⟩
lemma jr (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) (Á : þ Q ≤ center Q) {D : ℕ}
   (h : ∀ (Y : ĵ) (f : Y →* Q) (g : ä d →* Y),
     õ f → õ g → ϰ 2 Y → þ Y ≤ center Y →
     f.ker ≤ center Y → (∀x:f.ker,x*x=1) → card Y ≤ card Q*2^D) :
   ὃ π ≤ D+὎ Q:=by
 obtain ⟨Y,j,f,g,Â,Ã,Ä,Å,Æ,Ç,È,É⟩:=ku π hπ À Á
 have a:=ġ (h Y f g Â Ã Ä Å Æ Ç) (ß È)
 rw [←É,ᾙ π hπ,ἶ,←û,ř (2^(ὃ π)),À,←û,←û] at a
 have n:=(ã).mp a
 omega
end
section
variable {d t m : ℕ} {Q : ê} [ð Q] [ò Q]
lemma km (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) (Á : þ Q ≤ center Q) :
   ὃ π ≤ d*(d+1)/2+὎ Q :=
 jr π hπ À Á
   (fun _ f g Â Ã _ Ä _ Å↦xS f Â Å Ä g Ã)
lemma kM (π : ä d →* Q) (hπ : õ π)
   (À : card Q=2^m) (Á : þ Q ≤ center Q) (j : ℕ) :
   (℟ m j Q).ncard ≤ ∏ i ∈ ϯ j,(2^(d*(d+1)/2+὎ Q+i*d)-1):=by
 apply (kO π hπ À j).trans
 apply ᾰ
 intro i _
 apply 𝖄
 exact ß (ᾱ (km π hπ À Á) _)
end
lemma Xf {I W : ê} [ð W] [ò W] {r b : ℕ}
   (E : I→ê) [∀i,ð (E i)] [∀i,ò (E i)] (Ž : ∀i,ἕ W (E i) r)
   (ñ : î b→W) (À : closure (range ñ)=⊤)
   (ż : ∀i,(Ž i).Ē.range ≤ center (E i))
   (Ğ : î r→ℕ) (Á : ∀i,0 < Ğ i) (Â : Ὃ r→W)
   (Ã : ∀i j,∃v,(Ž i).x j^Ğ j=(Ž i).Ē v)
   (Ä : ∀i (z : Ὃ r),⁅(Ž i).x z.1,(Ž i).x (Ὄ z)⁆=(Ž i).Ē (Â z))
   (ė : ∀i,(∏j,Ğ j)*card W ≤ card (E i))
   (sep : ∀i j,ĥ (E i≃*E j)→i=j) : card I ≤ card W^r:=by
 choose w hw using Ã
 let c : ς r b→W:=Sum.elim (fun _↦1) Â
 have Å (i : I) : ῢ (Ž i) ñ Ğ (w i) c:=by
   refine ⟨hw i,?_,Ä i⟩
   intro j k
   have h:=(à (ż i (show (Ž i).Ē (ñ k)∈(Ž i).Ē.range from ⟨_,rfl⟩))) ((Ž i).x j)
   change ⁅_,_⁆=(Ž i).Ē 1
   rw [map_one,ŏ]
   exact h
 have h:=vA E Ž ñ À Ğ Á (MonoidHom.id W) c w (fun _↦c)
   (fun _ _↦rfl) Å ė sep
 simpa using h
section
variable {d b : ℕ}
abbrev ℡ (d : ℕ):=V d→ₗ[K] ļ K (V d)
abbrev 𝒠 (d : ℕ):=(i : î d) × î i.1
def ™ (d : ℕ):=(Pi.basisFun K (î d)).dualBasis.equivFun
def ᾧ (A : ℡ d) : Ĕ (î d) (î d) K :=
 LinearMap.toMatrix' ((™ d).toLinearMap.comp A)
lemma XG (A : ℡ d) : (ᾧ A).rank=finrank K A.range:=by
 have e : (ᾧ A).mulVecLin=(™ d).toLinearMap.comp A:=by
   apply Ů;intro x;exact 𝓐 ((™ d).toLinearMap.comp A) x
 rw [Matrix.rank,e,LinearMap.range_comp]
 exact ((™ d).submoduleMap A.range).finrank_eq.symm
lemma Vp : è (@ᾧ d):=by
 intro x y e
 exact Ů (fun i↦(™ d).injective (Ō (LinearMap.toMatrix'.injective e) i))
def ℁ (A : ℡ d) (i : 𝒠 d):=A (Ġ i.1) (Ġ ⟨i.2.val,lt_trans i.2.isLt i.1.isLt⟩)
lemma 𝕅 (A : ℡ d) (À : ∀x,A x x=0) (u v : V d) : A u v=A v u:=by
 have e:=À (u+v)
 simp only [map_add,𝓚,À,ň,œ] at e
 exact (show ∀x y:K,x+y=0→y=x by decide) _ _ e
lemma ßI (A B : ℡ d) (À : ∀x,A x x=0) (Á : ∀x,B x x=0) (eq : ℁ A=℁ B) : A=B:=by
 apply (Pi.basisFun K (î d)).ext;intro i;rw [Pi.basisFun_apply]
 apply (Pi.basisFun K (î d)).ext;intro j;rw [Pi.basisFun_apply]
 rcases Ὰ j i with h|rfl|h
 · exact Ą eq ⟨i,⟨j.1,h⟩⟩
 · rw [À,Á]
 · rw [𝕅 A À,𝕅 B Á];exact congrFun eq ⟨j,⟨i.1,h⟩⟩
structure Wn (b p : ℕ) where
 low : î p→ļ K (V b)
 high : î (b-p)→ļ K (V b)
 sep : ∀x y:V b,(∀i,low i x=low i y)→(∀i,high i x=high i y)→x=y
lemma Yz {p : ℕ} (T : č K (ļ K (V b))) (À : p ≤ finrank K T) :
   ∃a : Wn b p,∀i,a.low i∈T:=by
 obtain ⟨i,È⟩:=ℬ.mp (show finrank K (V p) ≤ finrank K T from (ū _).le.trans À)
 let f:=T.subtype.comp i
 have Á : è f:=T.subtype_injective.comp È
 let L:=f.range
 have Â : finrank K L=p:=(Ὺ Á).trans (ū K)
 obtain ⟨H,Ê⟩:=Submodule.exists_isCompl L
 have Ã:=Submodule.finrank_add_eq_of_isCompl Ê
 rw [ἰ,ū,Â] at Ã
 let A:=(ᾁ K L).reindex (finCongr Â)
 let B:=(ᾁ K H).reindex (finCongr (show finrank K H=b-p by omega))
 refine ⟨⟨fun j↦(A j).val,fun j↦(B j).val,?_⟩,fun j↦?_⟩
 · intro x y Ç È
   let g:=Module.Dual.eval K (V b) x - Module.Dual.eval K (V b) y
   have Ä {U : č K (ļ K (V b))} {ι : ê} (C : Ὸ ι K U)
       (hz : ∀j,(C j).val x=(C j).val y) : U ≤ g.ker:=by
     have Å : g.comp U.subtype=0:=C.ext (fun j↦ἷ.mpr (hz j))
     intro É h
     exact (show g É=0 from Ō Å (⟨É,h⟩ : U))
   have Æ : L⊔H ≤ g.ker:=sup_le (Ä A Ç) (Ä B È)
   rw [Ê.sup_eq_top] at Æ
   funext j
   exact ἷ.mp (Æ (x:=LinearMap.proj j) ἴ)
 · obtain ⟨x,h⟩:=(A j).2
   change (A j).val∈T
   rw [←h]
   exact (i x).2
end
lemma Jg {d b σ k : ℕ} (À : b+1 < 2*k*k) :
   let p := σ-1-4*k
   card (ϩ d b σ) ≤
     2^(b*b+8*k*d*p+(b-p)*d.choose 2):=by
 let p := σ-1-4*k
 let X:=ϩ d b σ
 let L:={M : Ĕ (î d) (î d) K // M.rank ≤ 4*k}
 let D:=ļ K (V b)
 let : ò D:=Ř Ἁ ω
 by_cases zaA : ĥ X
 swap
 · have : Ἱ X:=᾵.mp zaA
   change card X ≤ _
   simp
 have Á (x:X) : ∃ a : Wn b p,
     ∀j,(ᾧ (push (a.low j) x.1)).rank ≤ 4*k:=by
   obtain ⟨T,hσ,low⟩:=xO x À
   obtain ⟨a,Ì⟩:=Yz T (show p ≤ finrank K T by dsimp [p];omega)
   exact ⟨a,fun j↦by rw [XG];exact (low _ (Ì j)).le⟩
 choose a hlow using Á
 let C:=(î p→D) × (î (b-p)→D) × (î p→L) × (î (b-p)→𝒠 d→K)
 let Â (x:X) : C :=
   ((a x).low,(a x).high,fun j↦⟨ᾧ (push ((a x).low j) x.1),hlow x j⟩,
     fun j↦℁ (push ((a x).high j) x.1))
 have Ã : è Â:=by
   intro x y h
   have l:=ó (fun c:C↦c.1) h
   have h' := ó (fun c:C↦c.2.1) h
   change (a x).low=(a y).low at l
   change (a x).high=(a y).high at h'
   apply ö
   apply Ů; intro u
   apply Ů; intro v
   apply (a x).sep
   · intro j
     have E:=ó Ĝ (Ą (ó (fun c:C↦c.2.2.1) h) j)
     change ᾧ (push ((a x).low j) x.1)=ᾧ (push ((a y).low j) y.1) at E
     rw [←l] at E
     exact Ō (Ō (Vp E) u) v
   · intro j
     have E:=Ą (ó (fun c:C↦c.2.2.2) h) j
     change ℁ (push ((a x).high j) x.1)=℁ (push ((a y).high j) y.1) at E
     rw [←h'] at E
     have Ä (z:X) (w:V d) : push ((a x).high j) z.1 w w=0:=by
       change (a x).high j (z.1 w w)=0
       rw [z.2.1 w,map_zero]
     exact Ō (Ō (ßI _ _ (Ä x) (Ä y) E) u) v
 have Å:=Ę Â Ã
 have Æ : card D=2^b:=by
   rw [υ (K:=K),ἰ,ū,Ĩ]
 have Ç : card (𝒠 d)=d.choose 2:=by
   rw [ὔ];exact ῐ d
 have È : card L ≤ 2^(8*k*d):=by
   convert vL d d (4*k) using 2; ring
 have É : p ≤ b:=by
   obtain ⟨x⟩:=zaA
   obtain ⟨T,h,_⟩:=xO x À
   have Ê:=ᾲ T
   rw [ἰ,ū] at Ê
   dsimp [p];omega
 change card X ≤ _
 refine Å.trans ?_
 change card ((î p→D) × (î (b-p)→D) × (î p→L) × (î (b-p)→𝒠 d→K))≤_
 simp only [Š,Ņ,Ĭ,Æ,Ç,Ĩ]
 refine (ċ _ (ċ _ (đ _ (ž È p)))).trans ?_
 simp only [←ŀ,←û]
 apply ß
 have Ë : b*p+b*(b-p)=b*b:=by rw [←ι,𝖚 É]
 nlinarith only [Ë]
lemma Jv {d b σ m : ℕ} (À : d ≤ m) (Á : b ≤ m) :
   card (ϩ d b σ) ≤
     2^((b-(σ-1))*d.choose 2+13*(m.sqrt+1)*m^2):=by
 by_cases hx : ĥ (ϩ d b σ)
 swap
 · have : Ἱ (ϩ d b σ):=᾵.mp hx
   simp
 let k:=m.sqrt+1
 let p := σ-1-4*k
 have Â : 1 ≤ k:=by dsimp [k];omega
 have Ã : b+1 < 2*k*k:=by
   have H : m < k*k:=Nat.lt_succ_sqrt m
   have h : 0 < k*k:=Nat.mul_pos Â Â
   nlinarith
 have Ä : p ≤ b:=by
   obtain ⟨β⟩:=hx
   obtain ⟨T,h,_⟩:=xO β Ã
   have Å:=ᾲ T
   rw [ἰ,ū] at Å
   dsimp [p];omega
 have Æ:=Jg (d:=d) (σ:=σ) Ã
 refine Æ.trans (ß ?_)
 have D : d.choose 2 ≤ m*m:=by
   rw [ὔ]
   exact (𝓤 ..).trans (ġ À ((἟ ..).trans À))
 have Ç : b-p≤(b-(σ-1))+4*k:=by dsimp [p];omega
 have È:=(đ (d.choose 2) Ç).trans_eq (Ώ ..)
 have B : b*b ≤ k*(m*m):=(ġ Á Á).trans (Nat.le_mul_of_pos_left _ Â)
 have É : 8*k*d*p ≤ 8*k*(m*m):=by
   rw [ἶ];exact 𝔖 _ (ġ À (Ä.trans Á))
 have Ê:=ċ (4*k) D
 change b*b+8*k*d*p+(b-p)*d.choose 2 ≤ (b-(σ-1))*d.choose 2+13*k*m^2
 nlinarith only [B,É,Ê,È]
section
open CategoryTheory
def WS {t : ℕ} (v : Ὦ t) : List (î t) :=
 (𝒳 t v).choose
lemma ZN {t : ℕ} (v : Ὦ t) : ἤ Ϣ (WS v)=v :=
 (𝒳 t v).choose_spec
end
section
universe u
variable {J : Type u} [Κ J] [ⅆ J]
def ℣ (w : J→K) (i : J) : Prop:=w i≠0 ∧ ∀j,i < j→w j=0
def ᾨ (F : č K (J→K)) : į J:=by
 classical exact univ.filter (fun i↦∃w:F,℣ w.1 i)
lemma 𝓇 (F : č K (J→K)) (i : J) : i∈ᾨ F ↔ ∃w:F,℣ w.1 i:=by
 classical simp [ᾨ]
lemma VU (F : č K (J→K)) : (ᾨ F).card=finrank K F:=by
 let L := ↥(ᾨ F)
 have À (i : L) : ∃v:F,℣ v.1 i.1:=(𝓇 F i.1).mp i.2
 choose w hw using À
 have Á : LinearIndependent K w:=by
   rw [linearIndependent_iff']
   intro s c zero i Ç
   by_contra Æ
   let p:=s.filter (fun j↦c j≠0)
   have Â : p.Nonempty:=⟨i,Ω.mpr ⟨Ç,Æ⟩⟩
   let k:=p.max' Â
   have Ã:=Ω.mp (show k∈p from p.max'_mem Â)
   have z : (∑j∈s,c j*(w j).val k.1)=0:=by
     have h:=ó (fun v:F↦v.1 k.1) zero
     simpa only [𝖛,SetLike.val_smul,𝔡,𝔰,἞,ZeroMemClass.coe_zero,Pi.zero_apply] using h
   rw [𝕾 k] at z
   · exact (mul_ne_zero Ã.2 (hw k).1) z
   · intro j É ne
     by_cases cj : c j=0
     · simp [cj]
     have lt:=lt_of_le_of_ne (p.le_max' j (Ω.mpr ⟨É,cj⟩)) ne
     rw [(hw j).2 k.1 lt,Ὕ]
   · exact fun h↦False.elim (h Ã.1)
 have le:=Á.fintype_card_le_finrank
 have ge : finrank K F ≤ Fintype.card L:=by
   let ϶ : F→ₗ[K] (L→K):={toFun:=fun w i↦w.1 i.1,map_add' _ _:=rfl,map_smul' _ _:=rfl}
   have Ä : è ϶:=by
     apply ἲ.mp
     apply ῀.mp
     intro w Ê
     by_contra nz
     have n : ∃i,w.1 i≠0:=by
       by_contra! h
       exact nz (ö (funext h))
     let Å:=univ.filter (fun i↦w.1 i≠0)
     have Æ:=n.imp (fun i Ç↦Ω.mpr ⟨ᾃ i,Ç⟩)
     let i:=Å.max' Æ
     have Ç:=(Ω.mp (show i∈Å from Å.max'_mem Æ)).2
     have È:=(𝓇 F i).mpr ⟨w,Ç,fun j É↦by
       by_contra hyp
       exact É.not_ge (Å.le_max' j (Ω.mpr ⟨ᾃ j,hyp⟩))⟩
     exact Ç (Ą (show ϶ w=0 from Ê) ⟨i,È⟩)
   exact (ὺ Ä).trans_eq (𝓋 K)
 simpa only [L,῵] using ť le ge
lemma WQ {P Q : Type*} [ᾆ Q] (f : P→į Q)
   (À : ∀i j,i≠j→((f i)∩(f j)).card ≤ 1) (s : į P) :
   (∑i∈s,(f i).card)≤(s.biUnion f).card+s.card.choose 2:=by
 induction s using Finset.induction with
 | empty=>simp
 | @insert i s hi ih =>
   have e:=Finset.card_union_add_card_inter (f i) (s.biUnion f)
   have h0 : ((f i)∩s.biUnion f).card ≤ s.card:=by
     rw [Finset.inter_biUnion]
     exact (Finset.card_biUnion_le_card_mul _ _ 1 (fun j Á↦À i j (fun h↦hi (h ▸ Á)))).trans_eq (𝓪 _)
   simp only [𝔝 hi,Finset.biUnion_insert,℮ hi,𝓗,ℶ]
   change (f i).card+(∑j∈s,(f j).card)≤(f i∪s.biUnion f).card+(s.card+s.card.choose 2)
   omega
end
section
section
variable {d n : ℕ}
def ΰ (s : Multiset (î d)) :=
 (𝖙 (σ:=î d)).toSyn (Multiset.toFinsupp s)
abbrev Yh (n : ℕ) : ⅆ (Sym (î d) n) :=
 LinearOrder.lift' (fun s↦ΰ s.1) (fun _ _ eq↦ö (Multiset.toFinsupp.injective ((𝖙 (σ:=î d)).toSyn.injective eq)))
local instance {n : ℕ} : ⅆ (Sym (î d) n):=Yh n
lemma Wp (i : î d) (s t : Sym (î d) n) :
   Sym.cons i s < Sym.cons i t ↔ s < t:=by
 change ΰ (i ::ₘ s.1) < ΰ (i ::ₘ t.1) ↔ ΰ s.1 < ΰ t.1
 simp only [ΰ,←𝔌,map_add,add_lt_add_iff_left]
def Vz (s : Sym (î d) n) : į (Sym (î d) (n+1)) :=
 univ.image (fun i↦Sym.cons i s)
lemma X5 {s t : Sym (î d) n} (h : s≠t) : ((Vz s)∩Vz t).card ≤ 1:=by
 rw [𝔚]
 intro x Æ y Ç
 obtain ⟨È,É⟩:=὿.mp Æ
 obtain ⟨i,_,rfl⟩:=Ἔ.mp È
 obtain ⟨j,_,e⟩:=Ἔ.mp É
 obtain ⟨Ê,Ë⟩:=὿.mp Ç
 obtain ⟨u,_,rfl⟩:=Ἔ.mp Ê
 obtain ⟨v,_,f⟩:=Ἔ.mp Ë
 have À : i≠j:=fun Ì↦h ((Sym.cons_inj_right i s t).mp (Ì ▸ e.symm))
 have eq (p q : î d) (e : Sym.cons p s=Sym.cons q t) : ({p} : Multiset (î d))+s.1={q}+t.1:=by
   rw [𝔌,𝔌];exact congrArg (fun z : Sym (î d) (n+1)↦z.1) e
 have Á := eq _ _ e.symm
 have Â := eq _ _ f.symm
 have Ã : ({i}:Multiset (î d))+{v}={j}+{u}:=by
   apply add_right_cancel (b:=s.1)
   calc ({i}+{v})+s.1={v}+({i}+s.1):=by ac_rfl
        _={v}+({j}+t.1):=by rw [Á]
        _={j}+({v}+t.1):=by ac_rfl
        _={j}+({u}+s.1):=by rw [←Â]
        _=({j}+{u})+s.1:=by ac_rfl
 have Ä : i∈({j}+{u}:Multiset (î d)):=Ã ▸ (show i∈({i}+{v}:Multiset (î d)) by simp)
 have Å : i=u:=by simpa [À] using Ä
 rw [Å]
end
end
section
section
variable {d n : ℕ}
def ὏ (s : ģ (î d) n) : Sym (î d) n:=⟨s.1.val,s.2⟩
lemma wd : è (@὏ d n):=fun _ _ eq↦ö (Finset.val_inj.mp (ó Ĝ eq))
local instance {n : ℕ} : ⅆ (Sym (î d) n):=Yh n
local instance {n : ℕ} : ⅆ (ģ (î d) n):=LinearOrder.lift' ὏ wd
def ῤ (s : ģ (î d) 2) (i : î d) (À : i∉s.1) : ģ (î d) 3 :=
 ⟨insert i s.1,by rw [℮ À,s.2]⟩
lemma ℥ (s : ģ (î d) 2) (i : î d) (À : i∉s.1) :
 ὏ (ῤ s i À)=Sym.cons i (὏ s):=ö (Finset.insert_val_of_notMem À)
lemma JK {w : ģ (î d) 2→K} {s : ģ (î d) 2} (À : ℣ w s) (i : î d) (Á : i∉s.1) :
   ℣ (Ŷ i w) (ῤ s i Á):=by
 refine ⟨fun eq↦À.1 ((ᾔ i w s Á).symm.trans eq),?_⟩
 intro t Ä
 by_cases h : i∈t.1
 · let u : ģ (î d) 2:=⟨t.1.erase i,by rw [𝕦 h,t.2]⟩
   have Â : i∉u.1:=by simp [u]
   have eq : ῤ u i Â=t:=ö (Finset.insert_erase h)
   change ὏ (ῤ s i Á) < ὏ t at Ä
   rw [←eq,℥,℥] at Ä
   have Ã:=(Wp i _ _).mp Ä
   exact ((ó ((Ŷ i) w) eq.symm).trans (ᾔ _ _ _ Â)).trans (À.2 _ Ã)
 · exact 𝒮 i w t h
def ᾩ (s : ģ (î d) 2) : į (ģ (î d) 3) :=
 univ.image (fun i : {i // i∉s.1}↦ῤ s i.1 i.2)
lemma Jy (s : ģ (î d) 2) : (ᾩ s).card=d-2:=by
 have À : è (fun i : {i // i∉s.1}↦ῤ s i.1 i.2):=by
   intro i j eq
   have Á:=ó ὏ eq
   rw [℥,℥] at Á
   exact ö ((Sym.cons_inj_left ..).mp Á)
 rw [ᾩ,Finset.card_image_of_injective _ À,Ϟ,𝓏,ϟ,῵,s.2]
lemma X1 {s t : ģ (î d) 2} (À : s≠t) :
   ((ᾩ s)∩ᾩ t).card ≤ 1:=by
 have Á (s : ģ (î d) 2) (x : ģ (î d) 3) (h : x∈ᾩ s) : ὏ x∈Vz (὏ s):=by
   obtain ⟨i,_,rfl⟩:=Ἔ.mp h
   exact Ἔ.mpr ⟨i.1,ᾃ _,(℥ ..).symm⟩
 apply 𝔚.mpr
 intro x Â y Ã
 apply wd
 have h:=𝔚.mp (X5 (fun eq↦À (wd eq)))
 exact h _ (὿.mpr ⟨Á _ _ (὿.mp Â).1,Á _ _ (὿.mp Â).2⟩)
   _ (὿.mpr ⟨Á _ _ (὿.mp Ã).1,Á _ _ (὿.mp Ã).2⟩)
lemma Ze (d : ℕ) (F : č K (ģ (î d) 2 → K)) (W : č K (ģ (î d) 3 → K))
   (À : ∀i,F.map (Ŷ i) ≤ W) :
   (d-2)*finrank K F ≤ finrank K W+(finrank K F).choose 2:=by
 have Á : (ᾨ F).biUnion ᾩ⊆ᾨ W:=by
   intro x Â
   obtain ⟨s,h,Â⟩:=Finset.mem_biUnion.mp Â
   obtain ⟨i,_,rfl⟩:=Ἔ.mp Â
   obtain ⟨w,Ã⟩:=(𝓇 F s).mp h
   exact (𝓇 W _).mpr ⟨⟨_,À i.1 ⟨w.1,w.2,rfl⟩⟩,JK Ã i.1 i.2⟩
 have h:=WQ ᾩ (fun _ _ n↦X1 n) (ᾨ F)
 simp only [Jy,ὖ,἞,VU] at h
 rw [ř]
 exact h.trans (ᾱ ((𝖇 Á).trans_eq (VU W)) _)
end
end
def ἖ {d : ℕ} (F : č K (ģ (î d) 2→K)) :
   (î d→F)→ₗ[K] (ģ (î d) 3→K) :=
 ∑i : î d,((Ŷ i).comp F.subtype).comp (LinearMap.proj i)
lemma ZY {d : ℕ} (F : č K (ģ (î d) 2→K)) (c : î d→F) (s : ģ (î d) 3) :
   ἖ F c s=∑i : î d,Ŷ i (c i).val s:=by
 simp only [἖,LinearMap.sum_apply,𝖀,𝕰,LinearMap.proj_apply,𝔡]
section
variable {d b : ℕ}
lemma ky (P : č K (ģ (î d) 2→K)) {v : ℕ}
   (À : v ≤ finrank K P) :
   finrank K ((἖ P).ker)+(d-2)*v ≤ d*finrank K P+v.choose 2:=by
 obtain ⟨h,Ç⟩:=ℬ.mp
   (show finrank K (V v) ≤ finrank K P from (ū _).le.trans À)
 let f:=P.subtype.comp h
 have Á:=P.subtype_injective.comp Ç
 let U:=f.range
 have Â : finrank K U=v :=
   (Ὺ Á).trans (ū K)
 let W:=(἖ P).range
 have Ã (i : î d) : U.map (Ŷ i) ≤ W:=by
   rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
   refine ⟨Pi.single i (h x),?_⟩
   funext z
   rw [ZY,𝔐 i]
   · simp [f]
   · intro j Æ;rw [Pi.single_eq_of_ne Æ];simp
 have Ä:=Ze d U W Ã
 rw [Â] at Ä
 have Å:=τ (἖ P)
 rw [𝕣] at Å
 simp only [ὖ,Ϟ,ϟ,ⅅ] at Å
 change finrank K W+_=d*_ at Å
 omega
lemma KD (P : č K (ģ (î d) 2→K)) (c : î d→P) (z : ģ (î d) 3)
   (t : Vu z) :
   ἖ P c z=(c t.i).val (ŉ t.j t.k t.ϲ)+(c t.j).val (ŉ t.i t.k t.ϱ)+(c t.k).val (ŉ t.i t.j t.ű):=by
 have À (i j k : î d) (ne : j≠k) (Â : i≠j) (Ã : i≠k) (eq : z.1=insert i (ŉ j k ne).val) :
     Ŷ i (c i).val z=(c i).val (ŉ j k ne):=by
   have Á : i∉(ŉ j k ne).val:=by simp [ŉ,Â,Ã]
   exact (ó ((Ŷ i) (c i).val) (show z=⟨insert i (ŉ j k ne).val,_⟩ from ö eq)).trans (ᾔ _ _ _ Á)
 have Â:=À _ _ _ t.ϲ t.ű t.ϱ t.Ἄ
 have Ã:=À _ _ _ t.ű t.ϱ.symm t.ϲ.symm (by rw [t.Ἄ];ext;simp [ŉ];tauto)
 rw [ZY,←Finset.sum_subset (Finset.subset_univ z.1) (fun i _ h↦𝒮 _ _ _ h)]
 conv_lhs=>arg 1;rw [t.Ἄ]
 simp [Â,(À _ _ _ t.ϱ t.ű.symm t.ϲ (t.Ἄ.trans (𝖎 ..))),Ã,t.ű,t.ϱ,t.ϲ,add_assoc]
end
section
variable {Q : ê} [ð Q] [ò Q] {r : ℕ}
def Ω (z : ģ (î r) 2) :
   {v : î r × î r // v.1≠v.2 ∧ z.1={v.1,v.2}} :=
 ℺ (by
                      obtain ⟨i,j,À,Á⟩:=Finset.card_eq_two.mp z.2
                      exact ⟨⟨(i,j),À,Á⟩⟩)
def ὐ (x : î r→Q) (z : ģ (î r) 2) : þ Q :=
 ĕ (x (Ω z).val.1) (x (Ω z).val.2)
omit [ò Q] in
lemma 𝓈 (x : î r→Q) (À : ∀w:þ Q,w*w=1) (i j : î r) (ne : i≠j) :
   ὐ x (ŉ i j ne)=ĕ (x i) (x j):=by
 let z:=ŉ i j ne
 let u:=(Ω z).val.1
 let v:=(Ω z).val.2
 have Á : ({i,j}:į (î r))={u,v}:=(Ω z).2.2
 have Â : ({i,j}:Ŝ (î r))={u,v}:=by simpa using congrArg (fun s:į (î r)↦(s:Ŝ (î r))) Á
 change ĕ (x u) (x v)=ĕ (x i) (x j)
 obtain ⟨Ã,Ä⟩|⟨Ã,Ä⟩:=Set.pair_eq_pair_iff.mp Â
 · rw [←Ã,←Ä]
 · rw [←Ã,←Ä]
   let w:=ĕ (x i) (x j)
   exact (show ĕ (x j) (x i)=w⁻¹ from ö (ᾯ ..).symm).trans (ᾭ (À w))
omit [ò Q] in
lemma Ya (x : î r→Q) (À : closure (range x)=⊤)
   (Á : þ Q ≤ center Q) (Â : ∀w:þ Q,w*w=1) :
   closure (range (ὐ x))=⊤ := by
 let C:=closure (range (fun z↦(ὐ x z).val))
 have Ã : C ≤ center Q:=by
   apply (ı _).mpr
   rintro _ ⟨z,rfl⟩;exact Á (ὐ x z).2
 let : C.Normal:=⟨fun a Ç b↦by rw [à (Ã Ç) b,Ź];exact Ç⟩
 let f:=ą C
 have Ä : closure (range (f ∘ x))=⊤ := by
   rw [Β,←Ŭ,À,Ύ f (ᾫ _)]
 have comm : IsMulCommutative (closure (range (f ∘ x))):=by
   apply 𝕐
   rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
   rcases eq_or_ne i j with rfl|Æ
   · rfl
   · apply ŏ.mp
     change ⁅f (x i),f (x j)⁆=1
     rw [←ŋ]
     exact (ī _).mpr
       (Ĥ ⟨ŉ i j Æ,ó Ĝ (𝓈 x Â i j Æ)⟩)
 rw [Ä] at comm
 have Å : þ Q ≤ C:=by
   apply ΅.mpr
   intro a _ b _
   apply (ī _).mp
   change f ⁅a,b⁆=1
   rw [ŋ,ŏ]
   exact ó Ĝ (comm.is_comm.comm (⟨f a,trivial⟩:(⊤:Ā (Q⧸C))) ⟨f b,trivial⟩)
 apply 𝓓 (þ Q).subtype_injective
 rw [Ŭ,←Β,←ϛ,𝓔]
 exact ť (by apply (ı _).mpr;rintro _ ⟨z,rfl⟩;exact (ὐ x z).2) Å
def ℧ (x : î r→Q) : ē (þ Q)→ₗ[K] ἡ r where
 toFun a z:=a.1 (ὐ x z)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def 𝕆 {A : ê} [ð A] (a : ē A) : A→*Ĉ where
 toFun v := .ofAdd (a.1 v)
 map_mul' u v:=ó ofAdd (a.2 u v)
 map_one' := by change a.1 1=0;simpa using a.2 1 1
omit [ò Q] in
lemma 𝕇 (x : î r→Q) (À : closure (range x)=⊤)
   (Á : þ Q ≤ center Q) (Â : ∀w:þ Q,w*w=1) :
   è (℧ x):=by
 intro a b Ä
 have Ã : 𝕆 a=𝕆 b:=𝔄 (Ya x À Á Â) (by
   rintro _ ⟨z,rfl⟩;exact ó ofAdd (Ą Ä z))
 exact ö (funext fun y↦ó (fun f : þ Q→*Ĉ↦(f y).toAdd) Ã)
def ßJ (a : Θ Q) (v : Q) : ē (þ Q) :=
 ⟨fun w↦(a.1 w v).toAdd,fun w u↦ó (fun f : Q→*Ĉ↦(f v).toAdd) (a.1.map_mul w u)⟩
def ὣ (x : î r→Q) (a : Θ Q) : î r→(℧ x).range :=
 fun i↦⟨℧ x (ßJ a (x i)),⟨_,rfl⟩⟩
omit [ò Q] in
lemma Yn (x : î r→Q) (À : ∀w:þ Q,w*w=1) (a : Θ Q) :
   ὣ x a∈(἖ (℧ x).range).ker:=by
 funext z
 let t:=ℍ z
 rw [KD _ _ _ t]
 change (a.1 (ὐ x _) (x t.i)).toAdd+(a.1 (ὐ x _) (x t.j)).toAdd+
   (a.1 (ὐ x _) (x t.k)).toAdd=0
 rw [𝓈 x À,𝓈 x À,𝓈 x À]
 exact (show ∀u v w : Ĉ,u=v*w⁻¹→u.toAdd+v.toAdd+w.toAdd=0 by decide) _ _ _ (a.2 ..)
omit [ò Q] in
lemma ßK (x : î r→Q) (À : closure (range x)=⊤)
   (Á : þ Q ≤ center Q) (Â : ∀w:þ Q,w*w=1) : è (ὣ x):=by
 intro a b Ã
 apply ö
 apply ń
 intro w
 apply 𝔄 À
 rintro _ ⟨i,rfl⟩
 have h:=𝕇 x À Á Â (ó Ĝ (Ą Ã i))
 exact ó (fun f : ē (þ Q)↦ofAdd (f.1 w)) h
lemma wO {b : ℕ} (x : î r→Q) (À : closure (range x)=⊤)
   (Á : þ Q ≤ center Q) (Â : ∀w:þ Q,w*w=1)
   (Ã : card (þ Q)=2^b) (Ä : r-1 ≤ b) :
   ὎ Q+(r-1).choose 2 ≤ r*b:=by
 obtain ⟨e⟩:=ϣ Â Ã
 let P:=(℧ x).range
 have Å : finrank K P=b :=
   (Ὺ (𝕇 x À Á Â)).trans
     ((ZK e).finrank_eq.symm.trans (ᾖ b))
 let Æ (a : Θ Q) : (἖ P).ker:=⟨ὣ x a,Yn x Â a⟩
 have Ç : è Æ:=fun a b eq↦ßK x À Á Â (ó Ĝ eq)
 have È:=Ę Æ Ç
 change card (Ľ (Θ Q)) ≤ card (἖ P).ker at È
 rw [υ (K:=K) (V:=Ľ (Θ Q)),
   υ (K:=K) (V:=(἖ P).ker),Ĩ] at È
 have h3 : ὎ Q ≤ finrank K (἖ P).ker:=(ã).mp È
 have É:=ky P (v:=r-1) (Å ▸ Ä)
 rw [Å] at É
 have h2 : 2*((r-1).choose 2)=(r-2)*(r-1):=by
   rcases r with _|(_|r)
   · decide
   · decide
   · change 2*(r+1).choose 2=r*(r+1)
     simpa only [ℶ,ř] using (Nat.add_one_mul_choose_eq r 1).symm
 omega
end
abbrev W (b : ℕ):=Ċ (V b)
structure Ÿ (m d σ : ℕ) where
 r : ℕ
 n : ℕ
 h : ℕ
 t : ℕ
 𝔶 : r≤σ
 ⅎ : n+σ ≤ d
 ⅊ : h+t ≤ m
 𝒣 : î r→î (2^m)
 Ή : î n→î (2^m)
 WC : î r→V d
 𝔹 : î σ→V d
 𝒤 : î n→V d
def VV {m d b σ} (S : Ÿ m d σ) (β : ϙ d b) (z : Ὃ S.r) : W b :=
 .ofAdd (β (S.WC z.1) (S.WC (Ὄ z)))
def yX {m d b σ} (S : Ÿ m d σ) (β : ϙ d b) : ς S.n σ→W b :=
 Sum.elim (fun p↦.ofAdd (β (S.𝒤 p.1) (S.𝔹 p.2)))
   (fun z↦.ofAdd (β (S.𝒤 z.1) (S.𝒤 (Ὄ z))))
structure xX {m d b σ} (S : Ÿ m d σ) (β : ϙ d b) (E : ĵ) where
 Q : ĵ
 H : ĵ
 Ě : ἕ (W b) Q S.r
 ż : Ě.Ē.range ≤ center Q
 Y5 : ∀i,∃v,Ě.x i^((S.𝒣 i).val+1)=Ě.Ē v
 zaH : ∀z:Ὃ S.r,⁅Ě.x z.1,Ě.x (Ὄ z)⁆=Ě.Ē (VV S β z)
 𝕠 : (∏i,((S.𝒣 i).val+1))*card (W b) ≤ card Q
 𝔱 : card Q=2^S.h
 ῅ : card H=2^(S.h+S.t)
 π : H→*Q
 Ĳ : õ π
 Yy : π.ker ≤ frattini H
 Wr : card π.ker ≤ 2^S.t
 ñ : î σ→H
 gen : closure (range ñ)=⊤
 𝔠 : þ Q ≤ center Q
 š : ∀w:þ Q,w*w=1
 zak : card (þ Q)=2^b
 ext : ἕ H E S.n
 ῂ : î S.n→H
 ῍ : ς S.n σ→H
 𝕡 : ∀z,π (῍ z)=Ě.Ē (yX S β z)
 ὡ : ῢ ext ñ (fun i↦(S.Ή i).val+1) ῂ ῍
 ė : (∏i,((S.Ή i).val+1))*card H ≤ card E
 Ε : S.t ≤ m-d-b
structure JQ (G : ê) [ð G] [ò G] (d b σ : ℕ) where
 p : G→*W d
 Ĳ : õ p
 ker : p.ker=ô G
 a : þ (Ἤ G)≃*W b
 β : ϩ d b σ
 Ὑ : ∀x y,β.val (p x).toAdd (p y).toAdd=(a (ĕ (Ἥ G x) (Ἥ G y))).toAdd
 H : Ā G
 x : î σ→H
 ῷ : closure (range x)=⊤
 ῁ : (commutator H).map H.subtype=commutator G
 zbR : finrank K (ό (H.map p))=σ
lemma YC {G : ê} [ð G] [ò G] {d m : ℕ} (ė : card G=2^m)
   (rank : card (G⧸ô G)=2^d) : ∃ b σ,d+b ≤ m ∧ σ ≤ d ∧ σ-1 ≤ b ∧ ĥ (JQ G d b σ):=by
 have À:=Α ė
 let π := ą (ô G)
 have sq (v : G⧸ô G) : v*v=1:=by
   obtain ⟨w,rfl⟩:=ď (ô G) v
   rw [←ù];exact (ī _).mpr (Ĥ ⟨w,rfl⟩)
 obtain ⟨i⟩:=ϣ sq rank
 let p:=i.toMonoidHom.comp π
 have Á:=i.surjective.comp (ď (ô G))
 have Â : p.ker=ô G:=by
   ext x
   change i (π x)=1 ↔ x∈_
   rw [←i.map_one,i.injective.eq_iff];exact ī _
 obtain ⟨b,É⟩:=((À.to_quotient (Ī G)).to_subgroup (þ (Ἤ G))).exists_card_eq
 obtain ⟨a⟩:=ϣ (𝓆 G).2 É
 obtain ⟨β,Ê,Ë,Ì⟩:=Xe p Á Â (Ἥ G) (ď _)
   (𝓆 G).1 a
 let Ã (s : ℕ) := ∃S : č K (V d),ł β S=⊤ ∧finrank K S=s
 have Ä : ∃s,Ã s:=⟨_,⊤,Ë,rfl⟩
 let σ := Nat.find Ä
 obtain ⟨S,Í,hσ⟩:=Nat.find_spec Ä
 have Å (T : č K (V d)) (Ñ : ł β T=⊤) : σ ≤ finrank K T :=
   Nat.find_min' Ä ⟨T,Ñ,rfl⟩
 obtain ⟨H,x,Î,Ï⟩:=KF p Á S
 have Æ (u : S) : ∃x:H,(p x.1).toAdd=u.1:=by
   obtain ⟨w,Ð,eq⟩:=(show u.1∈ό (H.map p) from Ï ▸ u.2)
   exact ⟨⟨w,Ð⟩,ó toAdd eq⟩
 have Ç:=Å ⊤ Ë
 rw [ⅇ,ū] at Ç
 obtain ⟨T,Ñ,Ò⟩:=x4 β Ê Ë
 have È:=(Å T Ñ).trans Ò
 rw [ū] at È
 obtain ⟨t,Ó⟩:=(À.to_subgroup (Ī G)).exists_card_eq
 have h6:=wV ė p Á Â É Ó
 refine ⟨b,σ,by omega,Ç,by omega,⟨?_,?_,?_,?_,?_,?_,H,?_,?_,(ZJ À p a β Ì H S Í Æ),?_⟩⟩
 · exact p
 · exact Á
 · exact Â
 · exact a
 · exact ⟨β,Ê,Ë,⟨S,Í,hσ⟩,Å⟩
 · exact Ì
 · exact x ∘ (finCongr hσ).symm
 · rw [Β,(finCongr hσ).symm.surjective.range_eq,Set.image_univ];exact Î
 · rw [Ï];exact hσ
section
variable {G : ê} [ð G] [ò G] {d b σ : ℕ} (C : JQ G d b σ)
def JQ.yc : þ (ų C.H)≃*W b :=
 (jX C.H C.῁).trans C.a
def JQ.ju : W b→*ų C.H :=
 (þ (ų C.H)).subtype.comp C.yc.symm.toMonoidHom
lemma JQ.k4 : C.ju.range=þ (ų C.H):=by
 rw [JQ.ju,῱,Ῡ _ C.yc.symm.surjective,
   ←ϛ,𝓔]
lemma JQ.Kd (v : W b) : (C.ju v).val=(C.a.symm v).val:=by
 have e:=C.yc.apply_symm_apply v
 exact ó (fun z:þ (Ἤ G)↦z.1) (C.a.injective (e.trans (C.a.apply_symm_apply v).symm))
lemma JQ.we (x y : G) (u : C.H) (e : u.1=⁅x,y⁆) :
   ὸ C.H u=C.ju (.ofAdd (C.β.val (C.p x).toAdd (C.p y).toAdd)):=by
 apply ö
 rw [C.Kd,C.Ὑ]
 change _=(C.a.symm (C.a (ĕ _ _))).val
 rw [C.a.symm_apply_apply]
 change Ἥ G u.1=⁅Ἥ G x,Ἥ G y⁆
 rw [e,ŋ]
lemma JQ.commutator_le : commutator G ≤ C.H :=
 C.῁ ▸ 𝕯 _
lemma JQ.Kn : card (þ (ų C.H))=2^b:=by
 rw [Ķ C.yc.toEquiv]
 change card (î b→ü 2)=_
 rw [Ņ,Ĭ,Ĩ]
end
namespace qZ
abbrev 𝓳 (n : ℕ):=Ċ (ü (2^n))
abbrev ῥ {r : ℕ} (e : î r → ℕ):=(i : î r) → 𝓳 (e i)
def gen {r : ℕ} (e : î r → ℕ) (i : î r) : ῥ e :=
 Pi.mulSingle i (ofAdd 1)
lemma ßL {r : ℕ} (e : î r → ℕ) (i : î r) : gen e i^(2^(e i))=1:=by
 rw [gen,← Pi.mulSingle_pow]
 have h : (ofAdd (1 : ü (2^(e i))))^(2^(e i))=1:=by
   change (2^(e i)) • (1 : ü (2^(e i)))=0
   simp
 rw [h,Pi.mulSingle_one]
lemma W9 {r : ℕ} (e : î r → ℕ) : Subgroup.closure (range (gen e)) = ⊤ := by
 apply Ἂ
 intro v Á
 clear Á
 induction v using Pi.mulSingle_induction with
 | one=>exact ℾ _
 | mul x y À hy=>exact ℽ _ À hy
 | mulSingle i x =>
   let j:=x.toAdd.val
   have À : x=(ofAdd (1 : ü (2^(e i))))^j:=by
     change x.toAdd=j • (1 : ü (2^(e i)))
     simp [j]
   rw [À,Pi.mulSingle_pow]
   exact 𝔧 _ (show gen e i ∈ Subgroup.closure (range (gen e)) from Ĥ ⟨i,rfl⟩) _
lemma Va {r : ℕ} (e : î r → ℕ) : card (ῥ e)=2^(∑ i,e i):=by
 rw [ῼ,←𝓎]
 exact 𝔜 rfl fun i _↦Ĩ _
namespace Data
abbrev 𝓴 (k : ℕ) (b : î s→ℕ):={w : ῥ b // w^(2^k)=1}
end Data
end qZ
section
namespace qZ
variable {d s : ℕ} (e : î d→ℕ) (b : î s→ℕ)
lemma ßM (k : ℕ) :
   card (Data.𝓴 k b)=2^(∑ i,min k (b i)):=by
 let f : Data.𝓴 k b ≃ ∀ i,(Ά (2^k) : 𝓳 (b i) →* 𝓳 (b i)).ker :=
   { toFun:=fun w i↦⟨w.1 i,Ą w.2 i⟩
     invFun:=fun w↦⟨fun i↦w i,funext (fun i↦(w i).2)⟩
     left_inv:=fun _↦rfl
     right_inv:=fun _↦rfl }
 rw [Ķ f,ῼ,←𝓎]
 apply 𝔜 rfl
 intro i _
 rw [IsCyclic.card_powMonoidHom_ker]
 change (card (ü (2^(b i)))).gcd (2^k)=_
 rw [Ĩ]
 rcases le_total k (b i) with h|h
 · rw [ⅈ h,Nat.gcd_eq_right (pow_dvd_pow 2 h)]
 · rw [⅄ h,Nat.gcd_eq_left (pow_dvd_pow 2 h)]
end qZ
end
namespace qZ
lemma Qx (A : Type*) [Ϡ A] : ô A=(Ά 2 : A→*A).range:=by
 apply ť
 · apply (ı _).mpr
   rintro _ ⟨a,rfl⟩
   exact ⟨a,sq a⟩
 · rintro _ ⟨u,rfl⟩
   exact Ĥ ⟨u,(sq u).symm⟩
lemma Ju {A : ê} [Ϡ A] {s : ℕ} {b : î s→ℕ}
   (f : A ≃* ῥ b) (À : ∀ i,0 < b i) :
   card (ô A)*2^s=2^(∑ i,b i):=by
 let g:=(Ά 2 : A→*A)
 let Á : g.ker ≃ Data.𝓴 1 b :=
   { toFun:=fun w↦⟨f w.1,by change (f w.1)^2=1; rw [←Ϗ,show w.1^2=1 from w.2,map_one]⟩
     invFun:=fun w↦⟨f.symm w.1,by change (f.symm w.1)^2=1; rw [←Ϗ,show w.1^2=1 from w.2,map_one]⟩
     left_inv:=by intro w; exact ö (f.symm_apply_apply _)
     right_inv:=by intro w; exact ö (f.apply_symm_apply _) }
 have Â : card g.ker=2^s:=by
   rw [Ķ Á,ßM]
   have Ã (i : î s) : min 1 (b i)=1:=ⅈ (show 1 ≤ b i from À i)
   simp [Ã]
 have h:=g.ker.index_mul_card
 rw [Ἒ,Â,Ķ f.toEquiv,Va] at h
 rw [Qx]
 exact h
lemma ZU (A : ê) [Ϡ A] [ò A] {m : ℕ}
   (À : card A=2^m) :
   ∃ (d : ℕ) (e : î d → ℕ),(∀ i,0 < e i) ∧ (∑ i,e i)=m ∧ ĥ (A ≃* ῥ e):=by
 obtain ⟨ι,_,n,Ã,⟨f⟩⟩:=CommGroup.equiv_prod_multiplicative_zmod_of_finite A
 have Á : ∏ i,n i=2^m:=by
   rw [←À,Ķ f.toEquiv,ῼ]
   exact 𝔜 rfl fun i _↦(Ĩ _).symm
 have Â (i : ι) : ∃ a ≤ m,n i=2^a:=by
   apply (Nat.dvd_prime_pow Ι).mp
   rw [←Á]
   exact Finset.dvd_prod_of_mem n (ᾃ i)
 let e' (i : ι):=(Â i).choose
 have hn' (i : ι) : n i=2^(e' i):=(Â i).choose_spec.2
 let t:=Fintype.equivFin ι
 let e:=e' ∘ t.symm
 let Ä : ((i : ι) → Ċ (ü (n i))) ≃*
     ((j : î (Fintype.card ι)) → Ċ (ü (n (t.symm j)))) :=
   { Equiv.piCongrLeft' _ t with map_mul' := by intros; rfl }
 let Å : ((j : î (Fintype.card ι)) → Ċ (ü (n (t.symm j)))) ≃* ῥ e :=
   MulEquiv.piCongrRight fun j↦by change Ċ (ü (n (t.symm j))) ≃* Ċ (ü (2^(e' (t.symm j)))); rw [hn']
 let h:=(f.trans Ä).trans Å
 refine ⟨_,e,?_,?_,⟨h⟩⟩
 · intro i
   have Æ:=Ã (t.symm i)
   rw [hn'] at Æ
   change 0 < e' _
   by_contra! he
   simp [𝔍 he] at Æ
 · apply ᾮ æ
   change 2^(∑ i,e i)=2^m
   rw [←À,Ķ h.toEquiv,Va]
end qZ
section
open qZ
variable {G : ê} [ð G] [ò G]
structure yu (H : Ā G) [H.Normal] (n : ℕ) where
 Ğ : î n→ℕ
 ⅀ : ∀i,0 < Ğ i
 𝔨 : ∀i,Ğ i ≤ card G
 y : î n→G
 ῂ : ∀i,y i^Ğ i∈H
 ῷ : ů H y=⊤
 ė : (∏i,Ğ i)*card H=card G
 rank : (ô (G⧸H)).index=2^n
lemma kq (À : ϰ 2 G) (H : Ā G) [H.Normal] (Á : commutator G ≤ H) :
   ∃n,ĥ (yu H n):=by
 let q:=ą H
 have sq:=ď H
 let Â (a b : G⧸H) : a*b=b*a:=by
   obtain ⟨u,rfl⟩:=sq a
   obtain ⟨v,rfl⟩:=sq b
   apply ŏ.mp
   rw [←ŋ]
   exact (ī _).mpr (Á (ὑ (Ϭ _) (Ϭ _)))
 let : Ϡ (G⧸H):={ (Ἀ : ð (G⧸H)) with mul_comm:=Â }
 let : Fact (Nat.Prime 2):=⟨Ι⟩
 obtain ⟨m,É⟩:=IsPGroup.iff_card.mp (À.to_quotient H)
 obtain ⟨n,e,Ê,Ë,⟨f⟩⟩:=ZU (G⧸H) É
 let π := f.toMonoidHom.comp q
 have hπ : õ π := f.surjective.comp sq
 choose y hy using fun i↦hπ (gen e i)
 have Ã : π.ker=H:=by
   rw [show π.ker=(f.toMonoidHom.ker).comap q from rfl,𝖂 _ f.injective,
     𝖉,Ŀ]
 have Ä : (∏i,2^(e i))=H.index:=by rw [𝓎,Ë,←É];rfl
 have Å : ů H y=⊤ := by
   let A:=ů H y
   have Æ : A.map π=⊤ := by
     rw [←top_le_iff,←W9 e,ı]
     rintro _ ⟨i,rfl⟩
     refine ⟨y i,?_,hy i⟩
     exact Ὼ (a:=H) (Ĥ ⟨i,rfl⟩)
   have h:=ó (Subgroup.comap π) Æ
   rw [𝓕,Subgroup.comap_top,Ã,sup_eq_left.mpr (show H ≤ A from ᾇ)] at h
   exact h
 have Ç : (ô (G⧸H)).index=2^n:=by
   apply 𝔇 (ᾼ (α:=ô (G⧸H)))
   rw [𝕭,É,←Ë]
   exact (Ju f Ê).symm
 refine ⟨n,⟨⟨(fun i↦2^(e i)),fun i↦ź _,?_,y,?_,Å,Ä ▸ H.index_mul_card,Ç⟩⟩⟩
 · intro i
   have È:=𝕽 (f:=e) (fun _ _↦Ὓ _) (ᾃ i)
   exact (ß È).trans ((Ë ▸ É.symm.le).trans (Ϛ q sq))
 · intro i
   rw [←Ã,ᾳ,Ϗ,hy,ßL]
lemma Qp {d : ℕ} (À : ϰ 2 G) (p : G→*Ċ (V d))
   (Á : õ p) (Â : p.ker=ô G)
   (H : Ā G) [H.Normal] (Ã : commutator G ≤ H) :
   ∃ n,ĥ (yu H n) ∧ n+finrank K (ό (H.map p))=d:=by
 obtain ⟨n,⟨M⟩⟩:=kq À H Ã
 have Ä : (H.map p).index=2^n:=by
   let q:=ą H
   have sq:=ď H
   rw [←M.rank,←ŝ q sq,𝖔,𝖔,
     p.range_eq_top_of_surjective Á,q.range_eq_top_of_surjective sq]
   simp only [Subgroup.index_top,mul_one,q,Ŀ,Â,sup_comm]
 have Å : card (H.map p)=2^(finrank K (ό (H.map p))):=by
   change card (ό (H.map p))=_
   rw [υ (K:=K),Ĩ]
 refine ⟨n,⟨M⟩,ᾮ æ ?_⟩
 change 2^(n+finrank K (ό (H.map p)))=2^d
 rw [û,←Ä,←Å,𝕮]
 change card (î d→ü 2)=_
 rw [Ņ,Ĭ,Ĩ]
lemma yW {A : ê} [ð A] [ò A] {r : ℕ} (x : î r→A)
   (À : closure (range x)=⊤) : (ô A).index ≤ 2^r:=by
 let H:=ô A
 let π := ą H
 have Á:=ď H
 have Â (v : A⧸H) : v^2=1:=by
   obtain ⟨u,rfl⟩:=Á v
   rw [←Ϗ,Ű]
   exact (ī _).mpr (Ĥ ⟨u,rfl⟩)
 have Ã (v : A⧸H) : v⁻¹=v:=ᾭ (by rw [←Ű];exact Â _)
 let : Ϡ (A⧸H):={ (Ἀ : ð (A⧸H)) with
   mul_comm:=fun a b↦by rw [←Ã (a*b),ᾈ,Ã,Ã] }
 let y := π ∘ x
 let T:=univ.image y
 have Ä : (T:Ŝ (A⧸H))=range y:=by ext;simp [T]
 have Å : closure (T:Ŝ (A⧸H))=⊤ := by
   rw [Ä,Β,←Ŭ,À,Ύ π Á]
 have rank : 𝔸 (A⧸H) ≤ r:=(𝔭 Å).trans (Finset.card_image_le.trans_eq (by simp))
 exact (Ᾱ (ź _) (card_dvd_exponent_pow_rank' _ Â)).trans (ß rank)
lemma Qn {r : ℕ} (À : ϰ 2 G) (x : î r→G)
   (Á : closure (range x)=⊤) (H : Ā G) [H.Normal] (Â : commutator G ≤ H) :
   ∃ n,ĥ (yu H n) ∧ n ≤ r:=by
 obtain ⟨n,⟨M⟩⟩:=kq À H Â
 let q:=ą H
 have Ã : closure (range (q ∘ x))=⊤ := by
   rw [Β,←Ŭ,Á,Ύ q (ď H)]
 refine ⟨n,⟨M⟩,(ã).mp ?_⟩
 rw [←M.rank]
 exact yW _ Ã
end
lemma K3 {m d b σ : ℕ} (E : ĵ) (ė : card E=2^m)
   (C : JQ E d b σ) : ∃ S : Ÿ m d σ,ĥ (xX S C.β.val E):=by
 let H:=C.H
 let Q:=ų H
 let π := ὸ H
 have À:=Z0 H
 let : H.Normal:=𝓿 E C.commutator_le
 have Á:=Α ė
 have pH:=Á.to_subgroup H
 have Â:=(Á.to_quotient (Ī E)).to_subgroup Q
 have Ã : closure (range (π ∘ C.x))=⊤ := by
   rw [Β,←Ŭ,C.ῷ,Ύ π À]
 obtain ⟨n,⟨ext⟩,ns⟩:=Qp Á C.p C.Ĳ C.ker H C.commutator_le
 rw [C.zbR] at ns
 obtain ⟨r,⟨Ě⟩,rs⟩:=Qn Â (π ∘ C.x) Ã (commutator Q) ᾋ
 obtain ⟨h,Î⟩:=Â.exists_card_eq
 obtain ⟨t,Ï⟩:=(Á.to_subgroup (Ī E)).exists_card_eq
 have Ä : card H=2^(h+t):=by
   rw [WD π À,yd H C.῁,Ï,Î,û]
 have Å:=(ã).mp (Ä ▸ ė ▸ 𝕘 H)
 have Æ:=(Ϛ π À).trans (ė ▸ 𝕘 H)
 have Ç : card (W b)=2^b:=by change card (î b→ü 2)=_;rw [Ņ,Ĭ,Ĩ]
 have È:=(Ķ C.a.toEquiv).trans Ç
 have mt:=wV ė C.p C.Ĳ C.ker È Ï
 choose lift hlift using fun j↦À (Ě.y j)
 let É (j : î r) : î (2^m):=⟨Ě.Ğ j-1,by have:=(Ě.𝔨 j).trans Æ;have:=Ě.⅀ j;omega⟩
 let Ê (j : î n) : î (2^m):=⟨ext.Ğ j-1,by have:=ext.𝔨 j;rw [ė] at this;have:=ext.⅀ j;omega⟩
 have Ë (j : î r) : (É j).val+1=Ě.Ğ j:=by change Ě.Ğ j-1+1=_;have:=Ě.⅀ j;omega
 have Ì (j : î n) : (Ê j).val+1=ext.Ğ j:=by change ext.Ğ j-1+1=_;have:=ext.⅀ j;omega
 let S : Ÿ m d σ := ⟨r,n,h,t,rs,ns.le,Å,É,Ê,fun i↦(C.p (lift i).val).toAdd,
   fun i↦(C.p (C.x i).val).toAdd,fun i↦(C.p (ext.y i)).toAdd⟩
 let R : ἕ (W b) Q r:=⟨C.ju,Ě.y,by rw [C.k4];exact Ě.ῷ⟩
 let X : ἕ H E n:=⟨H.subtype,ext.y,by rw [H.range_subtype];exact ext.ῷ⟩
 let Í (x y : E) : H:=⟨⁅x,y⁆,C.commutator_le (ĕ x y).2⟩
 let c : ς n σ→H:=Sum.elim (fun z↦Í (ext.y z.1) (C.x z.2).val)
   (fun z↦Í (ext.y z.1) (ext.y (Ὄ z)))
 let v (j : î n) : H:=⟨ext.y j^ext.Ğ j,ext.ῂ j⟩
 refine ⟨S,⟨⟨Ϯ Q,Ϯ H,R,?_,?_,?_,?_,Î,Ä,π,À,?_,?_,C.x,C.ῷ,
   wJ H,yN H C.῁,C.Kn,X,v,c,?_,?_,?_,by change t ≤ m-d-b;omega⟩⟩⟩
 · change C.ju.range ≤ center Q
   rw [C.k4];exact wJ H
 · intro i
   rw [Ë]
   obtain ⟨v,Ð⟩:=(C.k4 ▸ Ě.ῂ i : Ě.y i^Ě.Ğ i∈C.ju.range)
   exact ⟨v,Ð.symm⟩
 · intro z
   change ⁅Ě.y z.1,Ě.y (Ὄ z)⁆=C.ju (.ofAdd (C.β.val _ _))
   rw [←hlift,←hlift,←ŋ]
   exact C.we _ _ ⁅lift z.1,lift (Ὄ z)⁆ rfl
 · change (∏i,((É i).val+1))*card (W b) ≤ card Q
   simp only [Ë,Ç,←C.Kn]
   exact Ě.ė.le
 · exact yi H Ä C.῁
 · exact ((yd H C.῁).trans Ï).le
 · intro z
   rcases z with z|z <;> exact C.we _ _ _ rfl
 · refine ⟨fun i↦?_,fun _ _↦rfl,fun _↦rfl⟩
   change ext.y i^((Ê i).val+1)=ext.y i^ext.Ğ i
   rw [Ì]
 · change (∏i,((Ê i).val+1))*card H ≤ card E
   simpa only [Ì] using ext.ė.le
lemma W7 {m d : ℕ} (E : ĵ) (ė : card E=2^m)
   (rank : card (E⧸ô E)=2^d) :
   ∃ b σ,d+b ≤ m ∧ σ ≤ d ∧ σ-1 ≤ b ∧ ∃(β : ϩ d b σ)(S : Ÿ m d σ),
     ĥ (xX S β.val E):=by
 obtain ⟨b,σ,À,Á,Â,⟨C⟩⟩:=YC ė rank
 obtain ⟨S,Ã⟩:=K3 E ė C
 exact ⟨b,σ,À,Á,Â,C.β,S,Ã⟩
section
open CategoryTheory
instance zbN (n : ℕ) : Κ (Ĺ n):=(vN n).fintype
end
lemma JS {m : ℕ} (c : Ĺ (2^m)) :
   let d:=ό c
   ∃ b σ,d+b ≤ m ∧ σ ≤ d ∧ σ-1 ≤ b ∧ ∃(β : ϩ d b σ)(S : Ÿ m d σ),
     ĥ (xX S β.val (Ė c)):=by
 let G:=Ė c
 have À:=Ὀ c
 obtain ⟨d,Á⟩:=((Α À).to_quotient (frattini G)).exists_card_eq
 change (frattini G).index=2^d at Á
 have hd' : ό c=d:=by
   change Nat.log 2 (frattini G).index=d
   rw [Á,𝔵 æ]
 dsimp
 rw [hd']
 exact W7 G À (by rw [←ϒ À];exact Á)
lemma QJ (b : ℕ) : Subgroup.closure (range (Ϣ : î b→W b))=⊤ := by
 apply Ἂ
 intro v _
 rw [←ZN v]
 exact J7 (Subgroup.closure (range (Ϣ : î b→W b))) Ϣ (fun i↦Ĥ ⟨i,rfl⟩) _
lemma XL {H Q : ê} [ð H] [ð Q] [ò Q] {s : ℕ}
   (a : î s→H) (À : closure (range a)=⊤) : card (H→*Q) ≤ card Q^s:=by
 let Á (f : H→*Q) (i : î s):=f (a i)
 have Â : è Á:=by
   intro f g eq
   apply 𝔄 À
   rintro _ ⟨i,rfl⟩
   exact Ą eq i
 simpa only [Ņ,Ĭ] using Ῥ Á Â
structure VN {m d b σ} (S : Ÿ m d σ) (β : ϙ d b)
   (H Q E : ĵ) where
 ñ : î σ→H
 gen : closure (range ñ)=⊤
 π : H→*Q
 Wr : card π.ker ≤ 2^S.t
 Ē : W b→*Q
 Ž : ἕ H E S.n
 𝒡 : î S.n→H
 Ὴ : ς S.n σ→H
 𝒝 : ∀z,π (Ὴ z)=Ē (yX S β z)
 ὡ : ῢ Ž ñ (fun i↦(S.Ή i).val+1) 𝒡 Ὴ
 ė : (∏i,((S.Ή i).val+1))*card H ≤ card E
def xX.zbu {m d b σ} {S : Ÿ m d σ} {β : ϙ d b} {E H Q : ĵ}
   (D : xX S β E) (e : D.H≃*H) (v : D.Q≃*Q) : VN S β H Q E:=by
 let π := v.toMonoidHom.comp (D.π.comp e.symm.toMonoidHom)
 have À : D.π.ker.map e.toMonoidHom=π.ker:=by
   ext w
   constructor
   · rintro ⟨x,Á,rfl⟩
     change v (D.π (e.symm (e x)))=1
     rw [e.symm_apply_apply,show D.π x=1 from Á,v.map_one]
   · intro Â
     refine ⟨e.symm w,?_,e.apply_symm_apply w⟩
     apply v.injective
     exact (show v (D.π (e.symm w))=1 from Â).trans v.map_one.symm
 let z : ἕ H E S.n:={
   Ē:=D.ext.Ē.comp e.symm.toMonoidHom
   x:=D.ext.x
   ⅁:=by
     rw [῱,ϫ.mpr e.symm.surjective,←ϛ];exact D.ext.⅁ }
 refine ⟨e ∘ D.ñ,?_,π,?_,v.toMonoidHom.comp D.Ě.Ē,z,e ∘ D.ῂ,e ∘ D.῍,?_,?_,?_⟩
 · change closure (range (e.toMonoidHom ∘ D.ñ))=⊤
   rw [Β,←Ŭ (f:=e.toMonoidHom),D.gen,←ϛ,
     ϫ];exact e.surjective
 · rw [←À,ℭ e.injective];exact D.Wr
 · intro j;change v (D.π (e.symm (e (D.῍ j))))=v (D.Ě.Ē _)
   rw [e.symm_apply_apply,D.𝕡]
 · refine ⟨fun i↦?_,fun i j↦?_,fun z↦?_⟩
   · change D.ext.x i^_=D.ext.Ē (e.symm (e (D.ῂ i)))
     simpa only [e.symm_apply_apply] using D.ὡ.1 i
   · change ⁅D.ext.x i,D.ext.Ē (e.symm (e (D.ñ j)))⁆=D.ext.Ē (e.symm (e (D.῍ (.inl (i,j)))))
     simpa only [e.symm_apply_apply] using D.ὡ.2.1 i j
   · change ⁅_,_⁆=D.ext.Ē (e.symm (e (D.῍ (.inr z))))
     simpa only [e.symm_apply_apply] using D.ὡ.2.2 z
 · rw [←Ķ e.toEquiv];exact D.ė
lemma VM {I : ê} [ò I] {m d b σ} {S : Ÿ m d σ} {β : ϙ d b}
   {H Q : ĵ} (E : I→ĵ) (D : ∀i,VN S β H Q (E i))
   (sep : ∀i j,ĥ (E i≃*E j)→i=j) :
   card I≤(card H^σ*(card Q^σ*card Q^b))*
     (card H^S.n*(2^S.t)^(S.n*σ+S.n*(S.n-1)/2)):=by
 cases 𝔘 I with
 | inl h=>simp
 | inr h =>
   let À:=h.some
   let A:=(î σ→H) × (H→*Q) × (W b→*Q)
   let Á (i:I) : A:=((D i).ñ,(D i).π,(D i).Ē)
   have : ò (H→*Q):=Ř Ἁ ω
   have : ò (W b→*Q):=Ř Ἁ ω
   have Â : card A ≤ card H^σ*(card Q^σ*card Q^b):=by
     rw [Š,Š,Ņ,Ĭ]
     exact ċ _ (ġ (XL (D À).ñ (D À).gen)
       (XL Ϣ (QJ b)))
   refine (𝒴 Á _ (fun a↦?_)).trans (đ _ Â)
   let F:={i:I // Á i=a}
   by_cases hf : ĥ F
   swap
   · have : Ἱ F:=᾵.mp hf
     simp
   let j:=hf.some
   have Ã (i:F) : (D i.1).ñ=(D j.1).ñ ∧ (D i.1).π=(D j.1).π ∧ (D i.1).Ē=(D j.1).Ē:=by
     grind
   let 𝒝:=(D j.1).Ē ∘ yX S β
   have Ä:=vA (fun i:F↦(E i.1 : ê)) (fun i↦(D i.1).Ž)
     (D j.1).ñ (D j.1).gen (fun i↦(S.Ή i).val+1) (fun _↦𝔳 _)
     (D j.1).π 𝒝 (fun i↦(D i.1).𝒡) (fun i↦(D i.1).Ὴ)
     (fun i z↦by dsimp [𝒝];rw [←(Ã i).2.1,←(Ã i).2.2];exact (D i.1).𝒝 z)
     (fun i↦by rw [←(Ã i).1];exact (D i.1).ὡ)
     (fun i↦(D i.1).ė) (fun i j e↦ö (sep _ _ e))
   exact Ä.trans (ċ _ (ž (D j.1).Wr _))
section
open CategoryTheory
abbrev Έ (G:ĵ) : 𝒷:=Quotient.mk _ G
lemma Yq {G H:ĵ} (h:ĥ (G≃*H)) : Έ G=Έ H :=
 Ᾰ ⟨InducedCategory.isoMk (F:=ᾀ)
   (MulEquiv.toGrpIso (X:=G.toGrp) (Y:=H.toGrp) h.some)⟩
def VZ {G H:ĵ} (h:Έ G=Έ H) : G≃*H :=
 ((inducedFunctor ᾀ).mapIso (ℿ h).some).groupIsoToMulEquiv
lemma Z4 {I:ê} [ò I] (X:I→ĵ) {B M:ℕ}
   (À : ∀{P:ê} [ò P] (f:P→I),(∀a b,ĥ (X (f a)≃*X (f b))→a=b)→card P ≤ B)
   (ă : ∀{P:ê} [ò P] (f:P→I),è f→∀ r:I,
     (∀a,ĥ (X (f a)≃*X r))→card P ≤ M) : card I ≤ B*M:=by
 let R:=Setoid.ker (fun i↦Έ (X i))
 let P:=⅍ R
 let Á : I→P:=Quotient.mk _
 have Â : card P ≤ B:=À (fun c:P↦c.out) (fun a b h↦by
   have eq : Á a.out=Á b.out:=Ᾰ (Yq h)
   simpa only [Á,Quotient.out_eq] using eq)
 apply (𝒴 Á M (fun p↦?_)).trans (đ M Â)
 apply ă (fun a:{i:I // Á i=p}=>a.1) ῰ p.out
 intro a
 have e : Á a.1=Á p.out:=a.2.trans (Quotient.out_eq p).symm
 exact ⟨VZ (ℿ e)⟩
lemma VB {I:ê} [ò I] {m d b σ} {S : Ÿ m d σ} {β : ϙ d b}
   (E : I→ĵ) (D : ∀i,xX S β (E i))
   (sep : ∀i j,ĥ ((D i).Q≃*(D j).Q)→i=j) : card I ≤ 2^(b*S.r):=by
 have h:=Xf (fun i↦(D i).Q) (fun i↦(D i).Ě) Ϣ (QJ b)
   (fun i↦(D i).ż) (fun i↦(S.𝒣 i).val+1) (fun _↦𝔳 _) (VV S β)
   (fun i↦(D i).Y5) (fun i↦(D i).zaH) (fun i↦(D i).𝕠) sep
 exact h.trans_eq (by change (card (î b→ü 2))^S.r=_;rw [Ņ,Ĭ,Ĩ,←ŀ])
lemma XP {I:ê} [ò I] {m d b σ} {S : Ÿ m d σ} {β : ϙ d b}
   (E : I→ĵ) (D : ∀i,xX S β (E i)) {À:ĵ} (A:xX S β À)
   (Á : ∀i,ĥ ((D i).Q≃*A.Q))
   (sep : ∀i j,ĥ ((D i).H≃*(D j).H)→i=j) :
   card I ≤ 2^(S.t*(σ*(σ+1)/2+὎ A.Q)+σ*S.t.choose 2):=by
 let Q:=A.Q
 let T:=℟ S.h S.t Q
 have Â : T.Finite:=(vN (2^(S.h+S.t))).subset (by
   rintro _ ⟨G,Ç,_,rfl⟩;exact ⟨G,Ç,rfl⟩)
 have : ò T:=Â.to_subtype
 let Ã (i:I) : T:=⟨Έ (D i).H,(D i).H,(D i).῅,⟨(Á i).some.toMonoidHom.comp (D i).π,
   (Á i).some.surjective.comp (D i).Ĳ,by
     intro x È
     apply (D i).Yy
     apply (Á i).some.injective
     exact (show (Á i).some ((D i).π x)=1 from È).trans (Á i).some.map_one.symm⟩,rfl⟩
 have Ä : è Ã:=fun i j h↦sep i j ⟨VZ (ó Ĝ h)⟩
 have Å:=(Ę _ Ä).trans_eq (὾ ..)
 let a:=A.π ∘ A.ñ
 have gen : closure (range a)=⊤ := by
   rw [Β,←Ŭ,A.gen,←ϛ,ϫ]
   exact A.Ĳ
 have Æ:=kM (὘ a) (ϫ.mp ((FreeGroup.range_lift_eq_closure).trans gen))
   A.𝔱 A.𝔠 S.t
 refine Å.trans (Æ.trans ?_)
 calc
   _ ≤ ∏i ∈ ϯ S.t,2^(σ*(σ+1)/2+὎ Q+i*σ) :=
     ᾰ (fun _ _↦἟ ..)
   _=_:=by
     rw [𝓎,Ϫ,ὖ,Finset.card_range,ⅅ,
       ←𝓥,ῲ,←ὔ,ř (S.t.choose 2)]
     rfl
end
def F (x : ℝ):=x^2*(1-x)/2
def ℨ (x y z w : ℝ) :=
 x^2*(y+z-w)/2+x*y*w/2+(w*y-w^2/2)*z+w*z^2/2
def ἗ (x y z w : ℝ) :=
 x^2*(y+z-w)/2+(w*y-w^2/2)*z+w*z^2/2
lemma ßN (x : ℝ) : 2/27 - F x=(x-2/3)^2*(x+1/3)/2:=by unfold F; ring
lemma ßO {x y z w : ℝ} (hs : x+y+z=1) (hx : 3/5 ≤ x)
   (hy : 0 ≤ y) (hz : 0 ≤ z) (À : 0 ≤ w) : ℨ x y z w ≤ F x:=by
 have h0 : 0 ≤ x:=by linarith
 have h1 : x ≤ 1:=by linarith
 have h : x/2-x^2+(1-3*x/2)*z-z^2/2-w*z/2 ≤ 0:=by
   nlinarith
 have hy' : y=1-x-z:=by linarith
 unfold ℨ F
 rw [hy']
 nlinarith only [mul_nonpos_of_nonneg_of_nonpos À h]
lemma YN {x y : ℝ} (À : 0 ≤ x) (Á : x ≤ y) (hy : y ≤ 2/3) : F x ≤ F y:=by
 have Â : x^2+x*y+y^2 ≤ 3*y*(x+y)/2:=by nlinarith only [Γ (ᾉ.mpr Á) (show 0 ≤ 2*x+y by linarith)]
 have Ã : x^2+x*y+y^2 ≤ x+y:=by nlinarith only [Â,Γ (show 0 ≤ 2-3*y by linarith) (add_nonneg À (À.trans Á))]
 unfold F
 nlinarith only [Γ (ᾉ.mpr Á) (ᾉ.mpr Ã)]
def ῦ (x w : ℝ):=F x+w*(1-2*x)/2-w^2*(1-x)/2
lemma JZ {x y z w : ℝ} (hs : x+y+z=1) (À : 0 ≤ w)
   (Á : w ≤ y) : ἗ x y z w ≤ ῦ x w:=by
 have Â : z=1-x-y:=by linarith
 unfold ἗ ῦ F
 rw [Â]
 nlinarith only [Γ (Γ À (À.trans Á)) (ᾉ.mpr Á)]
lemma WN {x w : ℝ} (_ : 0 ≤ x) (_ : 0 ≤ w) (À : w ≤ x)
   (hx' : x ≤ 1/2) : ῦ x w ≤ 1/16:=by
 by_cases hlow : x ≤ 2/7
 · have Á : 0 ≤ 1-4*x+2*x^2:=by
     have h : 0 ≤ (2/7-x)*(4-2*(x+2/7)):=by
       apply Γ <;> linarith
     nlinarith only [h]
   have Â : 0 ≤ (1-2*x)-(1-x)*(w+x):=by
     nlinarith only [Á,Γ (ᾉ.mpr À) (show 0 ≤ 1-x by linarith)]
   unfold ῦ F
   nlinarith only [Γ (ᾉ.mpr À) Â,Ἃ (x-1/4)]
 · have Ã : 2/7 ≤ x:=by linarith
   have b : 0 ≤ 4*((x-1/2)^2+(1/2-x)*(3/14)+(3/14)^2)+2:=by
     nlinarith only [Ἃ (x-1/2),hx']
   have Ä : 0 ≤ 4*x^3-6*x^2+5*x-1:=by
     nlinarith only [Γ (ᾉ.mpr Ã) b]
   have Å : 16*(1-x)*(ῦ x w-1/16) ≤ 0:=by
     unfold ῦ F
     nlinarith only [Γ (show 0 ≤ 1-2*x by linarith) Ä,
       Ἃ (2*(1-x)*w-(1-2*x))]
   by_contra! h
   exact (not_lt_of_ge Å) (mul_pos (by linarith) (sub_pos.mpr h))
lemma ßP {x y z w : ℝ} (À : x+y+z=1) (Á : 0 ≤ x) (Â : x ≤ 3/5)
   (Ã : 0 ≤ w) (Ä : w ≤ y) (Å : w ≤ x) (hz : 0 ≤ z) : ἗ x y z w ≤ 9/125:=by
 by_cases hm : x ≤ 1/2
 · exact ((JZ À Ã Ä).trans (WN Á Ã Å hm)).trans (by norm_num)
 · have Æ : z=1-x-y:=by linarith
   have Ç : ἗ x y z w ≤ F x:=by
     have È : 0 ≤ w*(2*x-1+y^2)+w^2*z:=by
       nlinarith
     rw [Æ] at È ⊢
     unfold ἗ F
     nlinarith only [È]
   have É:=YN Á Â (by norm_num : (3:ℝ)/5 ≤ 2/3)
   exact Ç.trans (É.trans (by norm_num [F]))
lemma QC {x y z w ε : ℝ} (À : x+y+z=1) (Á : 3/5 ≤ x)
   (Â : 0 ≤ y) (Ã : 0 ≤ z) (Ä : 0 ≤ w) (hε : ε^2 ≤ (x-2/3)^2) :
   ℨ x y z w ≤ 2/27-7*ε^2/15:=by
 have Å : (14:ℝ)/15 ≤ x+1/3:=by linarith
 linarith only [ßO À Á Â Ã Ä,ßN x,hε,(mul_le_mul_of_nonneg_left Å (Ἃ (x-2/3)))]
def ᾪ (d b u q : ℕ) : ℕ :=
 (b-q)*d.choose 2+(d.choose 2)*u+(q*b-q.choose 2)*u+q*u.choose 2
lemma ßQ {m d : ℕ} (À : 0 < m)
   (out : ¬(1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d)) :
   (1/3000:ℝ)^2≤((d:ℝ)/m-2/3)^2:=by
 have Á : (0:ℝ) < m:=by exact_mod_cast À
 have Â : 3000*d+m ≤ 2000*m ∨ 2000*m+m ≤ 3000*d:=by omega
 rcases Â with h|h
 · have Ã : 3000*(d:ℝ)+m ≤ 2000*m:=by exact_mod_cast h
   have h3 : (d:ℝ)/m ≤ 2/3-1/3000:=(div_le_iff₀ Á).mpr (by linarith)
   nlinarith only [Γ (show 0 ≤ 2/3-(d:ℝ)/m-1/3000 by linarith)
     (show 0 ≤ 2/3-(d:ℝ)/m+1/3000 by linarith)]
 · have Ã : 2000*(m:ℝ)+m ≤ 3000*d:=by exact_mod_cast h
   have h2 : (2/3+1/3000:ℝ) ≤ d/m:=(le_div_iff₀ Á).mpr (by linarith)
   nlinarith only [Γ (show 0≤(d:ℝ)/m-2/3-1/3000 by linarith)
     (show 0≤(d:ℝ)/m-2/3+1/3000 by linarith)]
lemma yJ {m d b u q : ℕ} (À : 0 < m) (sum : d+b+u=m)
   (Á : q ≤ b) (Â : q ≤ d)
   (out : ¬(1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d)) :
   27*100000000*ᾪ d b u q+27*m^3 ≤ 2*100000000*m^3:=by
 have Ã : (0:ℝ) < m:=by exact_mod_cast À
 let x : ℝ := d/m
 let y : ℝ := b/m
 let z : ℝ := u/m
 let w : ℝ := q/m
 have Ä : x+y+z=1:=by
   have H : (d:ℝ)+b+u=m:=by exact_mod_cast sum
   dsimp [x,y,z];rw [←add_div,←add_div,H,div_self Ã.ne']
 have Å : 0 ≤ x:=by dsimp [x];positivity
 have Æ : 0 ≤ y:=by dsimp [y];positivity
 have Ç : 0 ≤ z:=by dsimp [z];positivity
 have È : 0 ≤ w:=by dsimp [w];positivity
 have É : w ≤ x:=𝕞 (by exact_mod_cast Â) Ã.le
 have Ê : w ≤ y:=𝕞 (by exact_mod_cast Á) Ã.le
 have Ë : ἗ x y z w ≤ 2/27-1/100000000:=by
   by_cases hi : 3/5 ≤ x
   · have h:=QC Ä hi Æ Ç È (ßQ À out)
     have h8 : ἗ x y z w ≤ ℨ x y z w:=by
       unfold ἗ ℨ
       nlinarith only [Γ (Γ Å Æ) È]
     linarith
   · have h:=ßP Ä Å (le_of_not_ge hi) È Ê É Ç
     linarith
 have Ì : ἗ x y z w*(m:ℝ)^3 =
     (d:ℝ)^2*(b+u-q)/2+((q:ℝ)*b-(q:ℝ)^2/2)*u+(q:ℝ)*u^2/2:=by
   dsimp [x,y,z,w,἗]
   field_simp [Ã.ne']
 have Í : (ᾪ d b u q : ℝ) ≤ ἗ x y z w*(m:ℝ)^3:=by
   have Î : q.choose 2 ≤ q*b:=by
     rw [ὔ]
     exact (𝓤 ..).trans (ċ _ ((἟ ..).trans Á))
   rw [Ì,ᾪ]
   push_cast [Nat.cast_sub Á,Nat.cast_sub Î,Nat.cast_choose_two]
   nlinarith only [Γ (show 0≤(b:ℝ)-q by exact ᾉ.mpr (by exact_mod_cast Á))
     (𝔪 d (α:=ℝ)),Γ (𝔪 d (α:=ℝ)) (𝔪 u (α:=ℝ))]
 have Ï:=𝕟 Ë (show 0≤(m:ℝ)^3 by positivity)
 have Ð : 27*100000000*(ᾪ d b u q : ℝ)+27*(m:ℝ)^3 ≤ 2*100000000*(m:ℝ)^3:=by
   linarith only [Í,Ï]
 exact_mod_cast Ð
lemma JU (a b : ℕ) :
   (a+b).choose 2=a.choose 2+a*b+b.choose 2:=by
 induction b with
 | zero=>simp
 | succ b À =>
   rw [Nat.add_succ,𝓗,𝓗 b,
     ℶ,ℶ,À]
   ring
lemma Z2 {m d b σ n q ν t u : ℕ} (hdb : d+b ≤ m)
   (hu : u=m-d-b) (À : t ≤ u) (Á : n+σ ≤ d) (hq : q=σ-1) (Â : q ≤ b)
   (hν : ν+q.choose 2≤σ*b) :
   t*(σ*(σ+1)/2+ν)+σ*t.choose 2+t*(n*σ+n.choose 2) ≤
     d.choose 2*u+(q*b-q.choose 2)*u+q*u.choose 2+4*m^2:=by
 have Ã (a : ℕ) : a.choose 2 ≤ a*a:=by
   rw [ὔ]
   exact (𝓤 _ _).trans (ċ _ (἟ ..))
 have h4:=(Ã q).trans (ċ q Â)
 have hσ : σ ≤ q+1:=by omega
 have hs : σ*b ≤ q*b+b:=by simpa [Ώ] using ἳ b hσ
 have Ä : ν ≤ q*b-q.choose 2+b:=by omega
 have Å : σ*(σ+1)/2=σ.choose 2+σ := by
   calc
     _=(σ+1).choose 2:=by rw [ὔ];simp [ř]
     _=_:=by rw [𝓗,ℶ,add_comm]
 have Æ:=𝖃 2 Á
 rw [JU] at Æ
 have Ç : σ*(σ+1)/2+(n*σ+n.choose 2) ≤ d.choose 2+σ := by rw [Å];omega
 have È : u ≤ m:=by omega
 have É : σ ≤ m:=by omega
 have Ê:=À.trans È
 have Ë : b ≤ m:=by omega
 have tσ := ġ Ê É
 nlinarith only [(ċ t Ç),(ċ t Ä),tσ,(ġ Ê Ë),(ġ hσ (𝖃 2 À)),(Ã u).trans (ġ È È),(ċ (d.choose 2) À),(ċ (q*b-q.choose 2) À)]
lemma Vl {I:ê} [ò I] {m d b σ} {S : Ÿ m d σ} {β : ϙ d b}
   (E : I→ĵ) (D : ∀i,xX S β (E i)) (À : d+b ≤ m) (Á : σ-1 ≤ b)
   (sep : ∀i j,ĥ (E i≃*E j)→i=j) :
   let t:=m-d-b
   card I ≤ 2^(d.choose 2*t+((σ-1)*b-(σ-1).choose 2)*t+(σ-1)*t.choose 2+9*m^2):=by
 cases 𝔘 I with
 | inl h=>simp
 | inr h =>
   let q := σ-1
   let u:=m-d-b
   let L := σ*b-q.choose 2
   let Â:=S.t*(σ*(σ+1)/2+L)+σ*S.t.choose 2
   let Ã:=S.t*(S.n*σ+S.n.choose 2)
   have Ä : L+q.choose 2≤σ*b:=by
     have Å : q.choose 2 ≤ q*b:=by
       rw [ὔ]
       exact (𝓤 ..).trans (ċ _ ((἟ ..).trans Á))
     dsimp [L];rw [Nat.sub_add_cancel (Å.trans (ἳ b (἟ σ 1)))]
   have hd : d ≤ m:=by omega
   have Æ : b ≤ m:=by omega
   have Ç : σ ≤ m:=by have:=S.ⅎ;omega
   have È : S.n ≤ m:=by have:=S.ⅎ;omega
   have h6:=Z2 À (u:=u) rfl (D h.some).Ε S.ⅎ (q:=q) rfl Á Ä
   have É : card I ≤ 2^(m^2)*(2^Â*2^(4*m^2+Ã)):=by
     apply Z4 (fun i↦(D i).Q)
     · intro P _ f Ð
       exact (VB (fun i↦E (f i)) (fun i↦D (f i)) Ð).trans
         (ß (by simpa only [Ű] using ġ Æ (S.𝔶.trans Ç)))
     · intro P _ f Ñ r Ò
       apply Z4 (fun i:P↦(D (f i)).H)
       · intro J _ g Ó
         have Ê:=XP (fun i:J↦E (f (g i))) (fun i↦D (f (g i))) (D r) (fun i↦Ò (g i)) Ó
         have gen : closure (range ((D r).π ∘ (D r).ñ))=⊤ := by
           rw [Β,←Ŭ,(D r).gen,←ϛ,ϫ]
           exact (D r).Ĳ
         have h8:=wO _ gen (D r).𝔠 (D r).š (D r).zak Á
         have Ë : ὎ (D r).Q ≤ L:=by dsimp [L,q];omega
         exact Ê.trans (ß (ᾱ
           (ċ _ (𝔔 Ë _)) _))
       · intro J _ g Ô s Õ
         let H:=(D (f s)).H
         let Q:=(D r).Q
         let M (i:J) : VN S β H Q (E (f (g i))) :=
           (D (f (g i))).zbu (Õ i).some (Ò (g i)).some
         have ext:=VM (fun i↦E (f (g i))) M (fun i j e↦Ô (Ñ (sep _ _ e)))
         have Ì:=(D (f s)).῅.le.trans (ß S.⅊)
         have Í:=(D r).𝔱.le.trans (ß ((𝔤 ..).trans S.⅊))
         have Î {X l : ℕ} (a : X ≤ 2^m) (c : l ≤ m) : X^l ≤ 2^(m^2):=by
           refine (𝔗 a _).trans ?_;rw [←ŀ,Ű];exact ß (𝔖 _ c)
         have Ï : (2^S.t)^(S.n*σ+S.n*(S.n-1)/2)=2^Ã:=by rw [←ŀ,←ὔ]
         apply ext.trans
         rw [Ï]
         refine (ġ (ġ (Î Ì Ç) (ġ (Î Í Ç) (Î Í Æ)))
             (đ _ (Î Ì È))).trans_eq ?_
         simp only [←û]
         congr 1;ring
   refine É.trans ?_
   rw [←û,←û]
   apply ß
   dsimp [Â,Ã,u,q,L] at *
   omega
abbrev ℩ (m d σ : ℕ):=î (σ+1) × î (d+1) × î (m+1) × î (m+1)
abbrev WH (m d σ : ℕ) (v : ℩ m d σ) :=
 (î v.1.val → î (2^m)) × (î v.2.1.val → î (2^m)) ×
 (î v.1.val → V d) × (î σ → V d) × (î v.2.1.val → V d)
abbrev 𝕈 (m d σ : ℕ):=(v : ℩ m d σ) × WH m d σ v
def ℀ {m d σ : ℕ} (x : Ÿ m d σ) : 𝕈 m d σ :=
 ⟨(⟨x.r,by have:=x.𝔶;omega⟩,⟨x.n,by have:=x.ⅎ;omega⟩,
   ⟨x.h,by have:=x.⅊;omega⟩,⟨x.t,by have:=x.⅊;omega⟩),
   x.𝒣,x.Ή,x.WC,x.𝔹,x.𝒤⟩
def QZ {m d σ : ℕ} (v : 𝕈 m d σ) : Ἳ (Ÿ m d σ) :=
 if hn : v.1.2.1.val+σ ≤ d then
   if ht : v.1.2.2.1.val+v.1.2.2.2.val ≤ m then
     some ⟨v.1.1.val,v.1.2.1.val,v.1.2.2.1.val,v.1.2.2.2.val,by have:=v.1.1.isLt;omega,hn,ht,
       v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2⟩
   else none
 else none
lemma V5 {m d σ : ℕ} (x : Ÿ m d σ) : QZ (℀ x)=some x:=by
 cases x with
 | mk r n h t hr À Á a b c e f=>simp [℀,QZ,À,Á]
lemma JH {m d σ : ℕ} : è (@℀ m d σ):=by
 intro x y h
 exact Option.some.inj ((V5 x).symm.trans ((ó QZ h).trans (V5 y)))
instance (m d σ : ℕ) : ò (Ÿ m d σ):=Ř ℀ JH
lemma ßR {m d σ : ℕ} (À : σ ≤ d) (Á : d ≤ m) :
   card (Ÿ m d σ) ≤ 2^(10*m^2+10):=by
 have Ἠ:=Ę (@℀ m d σ) JH
 apply Ἠ.trans
 rw [ϭ]
 have Â (v : ℩ m d σ) : card (WH m d σ v) ≤ 2^(5*m^2):=by
   have r : v.1.val ≤ m:=by have:=v.1.isLt;omega
   have n : v.2.1.val ≤ m:=by have:=v.2.1.isLt;omega
   have s:=À.trans Á
   simp only [WH,Š,Ņ,Ĭ,V,Ĩ,
     ←ŀ,←û]
   apply ß
   nlinarith only [ġ (le_refl m) r,ġ (le_refl m) n,
     ġ Á r,ġ Á s,ġ Á n]
 apply (ϝ (g:=fun _↦2^(5*m^2)) (fun v _↦Â v)).trans
 rw [ὖ,Ϟ,←é,ⅅ]
 have n : m+1 ≤ 2^m:=ῴ
 have b : card (℩ m d σ) ≤ 2^(4*m):=by
   simp only [℩,Š,Ĭ]
   calc
     _ ≤ 2^m*(2^m*(2^m*2^m)):=ġ ((ᾱ (À.trans Á) 1).trans n)
       (ġ ((ᾱ Á 1).trans n) (ġ n n))
     _=_:=by rw [←û,←û,←û];congr 1;omega
 apply (đ _ b).trans
 rw [←û]
 apply ß
 nlinarith only [Nat.le_self_pow (by decide : 2≠0) m]
lemma Xw {I:ê} [ò I] {m d b σ} (E : I→ĵ)
   (À : ∀i,∃(β:ϩ d b σ) (S:Ÿ m d σ),ĥ (xX S β.val (E i)))
   (Á : d+b ≤ m) (Â : σ ≤ d) (Ã : σ-1 ≤ b) (sep : ∀i j,ĥ (E i≃*E j)→i=j) :
   card I ≤ 2^(ᾪ d b (m-d-b) (σ-1)+13*(m.sqrt+1)*m^2+19*m^2+19):=by
 let : ò (V d→ₗ[K]V b):=Ř Ἁ ω
 let : ò (ϙ d b):=Ř Ἁ ω
 let : ò (ϩ d b σ):=inferInstanceAs (ò (Subtype _))
 choose β S H using À
 let Ä (i:I) : ϩ d b σ × Ÿ m d σ := (β i,S i)
 let q := σ-1
 let u:=m-d-b
 let P:=d.choose 2*u+(q*b-q.choose 2)*u+q*u.choose 2+9*m^2
 have Å:=𝒴 Ä (2^P) (fun a↦by
   let F:={i:I // Ä i=a}
   have D (i:F) : xX a.2 a.1.val (E i.1):=by
     have eq:=i.2
     rw [←(ó Prod.fst eq),←(ó Prod.snd eq)];exact (H i.1).some
   exact Vl (fun i:F↦E i.1) D Á Ã (fun i j e↦ö (sep _ _ e)))
 have Æ : d ≤ m:=by omega
 have Ç : b ≤ m:=by omega
 rw [Š] at Å
 refine Å.trans ((đ _ (ġ (Jv Æ Ç) (ßR Â Æ))).trans ?_)
 rw [←û,←û]
 apply ß
 dsimp [P,q,u,ᾪ]
 omega
lemma Vw (C J : ℕ) : ∀ᶠ m:ℕ in atTop,
   J*(13*(m.sqrt+1)*m^2+C*m^2+C+3*m) ≤ m^3:=by
 let B:=J*(29+2*C)
 filter_upwards [eventually_ge_atTop (max 1 (B*B))] with m Ç
 have À : 1 ≤ m:=(le_max_left _ _).trans Ç
 have Á : 1 ≤ m.sqrt:=Nat.le_sqrt.mpr À
 have Â : B ≤ m.sqrt:=Nat.le_sqrt.mpr ((le_max_right _ _).trans Ç)
 have Ã:=(đ m.sqrt Â).trans (Nat.sqrt_le m)
 have Ä:=đ (m^2) Ã
 have Å : 1 ≤ m^2:=Nat.one_le_pow _ _ À
 have mq' : m ≤ m^2:=by nlinarith only [đ m À]
 have Æ : 13*(m.sqrt+1)*m^2+C*m^2+C+3*m ≤ (29+2*C)*m.sqrt*m^2:=by
   have h:=đ (m^2) (ċ (16+2*C) Á)
   have c:=ċ C Å
   nlinarith only [h,c,mq']
 have h:=ċ J Æ
 dsimp [B] at Ä
 nlinarith only [Ä,h]
lemma Z9 (C : ℕ) :
   ∀ᶠ m:ℕ in atTop,
   ∀ {I : ê} [Κ I] (f : I→ℕ),
     Fintype.card I≤(m+1)^3 →
     (∀i,f i=0 ∨ ∃d b u q,d+b+u=m ∧ q ≤ b ∧ q ≤ d ∧
       ¬(1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d) ∧
       f i ≤ 2^(ᾪ d b u q+13*(m.sqrt+1)*m^2+C*m^2+C)) →
     (∑i,f i)^(27*ζ)*2^(m^3) ≤ 2^(2*ζ*m^3):=by
 filter_upwards [Vw C (27*ζ),eventually_ge_atTop 1] with m Ë Ì
 intro I _ f card Å
 cases 𝔘 I with
 | inl h=>simp [ζ]
 | inr h =>
   obtain ⟨i,_,Æ⟩:=𝔉 univ f 𝓖
   have À : ∑i,f i ≤ 2^(3*m)*f i:=by
     have Á:=𝔈 univ f (f i) Æ
     rw [Ϟ,ⅅ] at Á
     have Â:=ž (show m+1 ≤ 2^m from ῴ) 3
     rw [←ŀ,ř m] at Â
     exact Á.trans (đ _ (card.trans Â))
   rcases Å i with zero|⟨d,b,u,q,Ç,È,É,out,Ê⟩
   · rw [zero,Nat.mul_zero] at À
     simp [Nat.le_zero.mp À, ζ]
   · have Ã:=yJ Ì Ç È É out
     have Ä:=À.trans (ċ _ Ê)
     rw [←û] at Ä
     apply (đ _ (ž Ä _)).trans
     rw [←ŀ,←û]
     apply ß
     have : ζ = 100000000 := rfl; nlinarith only [Ã,Ë,this]
section
open Filter
lemma KL {m : ℕ} (a b : Ĺ (2^m)) (e : ĥ (Ė a ≃* Ė b)) : a=b:=by
 apply ö
 rw [←a.2.choose_spec.2,←b.2.choose_spec.2]
 apply Ᾰ
 exact ⟨CategoryTheory.InducedCategory.isoMk (F:=ᾀ)
   (MulEquiv.toGrpIso (X:=(Ė a).toGrp) (Y:=(Ė b).toGrp) e.some)⟩
lemma YL : ∀ᶠ m:ℕ in atTop,
   (card {c:Ĺ (2^m) // ¬Ū m (ό c)})^(27*ζ) *
     2^(m^3) ≤ 2^(2*ζ*m^3):=by
 filter_upwards [Z9 19] with m Ä
 let I:={c:Ĺ (2^m) // ¬Ū m (ό c)}
 let J:=î (m+1) × î (m+1) × î (m+1)
 let d (i:I):=ό i.1
 choose b σ db sd qb frames using fun i:I↦JS i.1
 let À (i:I) : J:=(⟨d i,by have:=db i;change d i+b i ≤ m at this;omega⟩,
   ⟨b i,by have:=db i;omega⟩,⟨σ i,by have:=sd i;have:=db i;omega⟩)
 let C (j:J):={i:I // À i=j}
 let f (j:J):=card (C j)
 have Á : card I=∑j:J,f j:=by
   rw [←ϭ]
   exact (Ķ (Equiv.sigmaFiberEquiv À)).symm
 rw [Á]
 apply Ä f (by dsimp [J];simp [ϊ,ἶ])
 intro j
 by_cases hj : ĥ (C j)
 swap
 · left
   have : Ἱ (C j):=᾵.mp hj
   exact Nat.card_of_isEmpty
 right
 let r:=hj.some.1
 have Â (i:C j) : d i.1=d r ∧ b i.1=b r ∧ σ i.1=σ r:=by
   grind
 have s : σ r ≤ d r:=sd r
 have Ã : d r+b r ≤ m:=db r
 refine ⟨d r,b r,m-d r-b r,σ r-1,by omega,qb r,by omega,r.2,?_⟩
 let e:=(Fintype.equivFin (C j)).symm
 change card (C j)≤_
 rw [←Ķ e]
 refine Xw (fun i↦Ė (e i).val.1) ?_ Ã s (qb r) ?_
 · intro i
   rw [←(Â (e i)).1,←(Â (e i)).2.1,←(Â (e i)).2.2]
   exact frames (e i).val
 · intro i k h
   exact e.injective (ö (ö (KL _ _ h)))
end
open Filter
lemma ww : ∀ᶠ m:ℕ in atTop,∀ C : Ŝ (Ĺ (2^m)),
   (∀c∈C,¬Ū m (ό c)) →
   (4*C.ncard)^27*2^(9*m^2) ≤ 2^(2*m^3):=by
 filter_upwards [YL,eventually_ge_atTop (100*ζ)] with m Æ Ç
 intro C Å
 let X:={c:Ĺ (2^m) // ¬Ū m (ό c)}
 let À : C→X:=fun c↦⟨c.1,Å c.1 c.2⟩
 have Á : C.ncard ≤ card X:=by
   rw [←὾]
   exact Ę À (fun _ _ e↦ö (ó (fun v:X↦v.1) e))
 have Â : (54+9*m^2)*ζ ≤ m^3:=by
   have Ã : 1 ≤ m^2:=Nat.one_le_pow _ _ (by have : ζ = 100000000 := rfl; omega)
   have Ä:=đ (m^2) Ç
   nlinarith only [Ã,Ä]
 apply (Nat.pow_le_pow_iff_left (show ζ ≠ 0 by decide)).mp
 calc
   _=C.ncard^(27*ζ)*2^((54+9*m^2)*ζ):=by
     have z : (4*C.ncard)^27*2^(9*m^2)=C.ncard^27*2^(54+9*m^2):=by
       ring
     rw [z,῾,←ŀ,←ŀ]
   _ ≤ (card X)^(27*ζ)*2^(m^3) :=
     ġ (ž Á _) (ß Â)
   _ ≤ 2^(2*ζ*m^3):=Æ
   _=_:=by rw [←ŀ];congr 1;ring
open CategoryTheory in
lemma 𝕎 (m : ℕ) (hm : 3 ≤ m) :
    2^(2*m^3) ≤ g (2^m)^27 * 2^(29*m^2) := by
  let k := (m+2)/3; let d := m-k
  let T := (i : î d) × î (i.1+1)
  let À (f : T → î k → ü 2) : (î d → ü 2) →+ (î d → ü 2) →+ (î k → ü 2) :=
    ⟨⟨fun x ↦ ⟨⟨fun y r ↦ ∑ p : T, x p.1 * y ⟨p.2.1, by omega⟩ * f p r, by ext r; simp⟩,
      fun _ _ ↦ by ext r; simp [Ἅ, add_mul, Ϫ]⟩,
      ᾴ fun _ ↦ funext fun _ ↦ by simp⟩,
      fun _ _ ↦ ᾴ fun _ ↦ funext fun _ ↦ by simp [add_mul, Ϫ]⟩
  have Á (f : T → î k → ü 2) (i j : î d) : À f (Pi.single i 1) (Pi.single j 1) =
      if h : j.1 < i.1+1 then f ⟨i, ⟨j.1, h⟩⟩ else 0 := by
    ext r; split_ifs with h
    · refine (𝕾 ⟨i, ⟨j.1, h⟩⟩ ?_ (by simp)).trans (by simp)
      rintro ⟨a, b⟩ _ Ð; by_cases ha : a = i
      · subst ha; simp [show (⟨b.1, by omega⟩ : î d) ≠ j from fun e ↦ Ð (Sigma.ext rfl (heq_of_eq (´ (congrArg (fun x : î d ↦ x.1) e))))]
      · simp [ha]
    · refine 𝖏 fun ⟨a, b⟩ _ ↦ ?_; by_cases ha : a = i
      · subst ha; simp [show (⟨b.1, by omega⟩ : î d) ≠ j from fun e ↦ h (congrArg (fun x : î d ↦ x.1) e ▸ b.2)]
      · simp [ha]
  let _ (f : T → î k → ü 2) : ò (ë (À f)) := ᾂ _ (ë.℈ _).symm
  let Â (f : T → î k → ü 2) : Ĺ (2^m) :=
    ⟨Quotient.mk _ (Ϯ (ë (À f))), Ϯ (ë (À f)),
      by change card (ë (À f)) = _; rw [ë.ῄ]; simp [← û, show d+k = m by omega], rfl⟩
  have Ã (c : Ĺ (2^m)) : card {f // Â f = c} ≤ 2^(m^2) := by
    let φ (f : {f // Â f = c}) : ë (À f.1) ≃* c.2.choose :=
      Iso.groupIsoToMulEquiv ((inducedFunctor ᾀ).mapIso (ℿ ((congrArg Ĝ f.2).trans c.2.choose_spec.2.symm)).some)
    let Ä (f : {f // Â f = c}) : (î d → c.2.choose) × (î k → c.2.choose) :=
      (fun i ↦ φ f ⟨Pi.single i 1, 0⟩, fun r ↦ φ f ⟨0, Pi.single r 1⟩)
    refine (Ῥ Ä fun Ò Ó h ↦ ?_).trans_eq ?_
    · have Å (i : î d) : φ Ò ⟨Pi.single i 1, 0⟩ = φ Ó ⟨Pi.single i 1, 0⟩ := congrFun (congrArg Prod.fst h) i
      have Æ (r : î k) : φ Ò ⟨0, Pi.single r 1⟩ = φ Ó ⟨0, Pi.single r 1⟩ := congrFun (congrArg Prod.snd h) r
      have Ç (f : {f // Â f = c}) a b : φ f ⟨0, a+b⟩ = φ f ⟨0, a⟩ * φ f ⟨0, b⟩ := by
        rw [← ù]; congr 1; apply ë.ext <;> simp
      have È (w : î k → ü 2) : φ Ò ⟨0, w⟩ = φ Ó ⟨0, w⟩ := by
        have É (s : į (î k)) : φ Ò ⟨0, ∑ r ∈ s, w r • Pi.single r 1⟩ = φ Ó ⟨0, ∑ r ∈ s, w r • Pi.single r 1⟩ := by
          induction s using Finset.induction with
          | empty => exact ((φ Ò).map_one).trans (φ Ó).map_one.symm
          | insert r s hrs ih =>
            rw [𝔝 hrs, Ç, Ç, ih]; congr 1
            rcases (show ∀ z : ü 2, z=0 ∨ z=1 by decide) (w r) with Ñ | Ñ
            · rw [Ñ, ϡ]; exact ((φ Ò).map_one).trans (φ Ó).map_one.symm
            · rw [Ñ, one_smul, Æ]
        rw [show w = ∑ r : î k, w r • Pi.single r 1 by ext t; simp [ἆ]]; exact É univ
      apply Ť; ext ⟨i, j⟩ r
      have Ê : φ Ò ⟨0, Ò.1 ⟨i, j⟩⟩ = φ Ò ⟨0, Ó.1 ⟨i, j⟩⟩ := by
        rw [È (Ó.1 ⟨i, j⟩)]
        by_cases ű : j.1 = i.1
        · have É (f : T → î k → ü 2) : (⟨Pi.single i 1, 0⟩ : ë (À f)) * ⟨Pi.single i 1, 0⟩ = ⟨0, f ⟨i, j⟩⟩ := by
            apply ë.ext; · ext; exact CharTwo.add_self_eq_zero _
            · simp [Á, show (⟨i.1, Nat.lt_succ_self i.1⟩ : î (i.1+1)) = j from ´ ű.symm]
          rw [← É Ò.1, ← É Ó.1, ù, ù, Å]
        · have Ë (f : T → î k → ü 2) : ⁅(⟨Pi.single i 1, 0⟩ : ë (À f)), (⟨Pi.single ⟨j.1, by omega⟩ 1, 0⟩ : ë (À f))⁆ = ⟨0, f ⟨i, j⟩⟩ := by
            rw [ë.℉, Á, Á, dif_pos j.2, dif_neg (by show ¬ i.1 < j.1 + 1; omega)]; simp
          rw [← Ë Ò.1, ← Ë Ó.1, ŋ, ŋ, Å, Å]
      exact congrFun (congrArg ë.ă ((φ Ò).injective Ê)) r
    · rw [Š, Ņ, Ņ, Ĭ, Ĭ, c.2.choose_spec.1, ← ŀ, ← ŀ, ← û, ← Ἅ, show d+k=m by omega, sq]
  have Ì : card T = d*(d+1)/2 := by
    rw [ϭ]; simp only [Ĭ]; rw [ℱ (fun i ↦ i+1), Ϫ, ῲ]
    simp; have := 𝓛 (𝔎 d).two_dvd; have := 𝓛 (𝕲 d).two_dvd
    have : d*(d-1)+2*d = d*(d+1) := by cases d; simp; simp; ring
    omega
  have Í : 2^(k*(d*(d+1)/2)) ≤ g (2^m) * 2^(m^2) := by
    calc 2^(k*(d*(d+1)/2)) = card (T → î k → ü 2) := by rw [Ņ, Ņ, Ĭ, Ĩ, Ì, ← ŀ]
      _ = ∑ c : Ĺ (2^m), card {f // Â f = c} := by rw [← ϭ]; exact Ķ ⟨fun f ↦ ⟨Â f, f, rfl⟩, fun x ↦ x.2.1, fun _ ↦ rfl, fun ⟨_, _, rfl⟩ ↦ rfl⟩
      _ ≤ ∑ _c : Ĺ (2^m), 2^(m^2) := ϝ fun c _ ↦ Ã c
      _ = g (2^m) * 2^(m^2) := by rw [ὖ, Ϟ, ἞, ← é, ὾]; rfl
  have Î : 2*m^3 ≤ 27*(k*(d*(d+1)/2))+2*m^2 := by
    have Ï := 𝓛 (𝕲 d).two_dvd
    set q := m/3; have := Nat.div_add_mod m 3; have := Nat.mod_lt m (by decide : 0 < 3)
    suffices 4*m^3 ≤ 27*k*(d*(d+1))+4*m^2 by
      have : 2*(27*(k*(d*(d+1)/2))) = 27*k*(d*(d+1)) := by calc _ = 27*k*(2*(d*(d+1)/2)) := by ring
        _ = _ := by rw [Ï]
      omega
    rcases (show m%3=0 ∨ m%3=1 ∨ m%3=2 by omega) with h | h | h
    · rw [show m=3*q by omega, show k=q by omega, show d=2*q by omega]; nlinarith
    · rw [show m=3*q+1 by omega, show k=q+1 by omega, show d=2*q by omega]; nlinarith
    · rw [show m=3*q+2 by omega, show k=q+1 by omega, show d=2*q+1 by omega]; nlinarith
  calc 2^(2*m^3) ≤ 2^(27*(k*(d*(d+1)/2))+2*m^2) := ß Î
    _ = (2^(k*(d*(d+1)/2)))^27 * 2^(2*m^2) := by rw [û, ← ŀ, ὜ 27]
    _ ≤ (g (2^m) * 2^(m^2))^27 * 2^(2*m^2) := ἳ _ (𝔗 Í 27)
    _ = g (2^m)^27 * 2^(29*m^2) := by rw [῾, mul_assoc, ← ŀ, ← û]; congr 2; ring
theorem OMA_E1160_D.sol :
  ∃ C : ℕ, ∀ a m : ℕ, 3 ≤ m → a ≤ m →
    2^(2*m^3) * Erdos1160.g (2^a)^27 ≤ Erdos1160.g (2^m)^27 * 2^(2*a^3 + C*(m+1)^2) := by
  have À : ∀ᶠ m : ℕ in Filter.atTop, g (2^m)^27 ≤ 2^(2*m^3 + 243*(m+1)^2) := by
    filter_upwards [Qw, ww] with m Æ Ê
    let C : Ŝ (Ĺ (2^m)) := {c | Ū m (ό c)}
    have Á : Cᶜ.ncard^27 ≤ 2^(2*m^3 + 216*(m+1)^2) := by
      have Â := Ê Cᶜ (fun _ h ↦ h)
      calc Cᶜ.ncard^27 ≤ (4*Cᶜ.ncard)^27 := ž (by omega) _
        _ ≤ (4*Cᶜ.ncard)^27 * 2^(9*m^2) := 𝕫 _ (ź _)
        _ ≤ 2^(2*m^3) := Â
        _ ≤ _ := ß (𝔤 ..)
    have h0 : card (Ĺ (2^m)) ≤ C.ncard + Cᶜ.ncard := by
      simpa only [Set.union_compl_self, Set.ncard_univ] using 𝖓 C Cᶜ
    let v := max C.ncard Cᶜ.ncard
    have Ã : v^27 ≤ 2^(2*m^3 + 216*(m+1)^2) := by
      rcases le_total C.ncard Cᶜ.ncard with h | h <;> simp only [v, max_eq_right, max_eq_left, h]
      · exact Á
      · exact Æ
    have Ä : card (Ĺ (2^m)) ≤ 2*v := by have := le_max_left C.ncard Cᶜ.ncard; have := le_max_right C.ncard Cᶜ.ncard; omega
    calc _ ≤ (2*v)^27 := ž Ä _
      _ = 2^27*v^27 := ῾ ..
      _ ≤ 2^27*2^(2*m^3 + 216*(m+1)^2) := ċ _ Ã
      _ = 2^(2*m^3 + 216*(m+1)^2 + 27) := by rw [← û, add_comm]
      _ ≤ _ := ß (by nlinarith [Ὓ m])
  obtain ⟨N, È⟩ := eventually_atTop.mp À
  let K := ∑ j ∈ ϯ N, g (2^j)^27
  let B := 243 + K
  have Å (a : ℕ) : g (2^a)^27 ≤ 2^(2*a^3 + B*(a+1)^2) := by
    by_cases Ç : N ≤ a
    · exact (È a Ç).trans (ß (by dsimp [B]; nlinarith))
    · have Â : g (2^a)^27 ≤ K := 𝕽 (f := fun j ↦ g (2^j)^27) (fun _ _ ↦ Ὓ _) (℻.mpr (by omega))
      have Æ : K ≤ B*(a+1)^2 := by have Ä : 1 ≤ (a+1)^2 := 𝔟 (by positivity); exact (by dsimp [B]; omega : K ≤ B).trans (by simpa using ċ B Ä)
      exact ῴ.le.trans (ß (by omega))
  refine ⟨B + 29, fun a m É ham ↦ ?_⟩
  have Ç := ž (show a+1 ≤ m+1 by omega) 2
  calc 2^(2*m^3) * g (2^a)^27
      ≤ (g (2^m)^27 * 2^(29*m^2)) * 2^(2*a^3 + B*(a+1)^2) := ġ (𝕎 m É) (Å a)
    _ = g (2^m)^27 * 2^(29*m^2 + (2*a^3 + B*(a+1)^2)) := by simp only [û]; ring
    _ ≤ _ := ċ _ (ß (by nlinarith only [ċ B Ç, ċ 29 (ž (show m ≤ m+1 by omega) 2)]))

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H1_R1.H1 :=
  OMA_E1160_D.sol
