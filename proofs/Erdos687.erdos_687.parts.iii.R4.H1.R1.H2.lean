import OMAReductions.R_Erdos687_erdos_687_parts_iii_R4_H1_R1
import Mathlib
open scoped Classical
noncomputable section
namespace MillsCore
open AnalyticOnNhd renaming sum_divisor_le→ℋ
open AntitoneOn renaming sum_le_integral→ℌ
open ArithmeticFunction renaming moebius→ż,abs_moebius_le_one→Ὂ,LSeries_vonMangoldt_eq_deriv_riemannZeta_div→ℎ,LSeriesSummable_moebius_iff→ℏ
open Complex renaming abs_im_le_norm→Ę,norm_real→ĉ,norm_le_abs_re_add_abs_im→ύ,abs_re_le_norm→ώ,norm_conj→į,exp→ü,norm_cpow_eq_rpow_re_of_pos→Ὃ,continuous_re→ϫ,norm_natCast→Ž,cpow_def_of_ne_zero→Ϭ,norm_deriv_le_of_forall_mem_sphere_norm_le→ᾥ,exp_add→Ϗ,normSq_apply→ἑ,normSq_eq_norm_sq→ἒ,cpow_add→ž,summable_one_div_nat_cpow→ᾦ,ofReal_log→ϭ,exp_eq_one_iff→ἓ,re→İ,mul_conj'→Ϯ,ext→ϐ,norm_I→Ὄ,norm_exp_ofReal_mul_I→Ὅ,norm_intCast→ὐ,ofReal_cpow→ἔ,conj_ofReal→ἕ,I→ŝ,norm_le_of_forall_mem_frontier_norm_le→ℐ,cpow_ne_zero_iff_of_exponent_ne_zero→ᾧ,exp_zero→ᾰ,exp_conj→Ἐ,ofReal_natCast→Ἑ,conj_I→n1,exp_nat_mul→ὑ,re_le_norm→ὒ,ofReal_exp→ὓ,zero_cpow→ὔ,ofReal_re→ὕ,borelCaratheodory_zero→ℑ,norm_exp→ᾱ,cpow_one→Ἒ,re_tsum→ὖ,reCLM→ὗ,mem_reProdIm→ᾲ,Gammaℝ_ne_zero_of_re_pos→𝓈,norm_natCast_cpow_of_pos→𝓌
open Continuous renaming aestronglyMeasurable→ᾳ
open ContinuousAt renaming continuousWithinAt→ℒ,mul→ℛ
open ContinuousOn renaming log→Ἓ
open DifferentiableAt renaming differentiableWithinAt→Ἔ,div→Ὑ,fun_sum→ᾴ
open DifferentiableOn renaming diffContOnCl→Ὓ,analyticOnNhd→ᾶ
open DifferentiableWithinAt renaming sub→ℜ
open ENat renaming recTopCoe→Ὕ
open Equiv renaming Perm→Ņ
open Filter renaming Tendsto→𝒶,atTop→𝒷,eventually_ge_atTop→𝒸
open Filter.Eventually renaming of_forall→Ċ
open Fin renaming castAdd→ņ,natAdd→Ň,sum_univ_eq_sum_range→Ὗ,addCases→ϯ
open Finset renaming mem_filter→Ý,sum_congr→Þ,sum_le_sum→â,sum_le_sum_of_subset_of_nonneg→ı,mem_Icc→ã,sum_const→ð,mul_sum→í,range→ħ,mem_product→ý,mem_range→Ď,mem_coe→Ă,card_le_card→Ģ,sum_nonneg→ē,card_le_card_of_injOn→ň,mem_image→Đ,sum_add_distrib→ŉ,sum_fiberwise_of_maps_to→Ŋ,Ico_add_one_right_eq_Icc→Ŭ,sum_range_succ→Ŕ,sum_sub_distrib→ϑ,sum_Ico_eq_sum_range→ϒ,mem_image_of_mem→ŕ,sum_comm→Ĩ,sum_product→Ŗ,sum_div→ŋ,card_le_mul_card_image→ϓ,card_range→ľ,prod_pow_eq_pow_sum→Ἕ,sum_range_succ'→ὠ,mem_insert→ᾷ,sum_mul_sum→ŭ,sum_filter_add_sum_filter_not→Ů,sum_mul→ſ,mem_Ico→Ş,sum_insert→ὡ,prod_ne_zero_iff→ὢ,prod_le_prod→ἠ,card_product→ϔ,card_univ→Α,sum_filter→Β,prod_univ_sum→ϰ,range_subset_range→Ω,card_filter→ϱ,sum_neg_distrib→ℨ,card_biUnion_le→ὣ,coe_filter→ἡ,mem_Ioo→ϕ,mem_Ioc→ϲ,sum_empty→ϖ,single_le_sum→ἢ,prod_nonneg→ἣ,mem_biUnion→ὤ,prod_const→ἤ,prod_mul_distrib→ὥ,mem_univ→ἥ,card_filter_le→ὦ,sum_singleton→K,filter_filter→ὧ,induction_on→Ὠ,card_eq_zero→Ὡ,prod_insert→Ὢ,prod_congr→Ᾰ,sum_eq_sum_Ico_succ_bot→Ᾱ,sum_image→ϳ,sum_apply→Ὣ,mem_union→Å,filter_eq_empty_iff→Ὰ,card_image_of_injOn→Ά,sum_range_reflect→ℬ,subset_union_left→ι,Icc→ℭ,mem_powersetCard→ῂ,sum_range_sub'→ῃ,sum_range_sub→ῄ,filter_subset→ῆ,card_union_le→ℯ,range_eq_Ico→ῇ,Ioc_eq_empty→s0,Ioc→ⅆ,Ioo→ⅇ
open Fintype renaming piFinset→Ĳ,mem_piFinset→Ε,card_fin→ϗ,card_piFinset→ἦ,prod_ite_eq'→Ὲ
open Function renaming Injective→ἧ,comp→Ἠ,support→Έ,mem_support→ℰ,uncurry→Ὤ
open Int renaming card_Icc→Ζ,toNat_of_nonneg→Ἡ,toNat_natCast→Ἢ,emod_nonneg→Ἣ,emod_add_mul_ediv→Ὥ,mul_ediv_cancel'→nr,lt_floor_add_one→Ὦ,emod_lt_of_pos→Ὧ,floor_le→Ἤ,eq_zero_of_abs_lt_dvd→Ὴ
open LSeries renaming term→Η,term_of_ne_zero→ℱ,norm_term_eq→Ⅎ
open List renaming ofFn→ϴ
open MeasureTheory renaming integral_const_mul→ℳ,setIntegral_const→Ή,Integrable→𝒯,integral_mono→𝓎,integral_add→𝓏,integral_nonneg→𝓐,integral_congr_ae→𝓑
open MeromorphicOn renaming divisor→Ŀ,divisor_apply→ℴ
open Metric renaming mem_closedBall→ῐ,closedBall→𝒴,sphere→𝒵,mem_sphere→𝓍
open Multiset renaming prod_X_sub_X_eq_sum_esymm→ῑ
open Nat renaming cast_nonneg→è,eq_zero_or_pos→ş,pow_le_pow_left→ŗ,log→æ,ceil_lt_add_one→Ō,gcd→Š,mul_le_mul_left→ů,le_ceil→ĳ,pow_le_pow_right→Θ,mul_le_mul_right→Ι,mul_le_mul→Ř,mul_div_cancel'→Κ,le_of_dvd→ř,lt_floor_add_one→ϵ,cast_sub→š,find→ę,one_le_iff_ne_zero→Ἥ,log_mono_right→Μ,floor_le→Ű,card_Icc→ű,pos_of_dvd_of_pos→Ἦ,div_le_self→Ϙ,cast_analyticOrderNatAt→ὰ,one_le_div_iff→Ἧ,lcm→ἰ,cast_zero→ά,mem_divisors→ἱ,lt_succ_iff→ῒ,factorial_le_pow→ὲ,zero_le→ΐ,pow_log_le_self→ϙ,add_sub_cancel→έ,lt_succ_of_le→Ϸ,gcd_dvd_right→ὴ,cast_mul→ἲ,gcd_dvd_left→ή,one_le_pow→ὶ,add_le_add→ί,le_floor→ῖ,cast_pow→ὸ,cast_one→ἳ,card_Ioc→ό,ceil→ἴ
open Ne renaming symm→Ϛ
open Pi renaming zero_apply→ὺ,add_apply→ἵ,sub_apply→ύ,neg_apply→ῗ
open Polynomial renaming roots_multiset_prod_X_sub_C→Ῐ,X→ὼ
open Prod renaming ext→ἶ
open Prod.mk renaming injEq→Ν
open Real renaming log→Ù,exp→Ú,sqrt→Ü,rpow_le_rpow_of_exponent_le→ò,norm_eq_abs→î,log_le_log→õ,log_nonneg→Ě,exp_add→þ,exp_pos→ê,log_le_sub_one_of_pos→ĩ,exp_le_exp→ÿ,one_sub_inv_le_log_of_pos→Ţ,log_mul→û,log_pow→Ā,add_one_le_exp→ŀ,rpow_le_rpow_of_nonpos→ţ,pi→c2,rpow_add→ù,rpow_def_of_pos→Ś,rpow_natCast→ă,exp_nat_mul→Ī,rpow_pos_of_pos→Ų,sqrt_nonneg→Ĵ,sqrt_le_sqrt→ĵ,rpow_le_rpow→Ķ,pi_pos→ī,le_log_iff_exp_le→ϸ,rpow_mul→đ,rpow_nonneg→ě,sin→ú,log_pos→Ξ,rpow_le_one_of_one_le_of_nonpos→ώ,one_le_rpow→Ł,mul_rpow→ģ,rpow_one→ō,sqrt_sq→ķ,exp_log→Ŏ,cos→ċ,sqrt_eq_rpow→ų,mul_self_sqrt→Ŵ,log_two_gt_d9→ś,exp_one_lt_d9→Ϲ,sin_pos_of_pos_of_lt_pi→Ϻ,summable_nat_rpow→ἷ,rpow_inv_natCast_pow→ϻ,log_div→ŵ,sqrt_pos→Ť,rpow_neg→Ο,exp_one_gt_d9→Ἰ,pi_gt_three→ἀ,exp_le_one_iff→ἁ,pi_lt_four→ἂ,circleAverage→ϛ,log_exp→Ϝ,le_sqrt_of_sq_le→Ἱ,exp_neg→ϝ,sq_sqrt→Ϟ,sqrt_mul→ἃ,log_le_rpow_div→Ῑ,one_rpow→Ὶ,log_rpow→ἄ,rpow_neg_one→ᾀ,pi_ne_zero→Ί,one_le_exp→ᾁ,rpow_sub→ἅ,log_natCast_nonneg→ῠ,div_rpow→ῡ,tendsto_log_atTop→Ἲ,neg_one_le_sin→ῢ,circleAverage_mono→𝓋
open Set renaming Finite→bt,uIcc_of_le→ť,Icc→Ĥ,uIcc→ϟ,Ioc→Ŧ,indicator→ᾂ,Ioc_subset_Icc_self→ᾃ,InjOn→Ϡ,mem_ofPred_eq→Ĭ,MapsTo→ΰ
open Set.Finite renaming mem_toFinset→Ć,coe_toFinset→ℹ
open Summable renaming of_nonneg_of_le→ŏ,tsum_le_tsum→ῤ,of_norm_bounded→ῥ
open ZMod renaming intCast_zmod_eq_zero_iff_dvd→ἆ,natCast_eq_zero_iff→ῦ
open _root_ renaming mul_le_mul_of_nonneg_left→Û,mul_le_mul_of_nonneg_right→ß,pow_le_pow_left₀→à,norm_nonneg→á,div_le_div_iff₀→ñ,div_le_iff₀→ç,div_le_div_of_nonneg_right→ĸ,abs_of_pos→é,mul_le_mul→å,div_le_div_of_nonneg_left→Ĺ,finsum_mem_eq_finite_toFinset_sum→Ŷ,differentiable_riemannZeta₁→ŷ,abs_of_nonneg→ö,le_div_iff₀→ë,norm_mul→ä,le_max_left→ï,le_trans→Ğ,differentiableAt_id→ĥ,mul_nonneg→ô,dist_eq_norm→Ĕ,sub_ne_zero→ć,le_max_right→Č,nsmul_eq_mul→ø,riemannZeta_ne_zero_of_one_le_re→ł,sq_nonneg→ì,norm_sum_le→Ą,abs_sub_abs_le_abs_sub→Ϣ,mul_one→ó,continuous_const→ϣ,one_div_le_one_div_of_le→Ϥ,norm_add_le→Ē,div_le_one→č,one_le_pow₀→ĕ,congrArg→ā,pow_le_pow_iff_left₀→ŧ,abs_nonneg→Ė,norm_sub_le→ĺ,continuousOn_const→Ἳ,add_le_add→Ĝ,pow_pos→ą,div_nonneg→ė,lt_of_lt_of_le→Ń,analyticOrderAt_eq_zero→ϥ,isOpen_compl_singleton→Ἴ,smul_eq_mul→ĭ,pow_le_pow_right₀→Ÿ,summable_nat_add_iff→Ϧ,mul_assoc→Ļ,norm_tsum_le_tsum_norm→ϧ,mul_comm→ĝ,congrFun→ď,abs_of_neg→Ő,tendsto_const_nhds→Ἀ,norm_pos_iff→Ρ,logDeriv_apply→Ἁ,integrable_exp_neg_mul_sq→Ἵ,le_or_gt→ğ,add_zero→Τ,one_mul→Ġ,sub_self→Υ,norm_div→Ħ,mul_pow→Ĉ,le_of_eq→ő,mul_div_cancel_left₀→ᾄ,div_eq_mul_one_div→Ἂ,differentiableAt_riemannZeta→Ἶ,mul_pos→ġ,abs_sub_comm→Ἷ,mul_div_assoc→Ῠ,norm_zero→Χ,div_eq_mul_inv→Ũ,zero_add→Į,one_div→ń,add_sub_cancel_left→ᾅ,abs_neg→ϊ,intervalIntegrable_const→ᾆ,sub_zero→ļ,div_mul_eq_mul_div→Ἃ,pow_nonneg→ũ,mul_ne_zero→ϋ,le_abs_self→ό,finsum_eq_sum_of_support_subset→Ῡ,norm_pow→Ź,le_of_mul_le_mul_left→ᾇ,finsum_nonneg→ź,tendsto_natCast_atTop_atTop→Ὺ,pow_ne_zero→Ϩ,div_pow→Ľ,dist_zero_right→ᾐ,continuous_iff_continuousAt→Ύ,div_div_eq_mul_div→ᾑ,eq_or_lt_of_le→ὀ,div_pos→Ἄ,mem_ball_zero_iff→Ῥ,isLittleO_log_rpow_atTop→ᾒ,mul_one_div→ῲ,map_sum→Œ,lt_div_iff₀→Ἅ,harmonic_le_one_add_log→ῳ,differentiableAt_const→ὁ,isOpen_lt→n2,closure_ball→ᾓ,abs_mul→Ŝ,sub_nonneg→ϩ,pow_succ→œ,sub_eq_zero→Ἆ,pow_mul→Ū,pow_add→ū,analyticOrderAt_mul→ᾔ,tsum_mul_left→ᾕ,integral_rpow→ῴ,riemannZeta_ne_zero_of_one_lt_re→ῶ,neg_div→ὂ,mul_div_cancel₀→ὃ,map_mul→Ż,div_mul_cancel₀→ὄ,one_le_mul_of_one_le_of_one_le→ῷ,norm_sub_norm_le→Ὸ,measurable_const→ᾖ,hasDerivAt_ofReal_cpow_const→Ό,pow_sum_div_card_le_sum_pow→Ὼ,norm_prod→ᾗ,mul_eq_zero→ᾠ,sub_eq_add_neg→ὅ,mul_div_assoc'→ᾡ,neg_abs_le→ᾢ,div_eq_iff→ᾣ,one_pow→Ϫ,lt_or_ge→Ἇ,le_of_forall_pos_le_add→Ώ,integral_complex_ofReal→ℇ,div_le_div₀→Ὀ,tendsto_rpow_neg_atTop→Ὁ,one_div_pos→ℊ,mul_add→ἐ,abs_pos→ᾤ,Finset→ℿ,Fin→ⅅ,riemannZeta→ⅈ,riemannZeta₁→ⅉ,completedRiemannZeta→ⅎ,completedRiemannZeta₀→𝒜,analyticOrderNatAt→𝒞,analyticOrderAt→𝒟,DifferentiableOn→𝒢,DifferentiableAt→𝒥,Differentiable→𝒦,ContinuousOn→𝒩,Continuous→𝒪,AnalyticOnNhd→𝒬,Summable→𝒮,IntervalIntegrable→𝒰,HasDerivAt→𝒱,logDeriv→𝒲,LSeries→𝒳,le_rfl→𝒹,abs_le→𝒻,norm_one→𝒽,mul_zero→𝒾,zero_mul→𝒿,sq_abs→𝓀,not_lt→𝓁,abs_of_nonpos→𝓂,pow_one→𝓃,zero_div→𝓅,isCompact_closedBall→𝓆,tsum_congr→𝓇,completedRiemannZeta_one_sub→𝓉,riemannZeta_def_of_ne_zero→𝓊
open intervalIntegral renaming integral_const_mul→ῧ,integral_of_le→ϡ,integral_mono_on→ἇ,norm_integral_le_of_norm_le_const→ℼ,integral_div→ℽ,integral_add→ℾ
lemma À {P:Prop} (h:P:=by positivity):P:=h
lemma Á {P:Prop} (h:P:=by linarith):P:=h
lemma Â {P:Prop} (h:P:=by omega):P:=h
lemma Ã {P:Prop} (h:P:=by norm_num):P:=h
lemma Ä {P:Prop} (h:P:=by ring):P:=h
lemma Å {P:Prop} (h:P:=by nlinarith):P:=h
lemma Æ {P:Prop} (h:P:=by gcongr):P:=h
lemma Ç {P:Prop} (h:P:=by field_simp;ring):P:=h
lemma È {P:Prop} (h:P:=by push_cast;ring):P:=h
lemma É {P Q:Prop} (h:P) (q:P → Q:=by intro h;exact_mod_cast h):Q:=q h
lemma Ê {P:Prop} (h:P:=by simp):P:=h
lemma Ë {P:Prop} (h:P:=by grind):P:=h
lemma Ì {P:Prop} (h:P:=by simp;linarith):P:=h
lemma Í {P:Prop} (h:P:=by fun_prop):P:=h
lemma Î {P:Prop} (h:P:=by ring_nf):P:=h
lemma Ï {P Q:Prop} (h:Q) (q:Q → P:=by intro;linarith):P:=q h
lemma Ð {P Q:Prop} (h:Q) (q:Q → P:=by intro;nlinarith):P:=q h
lemma Ñ {P Q R:Prop} (a:Q) (b:R) (q:Q → R → P:=by intro _ _;linarith):P:=q a b
lemma Ò {P Q R:Prop} (a:Q) (b:R) (q:Q → R → P:=by intro _ _;nlinarith):P:=q a b
lemma Ó {P Q:Prop} (h:Q) (q:Q → P:=by intro x;linarith only[x]):P:=q h
lemma Ô {P Q:Prop} (h:Q) (q:Q → P:=by intro x;nlinarith only[x]):P:=q h
lemma Õ {P Q R:Prop} (a:Q) (b:R) (q:Q → R → P:=by intro x y;linarith only[x,y]):P:=q a b
lemma Ö {P Q R:Prop} (a:Q) (b:R) (q:Q → R → P:=by intro x y;nlinarith only[x,y]):P:=q a b
abbrev Ø:=starRingEnd ℂ

section
namespace bt.au4
open Finset
def 𝓒 (k s:ℕ) (x:ⅅ s → ℤ):ⅅ k → ℤ:=λ j=>∑ i,x i^(j.val+1)
abbrev 𝓔 (s:ℕ) (A:ℿ ℤ):ℿ (ⅅ s → ℤ):=Ĳ λ _:ⅅ s=>A
def J (k s:ℕ) (A:ℿ ℤ):ℕ:=
 ((𝓔 s A ×ˢ 𝓔 s A).filter λ xy=>𝓒 k s xy.1=𝓒 k s xy.2).card
def 𝓯 (k s:ℕ) (A:ℿ ℤ) (h:ⅅ k → ℤ):ℕ:=((𝓔 s A).filter λ x=>𝓒 k s x=h).card
lemma 𝕝 (k s:ℕ) (A:ℿ ℤ) (g:(ⅅ k → ℤ) → ℕ):
  ∑ h∈(𝓔 s A).image (𝓒 k s),𝓯 k s A h*g h=∑ x∈𝓔 s A,g (𝓒 k s x):=by
 rw[ ←  Ŋ (s:=𝓔 s A) (t:=(𝓔 s A).image (𝓒 k s))
  (g:=𝓒 k s) (λ x a=>ŕ _ a)]
 apply Þ rfl
 intro h _
 rw[Þ rfl (g:=λ _=>g h) (λ x a=>by rw[(Ý.mp a).2]),
  ð,ĭ,𝓯]
lemma 𝕫 (k s:ℕ) (A:ℿ ℤ) (m:ⅅ k → ℤ):
  ((𝓔 s A ×ˢ 𝓔 s A).filter λ xy=>𝓒 k s xy.1-𝓒 k s xy.2=m).card=
   ∑ x∈𝓔 s A,𝓯 k s A (𝓒 k s x-m):=by
 rw[ϱ,Ŗ]
 apply Þ rfl
 intro x _
 rw[𝓯,ϱ]
 apply Þ rfl
 intro y _
 congr 1
 apply propext
 constructor
 ·intro h; rw[ ←  h]; abel
 ·intro h; rw[h]; abel
lemma aq7 (k s:ℕ) (A:ℿ ℤ):
  J k s A=∑ h∈(𝓔 s A).image (𝓒 k s),𝓯 k s A h^2:=by
 have a:=𝕫 k s A 0
 simp only[ļ,Ἆ] at a
 rw[J,a, ←  𝕝 k s A (λ h=>𝓯 k s A h)]
 apply Þ rfl; intro h _; ring
lemma am3 {k s:ℕ} {A:ℿ ℤ} {h:ⅅ k → ℤ} (a:h∉(𝓔 s A).image (𝓒 k s)):
  𝓯 k s A h=0:=by
 rw[𝓯,Ὡ,Ὰ]
 intro x c b
 exact a (b ▸ ŕ _ c)
lemma x5 (k s:ℕ) (A:ℿ ℤ) (m:ⅅ k → ℤ):
  ((𝓔 s A ×ˢ 𝓔 s A).filter λ xy=>𝓒 k s xy.1-𝓒 k s xy.2=m).card ≤ J k s A:=by
 set H:=(𝓔 s A).image (𝓒 k s) with n
 rw[𝕫, ←  𝕝 k s A (λ h=>𝓯 k s A (h-m)),aq7]
 have j:∑ h∈H,𝓯 k s A (h-m)^2 ≤ ∑ h∈H,𝓯 k s A h^2:=by
  have c:Ϡ (λ h:ⅅ k → ℤ=>h-m) H:=λ a _ b _ e=>by
   simpa using e
  rw[ ←  ϳ (f:=λ h=>𝓯 k s A h^2) (g:=λ h=>h-m) c]
  calc ∑ h∈H.image (λ h=>h-m),𝓯 k s A h^2
     ≤  ∑ h∈H.image (λ h=>h-m) ∪ H,𝓯 k s A h^2:=
        Finset.sum_le_sum_of_subset ι
   _ = ∑ h∈H,𝓯 k s A h^2:=by
       symm
       apply Finset.sum_subset Finset.subset_union_right
       intro h _ o
       rw[am3 o]; simp
 have d:∀ h∈H,2*(𝓯 k s A h*𝓯 k s A (h-m)) ≤ 
   𝓯 k s A h^2+𝓯 k s A (h-m)^2:=by
  intro h _
  nlinarith[ì ((𝓯 k s A h:ℤ)-𝓯 k s A (h-m))]
 have l:=â d
 rw[ ←  í,ŉ] at l
 rw[ ←  n]
 omega
section Newton
variable {F:Type*} [Field F]
lemma ac9 {k:ℕ} (b:∀ j:ℕ,0<j → j ≤ k → (j:F)≠0)
  {u v:ⅅ k → F} (h:∀ j:ℕ,0<j → j ≤ k → ∑ i,u i^j=∑ i,v i^j):
  ∀ j ≤ k,(univ.val.map u).esymm j=(univ.val.map v).esymm j:=by
 intro j
 induction j using Nat.strong_induction_on with
 | _ j ih=>
  intro f
  rcases ş j with rfl | hj0
  ·simp[Multiset.esymm]
  have c:∀ w:ⅅ k → F,(j:F)*(univ.val.map w).esymm j=(-1)^(j+1)*
    ∑ a∈antidiagonal j with a.1<j,
     (-1)^a.1*(univ.val.map w).esymm a.1*∑ i,w i^a.2:=by
   intro w
   have:=ā (MvPolynomial.aeval w) (MvPolynomial.mul_esymm_eq_sum (ⅅ k) F j)
   simp only[Ż,Œ,map_pow,map_neg,map_one,map_natCast, MvPolynomial.aeval_esymm_eq_multiset_esymm,MvPolynomial.psum,MvPolynomial.aeval_X] at this
   exact this
  have e:(j:F)*(univ.val.map u).esymm j=(j:F)*(univ.val.map v).esymm j:=by
   rw[c u,c v]
   congr 1
   apply Þ rfl
   intro a d
   rw[Ý,Finset.HasAntidiagonal.mem_antidiagonal] at d
   rw[ih a.1 d.2  Â ,h a.2  Â   Â ]
  exact mul_left_cancel₀ (b j hj0 f) e
lemma abb {k:ℕ} (a:∀ j:ℕ,0<j → j ≤ k → (j:F)≠0)
  {u v:ⅅ k → F} (h:∀ j:ℕ,0<j → j ≤ k → ∑ i,u i^j=∑ i,v i^j):
  univ.val.map u=univ.val.map v:=by
 have b:((univ.val.map u).map λ t=>ὼ-Polynomial.C t).prod=
   ((univ.val.map v).map λ t=>ὼ-Polynomial.C t).prod:=by
  rw[ῑ,ῑ]
  simp only[Multiset.card_map,Finset.card_val,Α,ϗ]
  apply Þ rfl
  intro j c
  rw[ac9 a h j (by simpa [ῒ] using c)]
 have:=ā Polynomial.roots b
 rwa[Ῐ,Ῐ] at this
lemma v3 {k:ℕ} (b:∀ j:ℕ,0<j → j ≤ k → (j:F)≠0)
  (U:ℿ (ⅅ k → F)) (c:ℕ → F)
  (a:∀ u∈U,∀ j:ℕ,0<j → j ≤ k → ∑ i,u i^j=c j):U.card ≤ k.factorial:=by
 rcases U.eq_empty_or_nonempty with rfl | ⟨am4,azn⟩
 ·simp
 have g:U.image ϴ ⊆ (ϴ am4).permutations.toFinset:=by
  intro l e
  rw[Đ] at e
  obtain ⟨u,h,rfl⟩:=e
  rw[List.mem_toFinset,List.mem_permutations, ←  Multiset.coe_eq_coe, ←  Fin.univ_val_map,
    ←  Fin.univ_val_map]
  exact abb b
   (λ j d f=>(a u h j d f).trans (a am4 azn j d f).symm)
 calc U.card=(U.image ϴ).card:=
       (Finset.card_image_of_injective _ List.ofFn_injective).symm
  _ ≤ (ϴ am4).permutations.toFinset.card:=Ģ g
  _ ≤ (ϴ am4).permutations.length:=List.toFinset_card_le _
  _=k.factorial:=by rw[List.length_permutations,List.length_ofFn]
end Newton
lemma afx (a b:ℤ) (j:ℕ):b^2∣(a+b)^j-a^j-j*a^(j-1)*b:=by
 obtain ⟨q,c⟩:=Polynomial.binomExpansion (ὼ^j:Polynomial ℤ) a b
 simp only[Polynomial.eval_pow,Polynomial.eval_X,Polynomial.derivative_X_pow, Polynomial.eval_mul,Polynomial.eval_C] at c
 exact ⟨q,by rw[c]; ring⟩
lemma ali {p:ℕ} (b:p.Prime) {k:ℕ} (c:k<p) {m:ℕ} (d:1 ≤ m)
  {u w:ⅅ k → ℤ} (a:∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j)
  (hσ:∀ j:ℕ,0<j → j ≤ k → 
   (p:ℤ)^(m+1)∣∑ i,(u i+(p:ℤ)^m*w i)^j-∑ i,u i^j):
  ∀ i,(p:ℤ)∣w i:=by
 have:=Fact.mk b
 have z:∀ j:ℕ,0<j → j ≤ k → (p:ℤ)∣∑ i,(j:ℤ)*u i^(j-1)*w i:=by
  intro j q r
  have v:=hσ j q r
  have A:(p:ℤ)^(m+1)∣∑ i,((u i+(p:ℤ)^m*w i)^j-u i^j-
    j*u i^(j-1)*((p:ℤ)^m*w i)):=by
   apply Finset.dvd_sum
   intro i _
   refine dvd_trans ?_ (afx (u i) ((p:ℤ)^m*w i) j)
   rw[Ĉ, ←  Ū]
   exact dvd_mul_of_dvd_left (pow_dvd_pow _  Â ) _
  have f:∑ i,(u i+(p:ℤ)^m*w i)^j-∑ i,u i^j=
    ∑ i,((u i+(p:ℤ)^m*w i)^j-u i^j-j*u i^(j-1)*((p:ℤ)^m*w i))+
    (p:ℤ)^m*∑ i,(j:ℤ)*u i^(j-1)*w i:=by
   rw[í, ←  ϑ, ←  ŉ]
   apply Þ rfl
   intro i _
   ring
  rw[f] at v
  have x:=(dvd_add_right A).mp v
  rw[œ] at x
  exact (mul_dvd_mul_iff_left (Ϩ m (by exact_mod_cast b.ne_zero))).mp x
 have g:ἧ λ i=>(u i:ZMod p):=by
  intro i j s
  by_contra l
  apply a i j l
  rw[ ←  ἆ]
  push_cast
  exact Ἆ.mpr s
 have B:∀ e:ⅅ k,∑ i,(u i:ZMod p)^(e:ℕ)*(w i:ZMod p)=0:=by
  intro e
  have:=z (e+1)  Â   Â 
  rw[ ←  ἆ] at this
  push_cast at this
  try simp only[έ] at this
  have l:((e:ℕ)+1:ZMod p)≠0:=by
   have D:(((e:ℕ)+1:ℕ):ZMod p)≠0:=by
    rw[Ne,ῦ]
    intro t
    have:=ř  Â  t
    omega
   exact É D
  simp_rw[Ļ] at this
  rw[ ←  í] at this
  exact (ᾠ.mp this).resolve_left l
 have n:(Matrix.vandermonde λ i=>(u i:ZMod p)).transpose.det≠0:=by
  rw[Matrix.det_transpose,Matrix.det_vandermonde]
  apply ὢ.mpr
  intro i _
  apply ὢ.mpr
  intro j E
  exact ć.mpr (λ h=>(ne_of_gt (Finset.mem_Ioi.mp E)) (g h))
 have o:Matrix.mulVec (Matrix.vandermonde λ i=>(u i:ZMod p)).transpose
   (λ i=>(w i:ZMod p))=0:=by
  ext e
  simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.vandermonde_apply, ὺ]
  exact B e
 have 𝓖:=Matrix.eq_zero_of_mulVec_eq_zero n o
 intro i
 have y:=ď 𝓖 i
 simp only[ὺ] at y
 rwa[ἆ] at y
lemma afy (k:ℕ):∑ j:ⅅ k,(k-1-j.val)=k*(k-1)/2:=by
 rw[Ὗ (λ j=>k-1-j) k,ℬ (λ j=>j) k,
  Finset.sum_range_id]
lemma ajj {p:ℕ} (d:p.Prime) {k:ℕ} (f:k<p) (I:ℿ ℤ)
  (g:∀ a∈I,∀ b∈I,(p:ℤ)^k∣a-b → a=b) (c:ⅅ k → ℤ):
  ((𝓔 k I).filter λ u=>(∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j)∧
    ∀ j:ⅅ k,(p:ℤ)^(j.val+1)∣𝓒 k k u j-c j).card ≤ 
   k.factorial*p^(k*(k-1)/2):=by
 have:=Fact.mk d
 have θ:(0:ℤ)<p:=É d.pos
 set U := (𝓔 k I).filter λ u=>(∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j)∧
       ∀ j:ⅅ k,(p:ℤ)^(j.val+1)∣𝓒 k k u j-c j with τ
 set e:(ⅅ k → ℤ) → (ⅅ k → ℤ):=λ u j=>
  ((𝓒 k k u j-c j)/(p:ℤ)^(j.val+1)) % (p:ℤ)^(k-1-j.val) with ρ
 set s:=Ĳ λ j:ⅅ k=>Finset.Ico (0:ℤ) ((p:ℤ)^(k-1-j.val))
  with z
 have B:U.image e ⊆ s:=by
  intro b η
  rw[Đ] at η
  obtain ⟨u,_,rfl⟩:=η
  rw[z,Ε]
  intro j
  rw[Ş]
  have γ:(0:ℤ)<(p:ℤ)^(k-1-j.val):=ą θ _
  exact ⟨Ἣ _ γ.ne',Ὧ _ γ⟩
 have D:s.card=p^(k*(k-1)/2):=by
  rw[z,ἦ]
  simp only[Int.card_Ico,ļ]
  rw[ ←  afy, ←  Ἕ]
  apply Ᾰ rfl
  intro j _
  rw[ ←  ὸ,Ἢ]
 have ι:∀ b∈U.image e,(U.filter λ u=>e u=b).card ≤ k.factorial:=by
  intro b _
  set E:=U.filter λ u=>e u=b with W
  set r:(ⅅ k → ℤ) → (ⅅ k → ZMod p):=λ u i=>(u i:ZMod p) with ζ
  have G:∀ u∈E,∀ v∈E,∀ j:ⅅ k,
    (p:ℤ)^k∣𝓒 k k v j-𝓒 k k u j:=by
   intro u q v o j
   rw[W,Ý] at q o
   have H:=(Ý.mp q.1).2.2 j
   have J:=(Ý.mp o.1).2.2 j
   have K:((𝓒 k k u j-c j)/(p:ℤ)^(j.val+1)) % (p:ℤ)^(k-1-j.val)=
     ((𝓒 k k v j-c j)/(p:ℤ)^(j.val+1)) % (p:ℤ)^(k-1-j.val):=by
    have δ:=ď q.2 j
    have ε:=ď o.2 j
    simp only[ρ] at δ ε
    rw[δ,ε]
   have L:=Int.ModEq.dvd K
   have M:(p:ℤ)^k=(p:ℤ)^(j.val+1)*(p:ℤ)^(k-1-j.val):=by
    rw[ ←  ū]; congr 1; omega
   rw[M]
   have κ:=nr H
   have ν:=nr J
   have:𝓒 k k v j-𝓒 k k u j=(p:ℤ)^(j.val+1)*
     ((𝓒 k k v j-c j)/(p:ℤ)^(j.val+1)-
      (𝓒 k k u j-c j)/(p:ℤ)^(j.val+1)):=by
    rw[mul_sub,κ,ν]; ring
   rw[this]
   exact mul_dvd_mul_left _ L
  have N:Ϡ r E:=by
   intro u q v o Y
   have n:u∈U:=(Ý.mp q).1
   have O:∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j:=
    (Ý.mp n).2.1
   have P:∀ i,(p:ℤ)∣v i-u i:=by
    intro i
    have:=ď Y i
    simp only[ζ] at this
    rw[ ←  ἆ]
    push_cast
    rw[this,Υ]
   have Q:∀ m:ℕ,1 ≤ m → m ≤ k → ∀ i,(p:ℤ)^m∣v i-u i:=by
    intro m Z
    induction m,Z using Nat.le_induction with
    | base=>intro _; simpa using P
    | succ m hm ξ=>
     intro α
     have ih':=ξ  Â 
     set w:ⅅ k → ℤ:=λ i=>(v i-u i)/(p:ℤ)^m with σ
     have y:∀ i,v i=u i+(p:ℤ)^m*w i:=by
      intro i
      simp only[σ]
      rw[nr (ih' i)]; ring
     have hσ:∀ j:ℕ,0<j → j ≤ k → 
       (p:ℤ)^(m+1)∣∑ i,(u i+(p:ℤ)^m*w i)^j-∑ i,u i^j:=by
      intro j x A
      have h:=G u q v o ⟨j-1,Â⟩
      simp only[𝓒] at h
      rw[(Â:j-1+1=j)] at h
      simp_rw[ ←  y]
      exact dvd_trans (pow_dvd_pow _ α) h
     have R:=ali d f  Â  O hσ
     intro i
     rw[y i,ᾅ,œ]
     exact mul_dvd_mul_left _ (R i)
   funext i
   rcases ş k with t | t
   ·subst t; exact Fin.elim0 i
   have M:=Q k t 𝒹 i
   have S:u i∈I:=Ε.mp (Ý.mp n).1 i
   have T:v∈U:=(Ý.mp o).1
   have V:v i∈I:=Ε.mp (Ý.mp T).1 i
   exact (g _ V _ S M).symm
  rw[ ←  Ά N]
  set c':ℕ → ZMod p:=λ j=>if h:j-1<k then (c ⟨j-1,h⟩:ZMod p) else 0 with hc'
  apply v3 (F:=ZMod p) _ _ c'
  ·intro v o j x A
   rw[Đ] at o
   obtain ⟨u,q,rfl⟩:=o
   have n:u∈U:=(Ý.mp q).1
   have L:=(Ý.mp n).2.2 ⟨j-1,Â⟩
   have l:(p:ℤ)∣𝓒 k k u ⟨j-1,Â⟩-c ⟨j-1,Â⟩:=
    dvd_trans (dvd_pow_self _  Â ) L
   rw[ ←  ἆ,Int.cast_sub,Ἆ] at l
   simp only[𝓒] at l
   rw[(Â:j-1+1=j)] at l
   push_cast at l
   simp only[ζ,hc',dif_pos (Â:j-1<k)]
   exact l
  ·intro j x A
   rw[Ne,ῦ]
   intro β
   have:=ř x β
   omega
 calc U.card ≤ k.factorial*(U.image e).card:=ϓ U _ ι
  _ ≤ k.factorial*s.card:=ů _ (Ģ B)
  _=k.factorial*p^(k*(k-1)/2):=by rw[D]
lemma 𝕠 {s:ℕ} (x:ⅅ s → ℤ) (c:ℤ) (j:ℕ):
  ∑ i,(x i+c)^j=∑ l∈ħ (j+1),(∑ i,x i^l)*c^(j-l)*(j.choose l):=by
 simp_rw[add_pow,ſ]
 rw[Ĩ]
lemma aiv {s k:ℕ} {x y:ⅅ s → ℤ}
  (h:∀ l:ℕ,0<l → l ≤ k → ∑ i,x i^l=∑ i,y i^l) (c:ℤ):
  ∀ j:ℕ,j ≤ k → ∑ i,(x i+c)^j=∑ i,(y i+c)^j:=by
 intro j b
 rw[𝕠,𝕠]
 apply Þ rfl
 intro l a
 rw[Ď] at a
 rcases ş l with rfl | hl0
 ·simp
 ·rw[h l hl0  Â ]
lemma 𝕻 {k s:ℕ} (x y:ⅅ s → ℤ) (c:ℤ):
  𝓒 k s (λ i=>x i+c)=𝓒 k s (λ i=>y i+c)↔𝓒 k s x=𝓒 k s y:=by
 have a:∀ (x y:ⅅ s → ℤ) (c:ℤ),𝓒 k s x=𝓒 k s y → 
   𝓒 k s (λ i=>x i+c)=𝓒 k s (λ i=>y i+c):=by
  intro x y c b
  funext j
  have h:∀ l:ℕ,0<l → l ≤ k → ∑ i,x i^l=∑ i,y i^l:=by
   intro l d e
   have:=ď b ⟨l-1,Â⟩
   simp only[𝓒] at this
   rwa[(Â:l-1+1=l)] at this
  exact aiv h c (j.val+1) j.isLt
 constructor
 ·intro f
  have:=a _ _ (-c) f
  simpa using this
 ·exact a x y c
section Fourier
open Complex
def 𝓩 (k:ℕ) (x:ℤ):ⅅ k → ℤ:=λ j=>x^(j.val+1)
lemma 𝕭 (k s:ℕ) (x:ⅅ s → ℤ):𝓒 k s x=∑ i,𝓩 k (x i):=by
 funext j
 simp[𝓒,𝓩,Ὣ]
def 𝓪 (M:ℕ) {k:ℕ} (a:ⅅ k → ℕ) (n:ⅅ k → ℤ):ℂ:=
 ü (2*c2*I*(((∑ j,(a j:ℤ)*n j:ℤ):ℂ)/M))
lemma 𝔔 (M:ℕ) {k:ℕ} (a:ⅅ k → ℕ) (n b:ⅅ k → ℤ):
  𝓪 M a (n+b)=𝓪 M a n*𝓪 M a b:=by
 unfold 𝓪
 rw[ ←  Ϗ]
 congr 1
 simp only[ἵ,ἐ,ŉ]
 push_cast
 ring
lemma 𝖗 (M:ℕ) {k:ℕ} (a:ⅅ k → ℕ):𝓪 M a 0=1:=by
 simp[𝓪]
lemma 𝖙 (M:ℕ) {k:ℕ} (a:ⅅ k → ℕ) (n:ⅅ k → ℤ):
  𝓪 M a (-n)=Ø (𝓪 M a n):=by
 unfold 𝓪
 rw[ ←  Ἐ]
 congr 1
 simp only[ῗ,mul_neg,ℨ,Ż,map_div₀,map_natCast, map_intCast,ἕ,n1,map_ofNat]
 push_cast
 ring
lemma 𝖘 (M:ℕ) {k:ℕ} (a:ⅅ k → ℕ) {ι:Type*} (t:ℿ ι) (v:ι → ⅅ k → ℤ):
  𝓪 M a (∑ i∈t,v i)=∏ i∈t,𝓪 M a (v i):=by
 refine Ὠ t ?_ ?_
 ·simp[𝖗]
 ·intro i t b c
  rw[ὡ b,Ὢ b,𝔔,c]
lemma alj (M:ℕ) (a:0<M) (m:ℤ):
  ∑ b∈ħ M,ü (2*c2*I*((((b:ℤ)*m:ℤ):ℂ)/M))=
   if (M:ℤ)∣m then (M:ℂ) else 0:=by
 have hM':(M:ℂ)≠0:=É a.ne'
 obtain ⟨z,𝓖⟩:∃ z,z=ü (2*c2*I*((m:ℂ)/M)):=⟨_,rfl⟩
 have c:∀ b:ℕ,ü (2*c2*I*((((b:ℤ)*m:ℤ):ℂ)/M))=z^b:=by
  intro b
  rw[𝓖, ←  ὑ]
  congr 1
  push_cast
  ring
 simp_rw[c]
 have d:(2*c2*I:ℂ)≠0:=by simp[Ί,Complex.I_ne_zero]
 split_ifs with g
 ·obtain ⟨t,rfl⟩:=g
  have:z=1:=by
   rw[𝓖,ἓ]
   refine ⟨t, ?_⟩
   push_cast
   rw[ᾄ _ hM']
   ring
  simp[this]
 ·have j:z≠1:=by
   intro h
   rw[𝓖,ἓ] at h
   obtain ⟨t,n⟩:=h
   apply g
   refine ⟨t, ?_⟩
   have k:(2*c2*I)*((m:ℂ)/M)=(2*c2*I)*t:=by rw[n]; ring
   have f:=mul_left_cancel₀ d k
   rw[ᾣ hM'] at f
   have l:((m:ℤ):ℂ)=(((M:ℤ)*t:ℤ):ℂ):=by rw[f];exact È
   exact É l
  have e:z^M=1:=by
   rw[𝓖, ←  ὑ,ἓ]
   refine ⟨m, ?_⟩
   rw[ĝ,Ļ,ὄ _ hM']
   ring
  rw[geom_sum_eq j,e,Υ,𝓅]
lemma 𝖖 (M:ℕ) (c:0<M) {k:ℕ} (n:ⅅ k → ℤ):
  ∑ a∈Ĳ (λ _:ⅅ k=>ħ M),𝓪 M a n=
   if ∀ j,(M:ℤ)∣n j then (M:ℂ)^k else 0:=by
 have d:∀ a:ⅅ k → ℕ,𝓪 M a n=
   ∏ j,ü (2*c2*I*(((((a j:ℕ):ℤ)*n j:ℤ):ℂ)/M)):=by
  intro a
  unfold 𝓪
  rw[ ←  Complex.exp_sum]
  congr 1
  push_cast
  rw[ŋ,í]
 simp_rw[d]
 rw[ ←  ϰ (λ _:ⅅ k=>ħ M)
  (λ j b=>ü (2*c2*I*(((((b:ℕ):ℤ)*n j:ℤ):ℂ)/M)))]
 simp_rw[alj M c]
 rw[Fintype.prod_ite_zero]
 split_ifs <;> simp
def 𝓳 {β:Type*} (k s:ℕ) (U:ℿ β) (g:β → ⅅ k → ℤ) (B:ℿ ℤ):ℕ:=
 (((U ×ˢ U) ×ˢ (𝓔 s B ×ˢ 𝓔 s B)).filter λ q=>
  g q.1.1+𝓒 k s q.2.1=g q.1.2+𝓒 k s q.2.2).card
def 𝔘 (M:ℕ) {k:ℕ} {β:Type*} (U:ℿ β) (g:β → ⅅ k → ℤ)
  (a:ⅅ k → ℕ):ℂ:=
 ∑ u∈U,𝓪 M a (g u)
def 𝓱 (M k:ℕ) (B:ℿ ℤ) (a:ⅅ k → ℕ):ℂ:=∑ x∈B,𝓪 M a (𝓩 k x)
lemma am6 (M k s:ℕ) (B:ℿ ℤ) (a:ⅅ k → ℕ):
  ∑ x∈𝓔 s B,𝓪 M a (𝓒 k s x)=𝓱 M k B a^s:=by
 simp_rw[𝕭,𝖘]
 rw[𝓱, ←  Fin.prod_const,ϰ]
lemma zs {α:Type*} (t:ℿ α) (f:α → ℂ):
  ∑ q∈t ×ˢ t,f q.1*Ø (f q.2)=
   (∑ x∈t,f x)*Ø (∑ x∈t,f x):=by
 rw[Ŗ,Œ,ŭ]
lemma ahe (M:ℕ) (b:0<M) {β:Type*} (k s:ℕ) (U:ℿ β)
  (g:β → ⅅ k → ℤ) (B:ℿ ℤ)
  (c:∀ q∈(U ×ˢ U) ×ˢ (𝓔 s B ×ˢ 𝓔 s B),∀ j,
   |(g q.1.1+𝓒 k s q.2.1-(g q.1.2+𝓒 k s q.2.2)) j|<M):
  (𝓳 k s U g B:ℂ)*(M:ℂ)^k=
   ∑ a∈Ĳ (λ _:ⅅ k=>ħ M),
    𝔘 M U g a*Ø (𝔘 M U g a)*
     (𝓱 M k B a^s*Ø (𝓱 M k B a^s)):=by
 have e:(𝓳 k s U g B:ℂ)*(M:ℂ)^k=
   ∑ q∈(U ×ˢ U) ×ˢ (𝓔 s B ×ˢ 𝓔 s B),∑ a∈Ĳ (λ _:ⅅ k=>ħ M),
    𝓪 M a (g q.1.1+𝓒 k s q.2.1-(g q.1.2+𝓒 k s q.2.2)):=by
  rw[𝓳,ϱ]
  push_cast
  rw[ſ]
  apply Þ rfl
  intro q l
  rw[𝖖 M b]
  have d:(∀ j,(M:ℤ)∣(g q.1.1+𝓒 k s q.2.1-(g q.1.2+𝓒 k s q.2.2)) j)↔
    g q.1.1+𝓒 k s q.2.1=g q.1.2+𝓒 k s q.2.2:=by
   constructor
   ·intro h
    rw[ ←  Ἆ]
    funext j
    exact Ὴ (h j) (c q l j)
   ·intro h j
    rw[h,Υ]
    exact dvd_zero _
  by_cases h:g q.1.1+𝓒 k s q.2.1=g q.1.2+𝓒 k s q.2.2
  ·rw[if_pos h,if_pos (d.mpr h),Ġ]
  ·rw[if_neg h,if_neg (mt d.mp h),𝒿]
 rw[e,Ĩ]
 apply Þ rfl
 intro a _
 have f:∀ q∈(U ×ˢ U) ×ˢ (𝓔 s B ×ˢ 𝓔 s B),
   𝓪 M a (g q.1.1+𝓒 k s q.2.1-(g q.1.2+𝓒 k s q.2.2))=
    (𝓪 M a (g q.1.1)*Ø (𝓪 M a (g q.1.2)))*
     (𝓪 M a (𝓒 k s q.2.1)*Ø (𝓪 M a (𝓒 k s q.2.2))):=by
  intro q _
  rw[ὅ,𝔔,𝔔,𝖙,𝔔,Ż]
  ring
 rw[Þ rfl f,Ŗ]
 simp only[]
 rw[ ←  ŭ,
  zs U (λ u=>𝓪 M a (g u)),
  zs (𝓔 s B) (λ x=>𝓪 M a (𝓒 k s x)),am6,𝔘]
lemma yq (M:ℕ) (b:0<M) {β:Type*} (k s:ℕ) (U:ℿ β)
  (g:β → ⅅ k → ℤ) (B:ℿ ℤ)
  (c:∀ q∈(U ×ˢ U) ×ˢ (𝓔 s B ×ˢ 𝓔 s B),∀ j,
   |(g q.1.1+𝓒 k s q.2.1-(g q.1.2+𝓒 k s q.2.2)) j|<M):
  (𝓳 k s U g B:ℝ)*(M:ℝ)^k=
   ∑ a∈Ĳ (λ _:ⅅ k=>ħ M),
    ‖𝔘 M U g a‖^2*‖𝓱 M k B a‖^(2*s):=by
 have h:=ahe M b k s U g B c
 simp_rw[Ϯ,Ź] at h
 apply Complex.ofReal_injective
 push_cast
 rw[h]
 apply Þ rfl
 intro a _
 push_cast
 ring
lemma ajk {β:Type*} (k s:ℕ) (e:1 ≤ s) (U:ℿ β) (g:β → ⅅ k → ℤ)
  (B:ℿ ℤ) (p:ℕ) (d:0<p) (b:ℤ → ℕ) (c:∀ x∈B,b x<p):
  𝓳 k s U g B ≤ p^(2*s-1)*∑ r∈ħ p,𝓳 k s U g (B.filter λ x=>b x=r):=by
 obtain ⟨M,A⟩:∃ M:ℕ,M=(∑ q∈(U ×ˢ U) ×ˢ (𝓔 s B ×ˢ 𝓔 s B),
   ∑ j,((g q.1.1+𝓒 k s q.2.1-(g q.1.2+𝓒 k s q.2.2)) j).natAbs)+1:=⟨_,rfl⟩
 have o:0<M:=by rw[A]; exact Nat.succ_pos _
 have h:∀ D ⊆ B,∀ q∈(U ×ˢ U) ×ˢ (𝓔 s D ×ˢ 𝓔 s D),∀ j,
   |(g q.1.1+𝓒 k s q.2.1-(g q.1.2+𝓒 k s q.2.2)) j|<M:=by
  intro D l q n j
  have t:q∈(U ×ˢ U) ×ˢ (𝓔 s B ×ˢ 𝓔 s B):=by
   simp only[ý,Ε] at n ⊢
   exact ⟨n.1,λ i=>l (n.2.1 i),λ i=>l (n.2.2 i)⟩
  have N:((g q.1.1+𝓒 k s q.2.1-(g q.1.2+𝓒 k s q.2.2)) j).natAbs ≤ 
    ∑ j,((g q.1.1+𝓒 k s q.2.1-(g q.1.2+𝓒 k s q.2.2)) j).natAbs:=
   ἢ
    (f:=λ j=>((g q.1.1+𝓒 k s q.2.1-(g q.1.2+𝓒 k s q.2.2)) j).natAbs)
    (λ _ _=>ΐ _) (ἥ j)
  have F:=ἢ
   (f:=λ q:(β × β) × ((ⅅ s → ℤ) × (ⅅ s → ℤ))=>
    ∑ j,((g q.1.1+𝓒 k s q.2.1-(g q.1.2+𝓒 k s q.2.2)) j).natAbs)
   (λ _ _=>ΐ _) t
  try simp only at F
  rw[Int.abs_eq_natAbs]
  have:((g q.1.1+𝓒 k s q.2.1-(g q.1.2+𝓒 k s q.2.2)) j).natAbs<M:=Â
  exact É this
 have u:=yq M o k s U g B (h B (subset_refl _))
 have v:∀ r∈ħ p,(𝓳 k s U g (B.filter λ x=>b x=r):ℝ)*(M:ℝ)^k=
   ∑ a∈Ĳ (λ _:ⅅ k=>ħ M),
    ‖𝔘 M U g a‖^2*‖𝓱 M k (B.filter λ x=>b x=r) a‖^(2*s):=
  λ r _=>yq M o k s U g _ (h _ (ῆ _ _))
 have G:(0:ℝ)<(p:ℝ)^(2*s-1):=ą (by exact_mod_cast d) _
 have H:∀ a:ⅅ k → ℕ,‖𝓱 M k B a‖^(2*s) ≤ 
   (p:ℝ)^(2*s-1)*∑ r∈ħ p,‖𝓱 M k (B.filter λ x=>b x=r) a‖^(2*s):=by
  intro a
  have J:𝓱 M k B a=∑ r∈ħ p,𝓱 M k (B.filter λ x=>b x=r) a:=by
   unfold 𝓱
   exact (Ŋ (g:=b)
    (λ x L=>Ď.mpr (c x L)) _).symm
  have w:‖𝓱 M k B a‖ ≤ ∑ r∈ħ p,‖𝓱 M k (B.filter λ x=>b x=r) a‖:=by
   rw[J]; exact Ą _ _
  have E:=Ὼ (s:=ħ p)
   (f:=λ r=>‖𝓱 M k (B.filter λ x=>b x=r) a‖) (λ _ _=>á _) (2*s-1)
  rw[ľ,(Â:2*s-1+1=2*s),
   ç G] at E
  calc ‖𝓱 M k B a‖^(2*s)
     ≤  (∑ r∈ħ p,‖𝓱 M k (B.filter λ x=>b x=r) a‖)^(2*s):=
        à (á _) w _
   _ ≤ _:=Ï E
 have y:(0:ℝ)<(M:ℝ)^k:=ą (by exact_mod_cast o) _
 have z:(𝓳 k s U g B:ℝ)*(M:ℝ)^k ≤ 
   ((p^(2*s-1)*∑ r∈ħ p,𝓳 k s U g (B.filter λ x=>b x=r):ℕ):ℝ)*
    (M:ℝ)^k:=by
  rw[u]
  calc ∑ a∈Ĳ (λ _:ⅅ k=>ħ M),‖𝔘 M U g a‖^2*‖𝓱 M k B a‖^(2*s)
    ≤ ∑ a∈Ĳ (λ _:ⅅ k=>ħ M),‖𝔘 M U g a‖^2*
        ((p:ℝ)^(2*s-1)*
         ∑ r∈ħ p,‖𝓱 M k (B.filter λ x=>b x=r) a‖^(2*s)):=
        â (λ a _=>Û (H a)  À )
   _ = ∑ a∈Ĳ (λ _:ⅅ k=>ħ M),∑ r∈ħ p,(p:ℝ)^(2*s-1)*
         (‖𝔘 M U g a‖^2*‖𝓱 M k (B.filter λ x=>b x=r) a‖^(2*s)):=by
       apply Þ rfl
       intro a _
       rw[í,í]
       apply Þ rfl
       intro r _
       ring
   _ = ∑ r∈ħ p,(p:ℝ)^(2*s-1)*∑ a∈Ĳ (λ _:ⅅ k=>ħ M),
         ‖𝔘 M U g a‖^2*‖𝓱 M k (B.filter λ x=>b x=r) a‖^(2*s):=by
       rw[Ĩ]
       apply Þ rfl
       intro r _
       rw[í]
   _ = ∑ r∈ħ p,(p:ℝ)^(2*s-1)*
         ((𝓳 k s U g (B.filter λ x=>b x=r):ℝ)*(M:ℝ)^k):=by
       apply Þ rfl
       intro r K
       rw[v r K]
   _ = ((p^(2*s-1)*∑ r∈ħ p,𝓳 k s U g (B.filter λ x=>b x=r):ℕ):ℝ)*
         (M:ℝ)^k:=by
       push_cast
       rw[í,ſ]
       apply Þ rfl
       intro r _
       ring
 have:=le_of_mul_le_mul_right z y
 exact É this
end Fourier
lemma 𝓜 {s:ℕ} {A:ℿ ℤ} {x:ⅅ s → ℤ}:x∈𝓔 s A↔∀ i,x i∈A:=
 Ε
lemma 𝕖 {s:ℕ} {A B:ℿ ℤ} (h:A ⊆ B):𝓔 s A ⊆ 𝓔 s B:=
 λ _ a=>𝓜.mpr λ i=>h (𝓜.mp a i)
lemma 𝖎 (k s:ℕ) {A B:ℿ ℤ} (h:A ⊆ B):J k s A ≤ J k s B:=by
 unfold J
 apply Ģ
 apply Finset.filter_subset_filter
 exact Finset.product_subset_product (𝕖 h) (𝕖 h)
lemma 𝖕 (k s:ℕ) (A:ℿ ℤ) (c:ℤ):J k s (A.image (·+c))=J k s A:=by
 unfold J
 symm
 apply Finset.card_bij (λ f _=>((λ i=>f.1 i+c),(λ i=>f.2 i+c)))
 ·intro f d
  rw[Ý,ý] at d ⊢
  refine ⟨⟨𝓜.mpr λ i=>ŕ _ (𝓜.mp d.1.1 i),
   𝓜.mpr λ i=>ŕ _ (𝓜.mp d.1.2 i)⟩, ?_⟩
  exact (𝕻 _ _ c).mpr d.2
 ·intro a _ b _ e
  simp only[Ν] at e
  ext i
  ·have:=ď e.1 i; simpa using this
  ·have:=ď e.2 i; simpa using this
 ·intro f d
  rw[Ý,ý] at d
  have g:∀ z∈𝓔 s (A.image (·+c)),∀ i,z i-c∈A:=by
   intro z 𝓖 i
   obtain ⟨a,j,h⟩:=Đ.mp (𝓜.mp 𝓖 i)
   rw[ ←  h]; simpa using j
  refine ⟨((λ i=>f.1 i-c),(λ i=>f.2 i-c)), ?_, ?_⟩
  ·rw[Ý,ý]
   refine ⟨⟨𝓜.mpr (g _ d.1.1),𝓜.mpr (g _ d.1.2)⟩, ?_⟩
   rw[ ←  𝕻 _ _ c]
   simpa using d.2
  ·ext i <;> simp
lemma alk (k s:ℕ) (a Q:ℤ):J k s (Icc a (a+Q-1))=J k s (Icc 1 Q):=by
 rw[show Icc a (a+Q-1)=(Icc (1:ℤ) Q).image (·+(a-1)) by
  rw[Finset.image_add_right_Icc]; congr 1 <;> ring,𝖕]
lemma adk (k s:ℕ) {B:ℿ ℤ} {a Q:ℤ} (h:B ⊆ Icc a (a+Q-1)):
  J k s B ≤ J k s (Icc 1 Q):=
 (𝖎 k s h).trans (alk k s a Q).le
lemma aiw (k:ℕ) {n:ℕ} (x:ⅅ n → ℤ) (π:Ņ (ⅅ n)):
  𝓒 k n (x∘π)=𝓒 k n x:=by
 funext j
 simp only[𝓒,Ἠ]
 exact Equiv.sum_comp π (λ i=>x i^(j.val+1))
lemma adl {k s:ℕ} (ι:ⅅ k → ⅅ (k+s)) (hι:ἧ ι):
  ∃ π:Ņ (ⅅ (k+s)),∀ j:ⅅ k,π (ņ s j)=ι j:=by
 let a:{x:ⅅ (k+s) // x.val<k} ≃ ⅅ k:=
  {toFun:=λ x=>⟨x.1.val,x.2⟩
   invFun:=λ j=>⟨ņ s j,Ê⟩
   left_inv:=by intro x; ext; simp
   right_inv:=by intro j; ext; simp }
 let b:ⅅ k ≃ {x:ⅅ (k+s) // x∈Set.range ι}:=Equiv.ofInjective ι hι
 let e:=a.trans b
 refine ⟨e.extendSubtype,λ j=>?_⟩
 rw[Equiv.extendSubtype_apply_of_mem e _  Ê ]
 simp[e,a,b]
def 𝔏 (p k s:ℕ) (x:ⅅ (k+s) → ℤ):Prop:=
 ∀ i j:ⅅ k,i≠j → ¬ (p:ℤ)∣x (ņ s i)-x (ņ s j)
lemma xx {p k s:ℕ} (x:ⅅ (k+s) → ℤ)
  (h:k ≤ (univ.image λ i=>x i % p).card):
  ∃ π:Ņ (ⅅ (k+s)),𝔏 p k s (x∘π):=by
 obtain ⟨R,n,g⟩:=Finset.exists_subset_card_eq h
 let 𝓘:ⅅ k ≃ R:=(R.equivFin.trans (finCongr g)).symm
 have f:∀ j:ⅅ k,∃ i,x i % p=(𝓘 j:ℤ):=by
  intro j
  have:=n (𝓘 j).2
  rw[Đ] at this
  obtain ⟨i,_,o⟩:=this
  exact ⟨i,o⟩
 choose ι hι using f
 have d:ἧ ι:=by
  intro a b c
  have:(𝓘 a:ℤ)=𝓘 b:=by rw[ ←  hι a, ←  hι b,c]
  exact 𝓘.injective (Subtype.ext this)
 obtain ⟨π,hπ⟩:=adl ι d
 refine ⟨π,λ a b c l=>c ?_⟩
 simp only[Ἠ,hπ] at l
 have e:x (ι a) % p=x (ι b) % p:=by
  have:=(Int.modEq_iff_dvd.mpr l)
  exact this.symm
 rw[hι a,hι b] at e
 exact 𝓘.injective (Subtype.ext e)
lemma aix (P p:ℕ) (c:0<p) (r:ℤ):
  ((Icc (1:ℤ) P).filter λ a:ℤ=>a % (p:ℤ)=r).card ≤ P/p+1:=by
 have h:(0:ℤ)<p:=É c
 have g:∀ a∈(Icc (1:ℤ) P).filter (λ a:ℤ=>a % (p:ℤ)=r),a/p∈Icc (0:ℤ) ((P/p:ℕ)):=by
  intro a e
  rw[Ý,ã] at e
  rw[ã]
  refine ⟨Int.ediv_nonneg  Á  h.le, ?_⟩
  push_cast
  exact Int.ediv_le_ediv h e.1.2
 have d:Ϡ (λ a:ℤ=>a/p) ((Icc (1:ℤ) P).filter λ a:ℤ=>a % (p:ℤ)=r):=by
  intro a e b j f
  rw[Ă,Ý] at e j
  have k:=Ὥ a p
  have l:=Ὥ b p
  simp only at f
  rw[f,e.2] at k
  rw[j.2] at l
  exact Á
 calc ((Icc (1:ℤ) P).filter λ a:ℤ=>a % (p:ℤ)=r).card
    ≤  (Icc (0:ℤ) ((P/p:ℕ))).card:=ň _ g d
  _ = P/p+1:=by
      rw[Ζ,ļ, ←  ἳ, ←  Nat.cast_add,Ἢ]
def 𝔃 (p k s P:ℕ):ℿ (ⅅ (k+s) → ℤ):=
 (𝓔 (k+s) (Icc 1 P)).filter λ x=>(univ.image λ i=>x i % p).card<k
lemma ahg (p k s P:ℕ) (c:0<p) (d:1 ≤ k) (b:k-1 ≤ p):
  (𝔃 p k s P).card ≤ p.choose (k-1)*((k-1)*(P/p+1))^(k+s):=by
 have t:𝔃 p k s P ⊆ ((Ico (0:ℤ) p).powersetCard (k-1)).biUnion
   (λ R=>𝓔 (k+s) ((Icc (1:ℤ) P).filter λ a:ℤ=>a % (p:ℤ)∈R)):=by
  intro x o
  rw[𝔃,Ý] at o
  have g:(univ.image λ i=>x i % p) ⊆ Ico (0:ℤ) p:=by
   intro r f
   rw[Đ] at f
   obtain ⟨i,_,rfl⟩:=f
   rw[Ş]
   have q:(0:ℤ)<p:=É c
   exact ⟨Ἣ _ q.ne',Ὧ _ q⟩
  obtain ⟨R,h,j,l⟩:=Finset.exists_subsuperset_card_eq (n:=k-1) g (by have:=o.2; omega)
   (by simpa using b)
  rw[ὤ]
  refine ⟨R,ῂ.mpr ⟨j,l⟩,𝓜.mpr λ i=>?_⟩
  rw[Ý]
  exact ⟨𝓜.mp o.1 i,h (ŕ _ (ἥ i))⟩
 refine (Ģ t).trans ((ὣ).trans ?_)
 have e:∀ R∈(Ico (0:ℤ) p).powersetCard (k-1),
   (𝓔 (k+s) ((Icc (1:ℤ) P).filter λ a:ℤ=>a % (p:ℤ)∈R)).card ≤ 
    ((k-1)*(P/p+1))^(k+s):=by
  intro R e
  rw[ῂ] at e
  rw[ἦ,ἤ,Α,ϗ]
  apply ŗ
  calc ((Icc (1:ℤ) P).filter λ a:ℤ=>a % (p:ℤ)∈R).card
    = (R.biUnion λ r=>(Icc (1:ℤ) P).filter λ a:ℤ=>a % (p:ℤ)=r).card:=by
        congr 1
        ext a
        simp only[Ý,ὤ]
        constructor
        ·rintro ⟨h1,h2⟩; exact ⟨_,h2,h1,rfl⟩
        ·rintro ⟨r,f,h1,rfl⟩; exact ⟨h1,f⟩
   _ ≤ ∑ r∈R,((Icc (1:ℤ) P).filter λ a:ℤ=>a % (p:ℤ)=r).card:=ὣ
   _ ≤ ∑ _r∈R,(P/p+1):=â λ r _=>aix P p c r
   _=(k-1)*(P/p+1):=by rw[ð,e.2,ĭ]
 calc ∑ R∈(Ico (0:ℤ) p).powersetCard (k-1),
       (𝓔 (k+s) ((Icc (1:ℤ) P).filter λ a:ℤ=>a % (p:ℤ)∈R)).card
    ≤  ∑ _R∈(Ico (0:ℤ) p).powersetCard (k-1),((k-1)*(P/p+1))^(k+s):=
       â e
  _ = p.choose (k-1)*((k-1)*(P/p+1))^(k+s):=by
      rw[ð,Finset.card_powersetCard,ĭ]
      simp
lemma 𝔯 (k a b:ℕ) (u:ⅅ a → ℤ) (x:ⅅ b → ℤ):
  𝓒 k (a+b) (Fin.append u x)=𝓒 k a u+𝓒 k b x:=by
 funext j
 simp[𝓒,Fin.sum_univ_add]
lemma 𝕾 (k s P:ℕ) (c:ⅅ k → ℤ):
  ((𝓔 (k+s) (Icc 1 P)).filter λ y=>𝓒 k (k+s) y=c).card ≤ k.factorial*P^s:=by
 set Y:=(𝓔 (k+s) (Icc 1 P)).filter λ y=>𝓒 k (k+s) y=c with B
 have l:Y.image (λ y=>λ i:ⅅ s=>y (Ň k i)) ⊆ 𝓔 s (Icc 1 P):=by
  intro z 𝓖
  rw[Đ] at 𝓖
  obtain ⟨y,a,rfl⟩:=𝓖
  exact 𝓜.mpr λ i=>𝓜.mp (Ý.mp a).1 _
 have q:∀ z∈Y.image (λ y=>λ i:ⅅ s=>y (Ň k i)),
   (Y.filter λ y=>(λ i:ⅅ s=>y (Ň k i))=z).card ≤ k.factorial:=by
  intro z _
  set r:=Y.filter λ y=>(λ i:ⅅ s=>y (Ň k i))=z with f
  have b:Ϡ (λ y:ⅅ (k+s) → ℤ=>λ i:ⅅ k=>((y (ņ s i):ℤ):ℚ))
    r:=by
   intro y a o g n
   rw[Ă,f,Ý] at a g
   have t:∀ i:ⅅ k,y (ņ s i)=o (ņ s i):=by
    intro i
    have:=ď n i
    simp only at this
    exact É this
   have u:∀ i:ⅅ s,y (Ň k i)=o (Ň k i):=by
    intro i
    have:=ď (a.2.trans g.2.symm) i
    exact this
   funext i
   refine ϯ (λ i=>?_) (λ i=>?_) i
   ·exact t i
   ·exact u i
  rw[ ←  Ά b]
  apply v3 (F:=ℚ) (λ j e _=>by exact_mod_cast e.ne')
   _ (λ j=>((if h:j-1<k then c ⟨j-1,h⟩ else 0:ℤ):ℚ)-
    ∑ i:ⅅ s,((z i:ℤ):ℚ)^j)
  intro v p j x A
  rw[Đ] at p
  obtain ⟨y,a,rfl⟩:=p
  rw[f,Ý] at a
  have d:=(Ý.mp a.1).2
  have w:𝓒 k (k+s) y=𝓒 k k (λ i=>y (ņ s i))+
    𝓒 k s (λ i=>y (Ň k i)):=by
   rw[ ←  𝔯]
   congr 1
   funext i
   refine ϯ (λ i=>?_) (λ i=>?_) i <;> simp
  rw[w,a.2] at d
  have e:=ď d ⟨j-1,Â⟩
  simp only[𝓒,ἵ] at e
  rw[(Â:j-1+1=j)] at e
  rw[dif_pos (Â:j-1<k), ←  e]
  push_cast
  ring
 calc Y.card ≤ k.factorial*(Y.image (λ y=>λ i:ⅅ s=>y (Ň k i))).card:=
       ϓ Y _ q
  _ ≤ k.factorial*(𝓔 s (Icc 1 P)).card:=ů _ (Ģ l)
  _ = k.factorial*P^s:=by
      rw[ἦ,ἤ,Α,ϗ]
      simp
lemma 𝕜 (k s:ℕ) (y:ⅅ (k+s) → ℤ):
  𝓒 k (k+s) y=𝓒 k k (λ i=>y (ņ s i))+
   𝓒 k s (λ i=>y (Ň k i)):=by
 funext j
 simp[𝓒,Fin.sum_univ_add]
lemma am8 (k a b:ℕ) (u v:ⅅ a → ℤ) (x y:ⅅ b → ℤ) (c:ℤ):
  𝓒 k a u+𝓒 k b x=𝓒 k a v+𝓒 k b y↔
   𝓒 k a (λ i=>u i+c)+𝓒 k b (λ i=>x i+c)=
    𝓒 k a (λ i=>v i+c)+𝓒 k b (λ i=>y i+c):=by
 rw[ ←  𝔯, ←  𝔯, ←  𝔯, ←  𝔯]
 have e:∀ (w:ⅅ a → ℤ) (z:ⅅ b → ℤ),
   Fin.append (λ i=>w i+c) (λ i=>z i+c)=λ i=>Fin.append w z i+c:=by
  intro w z
  funext i
  refine ϯ (λ i=>?_) (λ i=>?_) i <;> simp
 rw[e,e]
 exact (𝕻 _ _ c).symm
lemma 𝕔 (k s:ℕ) (q:ℤ) (z:ⅅ s → ℤ) (j:ⅅ k):
  𝓒 k s (λ i=>q*z i) j=q^(j.val+1)*𝓒 k s z j:=by
 simp[𝓒,Ĉ,í]
lemma alm {k s P p:ℕ} (d:0<p) (r:ℤ) (B:ℿ ℤ)
  (c:∀ x∈B,x∈Icc (1:ℤ) P∧x % p=r) (u v:ⅅ k → ℤ):
  ((𝓔 s B ×ˢ 𝓔 s B).filter λ xy=>𝓒 k k u+𝓒 k s xy.1=𝓒 k k v+𝓒 k s xy.2).card ≤ 
   if (∀ j:ⅅ k,(p:ℤ)^(j.val+1)∣
       𝓒 k k (λ i=>u i-r) j-𝓒 k k (λ i=>v i-r) j)
   then J k s (Icc 1 ((P/p:ℕ)+1:ℤ)) else 0:=by
 have t:(0:ℤ)<p:=É d
 have e:∀ x∈B,x=(p:ℤ)*(x/p)+r:=by
  intro x o
  have:=Ὥ x p
  rw[(c x o).2] at this
  exact Á
 have l:∀ x∈𝓔 s B,∀ y∈𝓔 s B,
   (𝓒 k k u+𝓒 k s x=𝓒 k k v+𝓒 k s y↔
    ∀ j : ⅅ k,(p:ℤ)^(j.val+1)*
        (𝓒 k s (λ i=>x i/p) j-𝓒 k s (λ i=>y i/p) j)=
     𝓒 k k (λ i=>v i-r) j-𝓒 k k (λ i=>u i-r) j):=by
  intro x o y O
  rw[am8 k k s u v x y (-r)]
  have ex:(λ i=>x i+-r)=λ i=>(p:ℤ)*(x i/p):=by
   funext i; have:=e (x i) (𝓜.mp o i);exact Á
  have H:(λ i=>y i+-r)=λ i=>(p:ℤ)*(y i/p):=by
   funext i; have:=e (y i) (𝓜.mp O i);exact Á
  have K:(λ i=>u i+-r)=λ i=>u i-r:=by funext i; ring
  have L:(λ i=>v i+-r)=λ i=>v i-r:=by funext i; ring
  rw[ex,H,K,L]
  constructor
  ·intro h j
   have F:=ď h j
   simp only[ἵ,𝕔] at F
   exact Á
  ·intro h
   funext j
   have F:=h j
   simp only[ἵ,𝕔]
   exact Á
 split_ifs with A
 ·obtain ⟨m,N⟩:∃ m:ⅅ k → ℤ,m=λ j=>
    (𝓒 k k (λ i=>v i-r) j-𝓒 k k (λ i=>u i-r) j)/(p:ℤ)^(j.val+1):=
   ⟨_,rfl⟩
  set Z:=B.image (λ x=>x/(p:ℤ)) with M
  have w:∀ xy∈(𝓔 s B ×ˢ 𝓔 s B).filter
    (λ xy=>𝓒 k k u+𝓒 k s xy.1=𝓒 k k v+𝓒 k s xy.2),
    (λ xy:(ⅅ s → ℤ) × (ⅅ s → ℤ)=>((λ i=>xy.1 i/(p:ℤ)),
     (λ i=>xy.2 i/(p:ℤ)))) xy∈
     (𝓔 s Z ×ˢ 𝓔 s Z).filter (λ q=>𝓒 k s q.1-𝓒 k s q.2=m):=by
   intro xy f
   rw[Ý,ý] at f
   rw[Ý,ý]
   refine ⟨⟨𝓜.mpr λ i=>ŕ _ (𝓜.mp f.1.1 i),
    𝓜.mpr λ i=>ŕ _ (𝓜.mp f.1.2 i)⟩, ?_⟩
   have h:=(l _ f.1.1 _ f.1.2).mp f.2
   funext j
   simp only[N,ύ]
   rw[ ←  h j,Int.mul_ediv_cancel_left _ (Ϩ _ t.ne')]
  have n:Ϡ (λ xy:(ⅅ s → ℤ) × (ⅅ s → ℤ)=>((λ i=>xy.1 i/(p:ℤ)),
    (λ i=>xy.2 i/(p:ℤ))))
    ((𝓔 s B ×ˢ 𝓔 s B).filter
     (λ xy=>𝓒 k k u+𝓒 k s xy.1=𝓒 k k v+𝓒 k s xy.2)):=by
   intro a D b E g
   rw[Ă,Ý,ý] at D E
   simp only[Ν] at g
   ext i
   ·rw[e _ (𝓜.mp D.1.1 i),e _ (𝓜.mp E.1.1 i),ď g.1 i]
   ·rw[e _ (𝓜.mp D.1.2 i),e _ (𝓜.mp E.1.2 i),ď g.2 i]
  calc _ ≤ ((𝓔 s Z ×ˢ 𝓔 s Z).filter λ q=>𝓒 k s q.1-𝓒 k s q.2=m).card:=
        ň _ w n
   _ ≤ J k s Z:=x5 k s Z m
   _ ≤ J k s (Icc 1 ((P/p:ℕ)+1:ℤ)):=by
       apply adk k s (a:=0)
       intro z 𝓖
       rw[M,Đ] at 𝓖
       obtain ⟨x,o,rfl⟩:=𝓖
       have G:=(c x o).1
       rw[ã] at G ⊢
       have Q:x/(p:ℤ) ≤ (P:ℤ)/p:=Int.ediv_le_ediv t G.2
       have R:((P/p:ℕ):ℤ)=(P:ℤ)/p:=Int.natCast_div P p
       constructor
       ·exact Int.ediv_nonneg  Á  t.le
       ·exact Á
 ·rw[Nat.le_zero,Ὡ,Ὰ]
  intro xy f h
  rw[ý] at f
  apply A
  intro j
  have:=(l _ f.1 _ f.2).mp h j
  exact ⟨-(𝓒 k s (λ i=>xy.1 i/p) j-𝓒 k s (λ i=>xy.2 i/p) j),Á⟩
def 𝔈 (p k P:ℕ):ℿ (ⅅ k → ℤ):=
 (𝓔 k (Icc 1 P)).filter λ u=>∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j
lemma 𝔖 (s P:ℕ):(𝓔 s (Icc (1:ℤ) P)).card=P^s:=by
 rw[ἦ,ἤ,Α,ϗ]
 simp
lemma aln {k s P p:ℕ} (e:p.Prime) (c:k<p) (d:P ≤ p^k) (r:ℤ)
  (B:ℿ ℤ) (f:∀ x∈B,x∈Icc (1:ℤ) P∧x % p=r):
  𝓳 k s (𝔈 p k P) (𝓒 k k) B ≤ 
   P^k*(k.factorial*p^(k*(k-1)/2))*J k s (Icc 1 ((P/p:ℕ)+1:ℤ)):=by
 set U:=𝔈 p k P with H
 set l:=J k s (Icc 1 ((P/p:ℕ)+1:ℤ)) with Q
 set g:(ⅅ k → ℤ) → (ⅅ k → ℤ) → Prop:=λ u v=>∀ j:ⅅ k,(p:ℤ)^(j.val+1)∣
     𝓒 k k (λ i=>u i-r) j-𝓒 k k (λ i=>v i-r) j with R
 have o:𝓳 k s U (𝓒 k k) B=∑ h∈U ×ˢ U,
   ((𝓔 s B ×ˢ 𝓔 s B).filter λ n=>
    𝓒 k k h.1+𝓒 k s n.1=𝓒 k k h.2+𝓒 k s n.2).card:=by
  rw[𝓳,ϱ,Ŗ]
  apply Þ rfl
  intro h _
  rw[ϱ]
 have q:∀ v:ⅅ k → ℤ,(U.filter λ u=>g u v).card ≤ 
   k.factorial*p^(k*(k-1)/2):=by
  intro v
  set I:=(Icc (1:ℤ) P).image (·-r) with K
  have t:∀ a∈I,∀ b∈I,(p:ℤ)^k∣a-b → a=b:=by
   intro a L b M V
   rw[K,Đ] at L M
   obtain ⟨S,A,rfl⟩:=L
   obtain ⟨T,D,rfl⟩:=M
   rw[ã] at A D
   have N:(P:ℤ) ≤ (p:ℤ)^k:=É d
   have O:|S-r-(T-r)|<(p:ℤ)^k:=by
    rw[abs_lt]; constructor <;> linarith
   have:=Ὴ V O
   exact Á
  refine Ğ ?_ (ajj e c I t (𝓒 k k (λ i=>v i-r)))
  apply ň (λ u=>λ i=>u i-r)
  ·intro u E
   rw[Ă,Ý] at E
   rw[Ă]
   have w:=E.1
   rw[H,𝔈,Ý] at w
   rw[Ý]
   refine ⟨𝓜.mpr λ i=>?_,λ i j G=>?_,λ j=>E.2 j⟩
   ·rw[K]; exact ŕ _ (𝓜.mp w.1 i)
   ·simp only[sub_sub_sub_cancel_right]
    exact w.2 i j G
  ·intro a _ b _ F
   funext i
   have:=ď F i
   simp only at this
   exact Á
 have y:∀ h∈U ×ˢ U,((𝓔 s B ×ˢ 𝓔 s B).filter λ n=>
   𝓒 k k h.1+𝓒 k s n.1=𝓒 k k h.2+𝓒 k s n.2).card ≤ 
    if g h.1 h.2 then l else 0:=λ h _=>
  alm (Nat.Prime.pos e) r B f h.1 h.2
 have z:U.card ≤ P^k:=by
  rw[H,𝔈, ←  𝔖 k P]
  exact ὦ _ _
 rw[o]
 calc ∑ h∈U ×ˢ U,((𝓔 s B ×ˢ 𝓔 s B).filter λ n=>
       𝓒 k k h.1+𝓒 k s n.1=𝓒 k k h.2+𝓒 k s n.2).card
    ≤  ∑ h∈U ×ˢ U,(if g h.1 h.2 then l else 0):=â y
  _ = ∑ v∈U,∑ u∈U,(if g u v then l else 0):=by
      rw[Ŗ,Ĩ]
  _ = ∑ v∈U,(U.filter λ u=>g u v).card*l:=by
      apply Þ rfl
      intro v _
      rw[ ←  Β,ð,ĭ]
  _ ≤ ∑ _v∈U,(k.factorial*p^(k*(k-1)/2))*l:=
      â λ v _=>Ι _ (q v)
  _ = U.card*((k.factorial*p^(k*(k-1)/2))*l):=by
      rw[ð,ĭ]
  _ ≤ P^k*((k.factorial*p^(k*(k-1)/2))*l):=Ι _ z
  _=P^k*(k.factorial*p^(k*(k-1)/2))*l:=Ä
lemma 𝖔 (p k s P:ℕ):
    J k (k+s) (Icc 1 P) ≤ ((k+s).factorial)^2*𝓳 k s (𝔈 p k P) (𝓒 k k) (Icc 1 P)+
      2*((𝔃 p k s P).card*(k.factorial*P^s)):=by
  set A:ℿ ℤ:=Icc 1 P with L
  set S:=(𝓔 (k+s) A ×ˢ 𝓔 (k+s) A).filter
    (λ c=>𝓒 k (k+s) c.1=𝓒 k (k+s) c.2) with o
  set g:=𝔃 p k s P with q
  have F:J k (k+s) A=S.card:=rfl
  rw[F, ←  Finset.card_filter_add_card_filter_not
    (λ c:(ⅅ (k+s) → ℤ) × (ⅅ (k+s) → ℤ)=>c.1∉g∧c.2∉g)]
  set G:=S.filter (λ c=>𝔏 p k s c.1∧𝔏 p k s c.2) with E
  have u:G.card ≤ 𝓳 k s (𝔈 p k P) (𝓒 k k) A:=by
    unfold 𝓳
    apply ň
      (λ c=>(((λ i=>c.1 (ņ s i)),(λ i=>c.2 (ņ s i))),
        ((λ i=>c.1 (Ň k i)),(λ i=>c.2 (Ň k i)))))
    · intro c d
      rw[Ă,E,Ý,o,Ý,ý] at d
      rw[Ă,Ý,ý,ý,
        ý]
      refine ⟨⟨⟨?_, ?_⟩,𝓜.mpr λ i=>𝓜.mp d.1.1.1 _,
        𝓜.mpr λ i=>𝓜.mp d.1.1.2 _⟩, ?_⟩
      · rw[𝔈,Ý]
        exact ⟨𝓜.mpr λ i=>𝓜.mp d.1.1.1 _,d.2.1⟩
      · rw[𝔈,Ý]
        exact ⟨𝓜.mpr λ i=>𝓜.mp d.1.1.2 _,d.2.2⟩
      · have h:=d.1.2
        rw[𝕜,𝕜] at h
        exact h
    · intro a _ b _ e
      simp only[Ν] at e
      ext i
      · refine ϯ (λ i=>?_) (λ i=>?_) i
        · exact ď e.1.1 i
        · exact ď e.2.1 i
      · refine ϯ (λ i=>?_) (λ i=>?_) i
        · exact ď e.1.2 i
        · exact ď e.2.2 i
  have v:∀ j:Ņ (ⅅ (k+s)) × Ņ (ⅅ (k+s)),
      (S.filter λ c=>𝔏 p k s (c.1∘j.1)∧𝔏 p k s (c.2∘j.2)).card ≤ 
        G.card:=by
    intro j
    apply ň (λ c=>(c.1∘j.1,c.2∘j.2))
    · intro c d
      rw[Ă,Ý,o,Ý,ý] at d
      rw[Ă,E,Ý,o,Ý,ý]
      refine ⟨⟨⟨𝓜.mpr λ i=>𝓜.mp d.1.1.1 _,
        𝓜.mpr λ i=>𝓜.mp d.1.1.2 _⟩, ?_⟩,d.2⟩
      simp only[aiw]
      exact d.1.2
    · intro a _ b _ e
      simp only[Ν] at e
      ext i
      · have:=ď e.1 (j.1.symm i)
        simpa using this
      · have:=ď e.2 (j.2.symm i)
        simpa using this
  have w:(S.filter λ c=>c.1∉g∧c.2∉g).card ≤ ((k+s).factorial)^2*G.card:=by
    have H:(S.filter λ c=>c.1∉g∧c.2∉g) ⊆
        (Finset.univ:ℿ (Ņ (ⅅ (k+s)) × Ņ (ⅅ (k+s)))).biUnion
          (λ j=>S.filter λ c=>
            𝔏 p k s (c.1∘j.1)∧𝔏 p k s (c.2∘j.2)):=by
      intro c d
      rw[Ý] at d
      have l:=d.1
      rw[o,Ý,ý] at l
      have n:k ≤ (univ.image λ i=>c.1 i % p).card:=by
        by_contra v7
        apply d.2.1
        rw[q,𝔃,Ý]
        exact ⟨l.1.1,Â⟩
      have K:k ≤ (univ.image λ i=>c.2 i % p).card:=by
        by_contra v7
        apply d.2.2
        rw[q,𝔃,Ý]
        exact ⟨l.1.2,Â⟩
      obtain ⟨π,hπ⟩:=xx c.1 n
      obtain ⟨π',hπ'⟩:=xx c.2 K
      rw[ὤ]
      exact ⟨(π,π'),ἥ _,Ý.mpr ⟨d.1,hπ,hπ'⟩⟩
    calc _ ≤ _:=Ģ H
      _ ≤ ∑ j:Ņ (ⅅ (k+s)) × Ņ (ⅅ (k+s)),
          (S.filter λ c=>𝔏 p k s (c.1∘j.1)∧
            𝔏 p k s (c.2∘j.2)).card:=ὣ
      _ ≤ ∑ bca:Ņ (ⅅ (k+s)) × Ņ (ⅅ (k+s)),G.card:=
          â λ j _=>v j
      _ = ((k+s).factorial)^2*G.card:=by
          rw[ð,Α,Fintype.card_prod,Fintype.card_perm,
            ϗ,ĭ]
          ring
  have z:(S.filter λ c=>c.1∈g).card ≤ g.card*(k.factorial*P^s):=by
    refine (ϓ (f:=Prod.fst) _ (k.factorial*P^s) ?_).trans ?_
    · intro x _
      calc ((S.filter λ c=>c.1∈g).filter λ c=>c.1=x).card
           ≤  ((𝓔 (k+s) A).filter λ y=>𝓒 k (k+s) y=𝓒 k (k+s) x).card:=by
            apply ň Prod.snd
            · intro c d
              rw[Ă,Ý,Ý,o,Ý,
                ý] at d
              rw[Ă,Ý]
              exact ⟨d.1.1.1.2,by rw[ ←  d.2]; exact d.1.1.2.symm⟩
            · intro a r b t e
              rw[Ă,Ý] at r t
              exact ἶ (r.2.trans t.2.symm) e
        _ ≤ k.factorial*P^s:=𝕾 k s P _
    · rw[Nat.mul_comm (k.factorial*P^s)]
      apply Ι
      apply Ģ
      intro x n
      rw[Đ] at n
      obtain ⟨c,d,rfl⟩:=n
      exact (Ý.mp d).2
  have B:(S.filter λ c=>c.2∈g).card ≤ g.card*(k.factorial*P^s):=by
    refine (ϓ (f:=Prod.snd) _ (k.factorial*P^s) ?_).trans ?_
    · intro y _
      calc ((S.filter λ c=>c.2∈g).filter λ c=>c.2=y).card
           ≤  ((𝓔 (k+s) A).filter λ x=>𝓒 k (k+s) x=𝓒 k (k+s) y).card:=by
            apply ň Prod.fst
            · intro c d
              rw[Ă,Ý,Ý,o,Ý,
                ý] at d
              rw[Ă,Ý]
              exact ⟨d.1.1.1.1,
 by rw [← d.2]; exact d.1.1.2⟩
            · intro a r b t e
              rw[Ă,Ý] at r t
              exact ἶ e (r.2.trans t.2.symm)
        _ ≤ k.factorial*P^s:=𝕾 k s P _
    · rw[Nat.mul_comm (k.factorial*P^s)]
      apply Ι
      apply Ģ
      intro x n
      rw[Đ] at n
      obtain ⟨c,d,rfl⟩:=n
      exact (Ý.mp d).2
  have D:(S.filter λ c=>¬(c.1∉g∧c.2∉g)).card ≤ 
      (S.filter λ c=>c.1∈g).card+(S.filter λ c=>c.2∈g).card:=by
    refine Ğ (Ģ ?_) (ℯ _ _)
    intro c d
    simp only[Ý,Å] at d ⊢
    tauto
  calc _ ≤ ((k+s).factorial)^2*G.card+
        ((S.filter λ c=>c.1∈g).card+(S.filter λ c=>c.2∈g).card):=
        ί w D
    _ ≤ ((k+s).factorial)^2*𝓳 k s (𝔈 p k P) (𝓒 k k) A+
        (g.card*(k.factorial*P^s)+g.card*(k.factorial*P^s)):=
        ί (ů _ u) (ί z B)
    _=_:=Ä
lemma ahi {p k s P:ℕ} (c:p.Prime) (a:k<p) (b:P ≤ p^k) (d:1 ≤ s):
  J k (k+s) (Icc 1 P) ≤ 
   ((k+s).factorial)^2*(p^(2*s-1)*(p*(P^k*(k.factorial*
    p^(k*(k-1)/2))*J k s (Icc 1 ((P/p:ℕ)+1:ℤ)))))+
   2*((𝔃 p k s P).card*(k.factorial*P^s)):=by
 have g:0<p:=c.pos
 have e:(0:ℤ)<p:=É g
 refine (𝖔 p k s P).trans (Nat.add_le_add_right (ů _ ?_) _)
 have f:∀ x∈Icc (1:ℤ) P,(x % p).toNat<p:=by
  intro x _
  have j:=Ἣ x e.ne'
  have l:= Ὧ x e
  omega
 refine (ajk k s d (𝔈 p k P) (𝓒 k k) (Icc 1 P) p g
  (λ x=>(x % p).toNat) f).trans (ů _ ?_)
 calc ∑ r∈ħ p,𝓳 k s (𝔈 p k P) (𝓒 k k) ((Icc (1:ℤ) P).filter
       λ x=>(x % p).toNat=r)
   ≤ ∑ _r∈ħ p,P^k*(k.factorial*p^(k*(k-1)/2))*
       J k s (Icc 1 ((P/p:ℕ)+1:ℤ)):=by
       apply â
       intro r _
       apply aln c a b (r:ℤ)
       intro x h
       rw[Ý] at h
       refine ⟨h.1, ?_⟩
       have j:=Ἣ x e.ne'
       omega
  _ = p*(P^k*(k.factorial*p^(k*(k-1)/2))*J k s (Icc 1 ((P/p:ℕ)+1:ℤ))):=by
      rw[ð,ľ,ĭ]
lemma ahj {X Q e:ℝ} (a:0<X) (b:X/4 ≤ Q) (c:Q ≤ 2*X):
  Q^e ≤ (4:ℝ)^|e| *X^e:=by
 have f:0<Q:=by linarith[Ἄ a (Ã:(0:ℝ)<4)]
 rcases ğ 0 e with d | d
 ·rw[ö d]
  calc Q^e ≤ (2*X)^e:=Ķ f.le c d
   _=2^e *X^e:=ģ  Ã  a.le
   _ ≤ 4^e *X^e:=by
       apply ß _ (ě a.le _)
       exact Ķ  Ã   Ã  d
 ·rw[Ő d]
  calc Q^e ≤ (X/4)^e:=
        ţ (Ἄ a  Ã ) b d.le
   _ = X^e *(4:ℝ)^(-e):=by
       rw[ῡ a.le  Ã ,Ο  Ã ,Ũ]
   _=(4:ℝ)^(-e)*X^e:=Ä
lemma abo (k P:ℕ) (b:1 ≤ k) (a:k^k ≤ P):
  ∃ p:ℕ,p.Prime∧k<p∧P ≤ p^k∧(P:ℝ)^((k:ℝ)⁻¹)<p∧
   (p:ℝ) ≤ 4*(P:ℝ)^((k:ℝ)⁻¹):=by
 have g:1 ≤ P:=Ğ (ὶ _ _  Â ) a
 have c:∃ n,P ≤ n^k:=⟨P,Nat.le_self_pow  Â  P⟩
 have j:P ≤ (ę c)^k:=Nat.find_spec c
 have r:ę c≠0:=by
  intro h; rw[h,zero_pow  Â ] at j; omega
 have s:k ≤ ę c:=by
  by_contra h
  push Not at h
  have:(ę c)^k<k^k:=Nat.pow_lt_pow_left h  Â 
  omega
 have t:(ę c-1)^k<P:=by
  have:=Nat.find_min c (Â:ę c-1< ę c)
  push Not at this
  exact this
 obtain ⟨p,x,f,o⟩:= Nat.exists_prime_lt_and_le_two_mul (ę c) r
 have d:k≠0:=Â
 have e:((P:ℝ)^((k:ℝ)⁻¹))^k=P:=ϻ (è _) d
 have l:0 ≤ (P:ℝ)^((k:ℝ)⁻¹):=ě (è _) _
 have y:1 ≤ (P:ℝ)^((k:ℝ)⁻¹):=
  Ł (by exact_mod_cast g)  À 
 have u:(P:ℝ)^((k:ℝ)⁻¹) ≤ (ę c:ℝ):=by
  have h:(P:ℝ) ≤ (ę c:ℝ)^k:=É j
  rw[ ←  e] at h
  exact le_of_pow_le_pow_left₀ d (è _) h
 have v:(ę c:ℝ)-1<(P:ℝ)^((k:ℝ)⁻¹):=by
  by_contra h
  push Not at h
  have w:((ę c-1:ℕ):ℝ)=(ę c:ℝ)-1:=by
   rw[š  Â ,ἳ]
  have q:((P:ℝ)^((k:ℝ)⁻¹))^k ≤ ((ę c-1:ℕ):ℝ)^k:=by
   rw[w]; exact à l h k
  rw[e] at q
  have:P ≤ (ę c-1)^k:=É q
  omega
 refine ⟨p,x,Â,Ğ j (ŗ f.le k), ?_, ?_⟩
 ·have:(ę c:ℝ)<p:=by exact_mod_cast f
  exact Á
 ·have:(p:ℝ) ≤ 2*(ę c:ℝ):=by exact_mod_cast o
  exact Á
lemma 𝖓 (k n P:ℕ):(J k n (Icc 1 (P:ℤ)):ℝ) ≤ ((P:ℝ)^n)^2:=by
 have h:J k n (Icc 1 (P:ℤ)) ≤ (P^n)^2:=by
  unfold J
  refine (ὦ _ _).trans ?_
  rw[ϔ,𝔖,sq]
 exact É h
def 𝓸 (k s:ℕ) (Δ C:ℝ):ℝ:=
 (((k^k:ℕ):ℝ)^(k+s))^2*((k^k:ℕ):ℝ)^
     |2*((k+s:ℕ):ℝ)-k*(k+1)/2+
      max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)|+
  ((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
   (C*(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|)+
  2*((4:ℝ)^(k-1)*(((k-1:ℕ):ℝ)*2)^(k+s)*k.factorial)
lemma apc {k s:ℕ} {Δ C:ℝ} (a:2 ≤ k) (b:1 ≤ s) (c:0 ≤ C)
  (d:∀ P:ℕ,1 ≤ P → 
   (J k s (Icc 1 (P:ℤ)):ℝ) ≤ C*(P:ℝ)^(2*(s:ℝ)-k*(k+1)/2+Δ)):
  ∀ P:ℕ,1 ≤ P → (J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ 𝓸 k s Δ C*(P:ℝ)^
   (2*((k+s:ℕ):ℝ)-k*(k+1)/2+
    max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)):=by
 have hkR:(2:ℝ) ≤ k:=É a
 have hk0:(k:ℝ)≠0:=Á
 set Δ':=max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k) with B
 set e:=2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ' with he
 set o:=2*(s:ℝ)-k*(k+1)/2+Δ with ν
 set f:ℕ:=k^k with bcb
 have G:(1:ℝ) ≤ f:=by exact_mod_cast ὶ _ _  Â 
 set h:ℕ:=2*s+k*(k-1)/2 with D
 set F:ℝ:=((f:ℝ)^(k+s))^2*(f:ℝ)^|e| with ya
 set v:ℝ:=((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^h*(C*(4:ℝ)^|o|)
  with ξ
 set w:ℝ:=2*((4:ℝ)^(k-1)*(((k-1:ℕ):ℝ)*2)^(k+s)*k.factorial) with ρ
 have H:0 ≤ F:=À
 have x:0 ≤ v:=À
 have y:0 ≤ w:=À
 have K:𝓸 k s Δ C=F+v+w:=rfl
 rw[K]
 intro P hP
 have g:(1:ℝ) ≤ P:=É hP
 have j:(0:ℝ)<P:=Á
 have q:0 ≤ (P:ℝ)^e:=ě j.le _
 rcases Ἇ P f with wz | avs
 ·
  have L:=𝖓 k (k+s) P
  have M:((P:ℝ)^(k+s))^2 ≤ ((f:ℝ)^(k+s))^2:=by
   have:(P:ℝ) ≤ f:=É wz.le
   gcongr
  have h3:1 ≤ (f:ℝ)^|e| *(P:ℝ)^e:=by
   rcases ğ 0 e with l | l
   ·exact ῷ (Ł G (Ė _))
     (Ł g l)
   ·rw[Ő l]
    have:(f:ℝ)^e ≤ (P:ℝ)^e:=
     ţ j (by exact_mod_cast wz.le) l.le
    calc (1:ℝ)=(f:ℝ)^(-e)*(f:ℝ)^e:=by
          rw[ ←  ù  Á ]; simp
     _ ≤ (f:ℝ)^(-e)*(P:ℝ)^e:=
         Û this (ě  Á  _)
  have h4:(J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ F*(P:ℝ)^e:=by
   calc (J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ ((f:ℝ)^(k+s))^2:=L.trans M
    _=((f:ℝ)^(k+s))^2*1:=Ä
    _ ≤ ((f:ℝ)^(k+s))^2*((f:ℝ)^|e| *(P:ℝ)^e):=
        Û h3  À 
    _=F*(P:ℝ)^e:=by rw[ya]; ring
  linarith[ô x q,ô y q]
 ·
  obtain ⟨p,τ,φ,χ,ψ,ω⟩:=abo k P  Â  avs
  set θ:=(P:ℝ)^((k:ℝ)⁻¹) with hθ
  have zj:1 ≤ θ:=Ł g  À 
  have r:(0:ℝ)<p:=Á
  have z:=ahi τ φ χ b
  set Q:ℕ:=P/p+1 with E
  have O:J k s (Icc 1 ((P/p:ℕ)+1:ℤ))=J k s (Icc 1 (Q:ℤ)):=by
   rw[E]; push_cast; rfl
  rw[O] at z
  set X:=(P:ℝ)^(1-(k:ℝ)⁻¹) with σ
  have t:X=(P:ℝ)/θ:=by
   rw[σ,ἅ j,ō]
  have bdl:θ ≤ P:=by
   calc θ=(P:ℝ)^((k:ℝ)⁻¹):=rfl
    _ ≤ (P:ℝ)^(1:ℝ):=ò g (by
        rw[inv_le_one₀  Á ]; linarith)
    _=P:=ō _
  have hX1:1 ≤ X:=by rw[t,ë  Á ];exact Á
  have R:0<X:=Á
  have S:X/4 ≤ (Q:ℝ):=by
   have L:(P:ℝ)/p ≤ Q:=by
    rw[E,ç r]
    have:P<p*(P/p+1):=Nat.lt_mul_div_succ P τ.pos
    push_cast
    have h':((P:ℕ):ℝ)<(p:ℝ)*((P/p:ℕ)+1):=É this
    exact Á
   have M:X/4 ≤ (P:ℝ)/p:=by
    rw[t,div_div,ñ  À  r]
    exact Å
   exact Á
  have A:(Q:ℝ) ≤ 2*X:=by
   have L:((P/p:ℕ):ℝ) ≤ (P:ℝ)/p:=Nat.cast_div_le
   have M:(P:ℝ)/p ≤ X:=by
    rw[t]; exact Ĺ  Á   Á  ψ.le
   rw[E]; push_cast;exact Á
  have T:1 ≤ Q:=by rw[E]; exact Nat.le_add_left 1 _
  have n:∀ N:ℕ,(p:ℝ)^N ≤ (4:ℝ)^N*(P:ℝ)^((N:ℝ)/k):=by
   intro N
   calc (p:ℝ)^N ≤ (4*θ)^N:=à r.le ω N
    _=(4:ℝ)^N*θ^N:=Ĉ _ _ _
    _ = (4:ℝ)^N*(P:ℝ)^((N:ℝ)/k):=by
        rw[hθ, ←  ă ((P:ℝ)^((k:ℝ)⁻¹)) N,
          ←  đ (è _)]
        congr 2
        ring
  have hJs:(J k s (Icc 1 (Q:ℤ)):ℝ) ≤ C*((4:ℝ)^|o| *(P:ℝ)^((1-(k:ℝ)⁻¹)*o)):=by
   refine (d Q T).trans (Û ?_ c)
   rw[đ j.le, ←  σ]
   exact ahj R S A
  have U:((k*(k-1)/2:ℕ):ℝ)=(k:ℝ)*(k-1)/2:=by
   rw[Nat.cast_div (Nat.even_mul_pred_self k).two_dvd  Ã ,ἲ,
    š  Â ]
   exact È
  have V:(h:ℝ)=2*s+(k:ℝ)*(k-1)/2:=by
   rw[D]; push_cast[U]; ring
  have W:(((k+s).factorial^2*(p^(2*s-1)*(p*(P^k*(k.factorial*
    p^(k*(k-1)/2))*J k s (Icc 1 (Q:ℤ))))):ℕ):ℝ) ≤ 
    v*(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ):=by
   have Y:p^(2*s-1)*(p*(P^k*(k.factorial*p^(k*(k-1)/2))*
     J k s (Icc 1 (Q:ℤ))))=p^h*P^k*k.factorial*J k s (Icc 1 (Q:ℤ)):=by
    have Z:p^(2*s-1)*p=p^(2*s):=by
     rw[ ←  œ]; congr 1; omega
    rw[D,ū, ←  Z]
    ring
   rw[Y]
   simp only[ἲ,ὸ]
   have β:(P:ℝ)^k=(P:ℝ)^(k:ℝ):=(ă _ _).symm
   have γ:(h:ℝ)/k+k+(1-(k:ℝ)⁻¹)*o=
     2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ:=by
    rw[V,ν]; push_cast;exact Ç
   calc ((k+s).factorial:ℝ)^2*((p:ℝ)^h*(P:ℝ)^k*k.factorial*
         (J k s (Icc 1 (Q:ℤ)):ℝ))
     ≤ ((k+s).factorial:ℝ)^2*(((4:ℝ)^h*(P:ℝ)^((h:ℝ)/k))*
         (P:ℝ)^(k:ℝ)*k.factorial*
         (C*((4:ℝ)^|o| *(P:ℝ)^((1-(k:ℝ)⁻¹)*o)))):=by
         rw[β]
         gcongr
         ·exact n h
    _ = v*((P:ℝ)^((h:ℝ)/k)*(P:ℝ)^(k:ℝ)*
         (P:ℝ)^((1-(k:ℝ)⁻¹)*o)):=by rw[ξ]; ring
    _ = v*(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ):=by
        rw[ ←  ù j, ←  ù j,γ]
  have δ:((2*((𝔃 p k s P).card*(k.factorial*P^s)):ℕ):ℝ) ≤ 
    w*(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+
     ((k:ℝ)*(k-1)/2-(s+1)/k)):=by
   have hb:=ahg p k s P τ.pos  Â   Â 
   have hb':((𝔃 p k s P).card:ℝ) ≤ (p.choose (k-1):ℝ)*
     (((k-1:ℕ):ℝ)*(Q:ℝ))^(k+s):=by
    rw[E] at *
    exact É hb
   have ε:(p.choose (k-1):ℝ) ≤ (p:ℝ)^(k-1):=by
    have:=Nat.choose_le_pow_div (α:=ℝ) (k-1) p
    refine this.trans (div_le_self  À  ?_)
    exact_mod_cast Ἥ.mpr (Nat.factorial_ne_zero _)
   have ζ:(((k-1:ℕ):ℝ)*(Q:ℝ))^(k+s) ≤ 
     (((k-1:ℕ):ℝ)*2)^(k+s)*(P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ)):=by
    rw[đ j.le, ←  σ,ă, ←  Ĉ,Ļ]
    apply à  À 
    exact Û A (è _)
   have x1:(((k-1:ℕ):ℝ))=(k:ℝ)-1:=by rw[š  Â ,ἳ]
   have γ:(((k-1:ℕ):ℝ))/k+(1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ)+s=
     2*((k+s:ℕ):ℝ)-k*(k+1)/2+((k:ℝ)*(k-1)/2-(s+1)/k):=by
    rw[x1]; push_cast;exact Ç
   have η:(P:ℝ)^s=(P:ℝ)^(s:ℝ):=(ă _ _).symm
   simp only[ἲ,ὸ,Nat.cast_ofNat]
   calc 2*((𝔃 p k s P).card*(k.factorial*(P:ℝ)^s))
     ≤ 2 * (((p:ℝ)^(k-1)*((((k-1:ℕ):ℝ)*2)^(k+s)*
         (P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ))))*(k.factorial*(P:ℝ)^s)):=by
         gcongr
         exact hb'.trans (å ε ζ  À   À )
    _ ≤ 2 * ((((4:ℝ)^(k-1)*(P:ℝ)^((((k-1:ℕ):ℝ))/k))*
          ((((k-1:ℕ):ℝ)*2)^(k+s)*
          (P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ))))*(k.factorial*(P:ℝ)^s)):=by
        gcongr
        exact n (k-1)
    _ = w*((P:ℝ)^((((k-1:ℕ):ℝ))/k)*
         (P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ))*(P:ℝ)^(s:ℝ)):=by
        rw[ρ,η]; ring
    _=_:=by rw[ ←  ù j, ←  ù j,γ]
  have ι:(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ) ≤ 
    (P:ℝ)^e:=
   ò g (by
    have hm:=ï ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)
    rw[he,B]
    linarith)
  have κ:(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+
    ((k:ℝ)*(k-1)/2-(s+1)/k)) ≤ (P:ℝ)^e:=
   ò g (by
    have hm:=Č ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)
    rw[he,B]
    linarith)
  have u:(J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ 
    (((k+s).factorial^2*(p^(2*s-1)*(p*(P^k*(k.factorial*
     p^(k*(k-1)/2))*J k s (Icc 1 (Q:ℤ))))):ℕ):ℝ)+
    ((2*((𝔃 p k s P).card*(k.factorial*P^s)):ℕ):ℝ):=by
   exact É z
  have uq:(J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ v*(P:ℝ)^e+w*(P:ℝ)^e:=by
   refine u.trans (Ĝ (W.trans ?_) (δ.trans ?_))
   ·exact Û ι x
   ·exact Û κ y
  linarith[ô H q]
lemma 𝖍 (k P:ℕ):J k k (Icc 1 (P:ℤ)) ≤ k.factorial*P^k:=by
 unfold J
 set S:=(𝓔 k (Icc (1:ℤ) P) ×ˢ 𝓔 k (Icc (1:ℤ) P)).filter
  (λ d=>𝓒 k k d.1=𝓒 k k d.2) with g
 refine (ϓ (f:=Prod.fst) S k.factorial ?_).trans ?_
 ·intro x _
  calc (S.filter λ d=>d.1=x).card
     ≤  ((𝓔 k (Icc (1:ℤ) P)).filter λ y=>𝓒 k k y=𝓒 k k x).card:=by
        apply ň Prod.snd
        ·intro d c
         rw[Ă,Ý,g,Ý,
          ý] at c
         rw[Ă,Ý]
         exact ⟨c.1.1.2,by rw[ ←  c.2]; exact c.1.2.symm⟩
        ·intro a h b j e
         rw[Ă,Ý] at h j
         exact ἶ (h.2.trans j.2.symm) e
   _ ≤ k.factorial:=by
       have:=𝕾 k 0 P (𝓒 k k x)
       simpa using this
 ·apply ů
  rw[ ←  𝔖 k P]
  apply Ģ
  intro x l
  rw[Đ] at l
  obtain ⟨d,c,rfl⟩:=l
  rw[g,Ý,ý] at c
  exact c.1.1
def 𝓺 (k:ℕ):ℕ → ℝ
 | 0=>(k:ℝ)*(k-1)/2
 | τ + 1=>max ((1-1/(k:ℝ))*𝓺 k τ)
     ((k:ℝ)*(k-1)/2-(((k*(τ+1):ℕ):ℝ)+1)/k)
lemma 𝔬 (k:ℕ) (a:2 ≤ k):
  ∀ τ,0 ≤ 𝓺 k τ∧𝓺 k τ ≤ (k:ℝ)*(k-1)/2:=by
 have b:(2:ℝ) ≤ k:=É a
 have c:0 ≤ 1-1/(k:ℝ):=by
  rw[ϩ,č  Á ];exact Á
 have d:1-1/(k:ℝ) ≤ 1:=by
  have:0 ≤ 1/(k:ℝ):=À
  exact Á
 intro τ
 induction τ with
 | zero=>
  simp only[𝓺]
  constructor
  ·have:(0:ℝ) ≤ (k:ℝ)-1:=by linarith
   exact À
  ·exact 𝒹
 | succ τ ih=>
  simp only[𝓺]
  constructor
  ·exact Ğ (ô c ih.1) (ï _ _)
  ·apply max_le
   ·exact Ò ih.1 ih.2
   ·have:0 ≤ (((k*(τ+1):ℕ):ℝ)+1)/k:=by positivity
    exact Á
lemma ane (k:ℕ) (a:2 ≤ k) (m:ℕ):
  𝓺 k (ἴ ((k:ℝ)*(k-1)/2)+m) ≤ 
   (1-1/(k:ℝ))^m*((k:ℝ)*(k-1)/2):=by
 have d:(2:ℝ) ≤ k:=É a
 have c:0 ≤ 1-1/(k:ℝ):=by
  rw[ϩ,č  Á ];exact Á
 set τ₀:=ἴ ((k:ℝ)*(k-1)/2) with e
 induction m with
 | zero=>simpa using (𝔬 k a τ₀).2
 | succ m ih=>
  rw[(Ä:τ₀+(m+1)=(τ₀+m)+1)]
  simp only[𝓺]
  have b:(k:ℝ)*(k-1)/2-(((k*(τ₀+m+1):ℕ):ℝ)+1)/k ≤ 
    (1-1/(k:ℝ))*𝓺 k (τ₀+m):=by
   have f:(k:ℝ)*(k-1)/2 ≤ τ₀:=ĳ _
   have g:(((k*(τ₀+m+1):ℕ):ℝ)+1)/k ≥ (τ₀:ℝ)+1:=by
    rw[ge_iff_le,ë  Á ]
    push_cast
    exact Å
   have h:=ô c (𝔬 k a (τ₀+m)).1
   exact Á
  rw[max_eq_left b,œ]
  calc (1-1/(k:ℝ))*𝓺 k (τ₀+m)
     ≤  (1-1/(k:ℝ))*((1-1/(k:ℝ))^m*((k:ℝ)*(k-1)/2)):=
        Û ih c
   _=(1-1/(k:ℝ))^m*(1-1/(k:ℝ))*((k:ℝ)*(k-1)/2):=Ä
end bt.au4
end


section
namespace bt.ZFR
open Complex Set Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
lemma 𝖀 {n:ℕ} (a:n≠0) (σ γ:ℝ):(Η (λ n:ℕ=>(Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re=Λ n*Ú (-σ*Ù n)*ċ (γ*Ù n):=by
 rw[ℱ a,Ũ,← cpow_neg,cpow_def_of_ne_zero (by exact_mod_cast a),← Ἑ,← ϭ (è n),
    show (Ù n:ℂ)*-((σ:ℂ)+γ*I)=((-σ*Ù n:ℝ):ℂ)+((-(γ*Ù n):ℝ):ℂ)*I by push_cast; ring,
    Complex.exp_add_mul_I,← ὓ,← Complex.ofReal_cos,← Complex.ofReal_sin]
 simp only[mul_re,ofReal_re,ofReal_im,add_re,I_re,I_im,mul_im,add_im,Real.cos_neg]; ring
lemma ahk {σ γ:ℝ} (hσ:1<σ):0 ≤ 3*(-𝒲 ⅈ (σ:ℂ)).re+4*(-𝒲 ⅈ ((σ:ℂ)+γ*I)).re+(-𝒲 ⅈ ((σ:ℂ)+((2*γ:ℝ):ℂ)*I)).re:=by
 have a:∀ γ':ℝ,-𝒲 ⅈ ((σ:ℂ)+γ'*I)=𝒳 (λ n:ℕ=>(Λ n:ℂ)) ((σ:ℂ)+γ'*I):=λ γ'=>by
  rw[ℎ (by simp; exact hσ),Ἁ,ὂ]
 have b:=a 0; simp only[ofReal_zero,𝒿,Τ] at b; rw[b,a γ,a (2*γ)]
 have s0:=ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(σ:ℂ)) (by simp; exact hσ)
 have c:=ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(σ:ℂ)+γ*I) (by simp; exact hσ)
 have d:=ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(σ:ℂ)+((2*γ:ℝ):ℂ)*I) (by simp; exact hσ)
 unfold 𝒳; rw[ὖ s0,ὖ c,ὖ d,← ᾕ,← ᾕ]
 have e:𝒮 λ n=>3*(Η (λ n:ℕ=>(Λ n:ℂ)) (σ:ℂ) n).re:=by simpa using (ὗ.summable s0).mul_left 3
 have f:𝒮 λ n=>4*(Η (λ n:ℕ=>(Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re:=by simpa using (ὗ.summable c).mul_left 4
 have g:𝒮 λ n=>(Η (λ n:ℕ=>(Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re:=by simpa using ὗ.summable d
 rw[← e.tsum_add f,← (e.add f).tsum_add g]
 refine tsum_nonneg λ n=>?_
 rcases eq_or_ne n 0 with rfl | hn; · simp
 have h0':(Η (λ n:ℕ=>(Λ n:ℂ)) (σ:ℂ) n).re=Λ n*Ú (-σ*Ù n):=by simpa using 𝖀 hn σ 0
 rw[h0',𝖀 hn,𝖀 hn,(Ä:2*γ*Ù n=2*(γ*Ù n)),Real.cos_two_mul]
 have:0 ≤ Λ n*Ú (-σ*Ù n):=ô ArithmeticFunction.vonMangoldt_nonneg (ê _).le
 nlinarith[ì (1+ċ (γ*Ù n))]
lemma z4:∃ xg > 0,∃ abe:ℝ,∀ η:ℝ,0<η → η<xg → (-𝒲 ⅈ ((1+η:ℝ):ℂ)).re ≤ 1/η+abe:=by
 obtain ⟨C,b⟩:=log_deriv_riemannZeta_add_inv_sub_bounded.bound
 rw[eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at b; obtain ⟨ε,hε,a⟩:=b
 refine ⟨ε,hε,C,λ η hη azu=>?_⟩
 set s:ℂ:=((1+η:ℝ):ℂ)
 have c:s≠1:=λ h=>by have:=ā re h; simp[s] at this;exact Á
 have d:=a (by rw[Ĕ,show s-1=(η:ℂ) by dsimp[s]; push_cast; ring,ĉ,î,é hη]; exact azu) c
 simp only[𝒽,ó] at d
 rw[show -𝒲 ⅈ s=((1/η:ℝ):ℂ)-(deriv ⅈ s/ⅈ s+(s-1)⁻¹) by rw[Ἁ,show (s-1)⁻¹=((1/η:ℝ):ℂ) by dsimp[s]; push_cast; ring]; ring,sub_re,ofReal_re]
 linarith[ώ (deriv ⅈ s/ⅈ s+(s-1)⁻¹),neg_le_abs (deriv ⅈ s/ⅈ s+(s-1)⁻¹).re]
lemma ux {a:ℝ} (b:0<a) (N:ℕ):∑ n∈ħ N,(n:ℝ)^(-(1+a)) ≤ 1+1/a:=by
 refine (ı (Ω.mpr (Â:N ≤ N+2)) λ _ _ _=>À).trans ?_
 rw[ὠ,ὠ,show ((0:ℕ):ℝ)^(-(1+a))=0 by rw[ά]; exact Real.zero_rpow  Á ,show ((0+1:ℕ):ℝ)^(-(1+a))=1 by simp]
 have d:∑ i∈ħ N,((i+1+1:ℕ):ℝ)^(-(1+a)) ≤ ∫ u in (1:ℝ)..1+N,u^(-(1+a)):=
  (Þ rfl λ i _=>by push_cast; ring_nf).le.trans (ℌ (x₀:=1) (a:=N) (f:=λ u:ℝ=>u^(-(1+a))) λ u e _ _ c=>ţ (Ï e.1) c  Á )
 have g:∫ u in (1:ℝ)..1+N,u^(-(1+a))=((1+N)^(-a)-1)/(-a):=by
  rw[ῴ (Or.inr ⟨Á,by rw[ť (by linarith[è (α:=ℝ) N])]; norm_num⟩),(Ä:-(1+a)+1=-a),Ὶ]
 have hI':((1+(N:ℝ))^(-a)-1)/(-a) ≤ 1/a:=by rw[div_neg,← ὂ]; exact ĸ (by linarith[ě (À:(0:ℝ) ≤ 1+N) (-a)]) b.le
 exact Á
lemma abf {s:ℂ} (b:1<s.re):(s.re-1)/s.re ≤ ‖ⅈ s‖:=by
 have c:=LSeries_one_mul_Lseries_moebius b; rw[LSeries_one_eq_riemannZeta b] at c
 have e:𝒮 λ n:ℕ=>‖Η (λ n:ℕ=>(μ n:ℂ)) s n‖:=summable_norm_iff.mpr (ℏ.mpr b)
 set a:=s.re-1
 have d:0<a:=Á
 have g:∀ n:ℕ,‖Η (λ n:ℕ=>(μ n:ℂ)) s n‖ ≤ (n:ℝ)^(-(1+a)):=λ n=>by
  rw[Ⅎ]; split_ifs with f; · positivity
  have l:(1:ℝ) ≤ n:=É (Ἥ.mpr f)
  have hμ:‖((μ n:ℤ):ℂ)‖ ≤ 1:=by rw[ὐ];exact É Ὂ
  exact (ĸ hμ  À ).trans_eq (by rw[show -(1+a)=-s.re by dsimp[a]; ring,Ο  Á ,ń])
 have j:‖𝒳 (λ n:ℕ=>(μ n:ℂ)) s‖ ≤ s.re/a:=
  ((ϧ e).trans ((ῤ g e (ἷ.mpr  Á )).trans (Real.tsum_le_of_sum_range_le (λ _=>À) (ux d)))).trans_eq (by have := d.ne'; field_simp; dsimp [a]; ring)
 have f:=ā norm c; rw[ä,𝒽] at f
 have k:0<‖𝒳 (λ n:ℕ=>(μ n:ℂ)) s‖:=lt_of_le_of_ne (á _) λ h=>by rw[← h,𝒾] at f; exact zero_ne_one f
 rw[show ‖ⅈ s‖=1/‖𝒳 (λ n:ℕ=>(μ n:ℂ)) s‖ by field_simp; linarith,ñ  Á  k]
 rw[ë d] at j;exact Å
end bt.ZFR
namespace bt.zd
open Complex Set Filter Topology Metric
lemma yb {f:ℂ → ℂ} (b:𝒦 ℂ f) (c:∀ ρ,𝒟 f ρ≠⊤) (S:ℿ ℂ):
  ∃ g:ℂ → ℂ,𝒦 ℂ g∧(∀ ρ∈S,g ρ≠0)∧(∀ z,f z=(∏ ρ∈S,(z-ρ)^(𝒞 f ρ))*g z)∧∀ w∉S,𝒟 g w=𝒟 f w:=by
 refine Ὠ S ⟨f,b,Ê,by simp,λ _ _=>rfl⟩ λ a S ha ⟨g,q,hgS,hfg,anf⟩=>?_
 have k:=anf a ha; set n:=𝒞 f a
 have s:𝒟 g a=n:=k.trans (ὰ (c a)).symm
 obtain ⟨t,o,p,j⟩:=((q.analyticAt a).analyticOrderAt_eq_natCast).mp s
 set g':ℂ → ℂ:=λ z=>if z=a then t a else g z/(z-a)^n
 have d:∀ z,g z=(z-a)^n*g' z:=λ z=>by
  by_cases 𝓖:z=a
  · subst 𝓖; have:=j.self_of_nhds; simp only[ĭ] at this; rw[this]; simp[g']
  · simp only[g',if_neg 𝓖]; rw[ὃ _ (Ϩ n (ć.mpr 𝓖))]
 have hg':𝒦 ℂ g':=λ z=>by
  by_cases 𝓖:z=a
  · subst 𝓖; refine o.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards[j] with w h; by_cases zu:w=z
    · simp[g',zu]
    · simp only[g',if_neg zu,h,ĭ]; rw[ᾄ _ (Ϩ n (ć.mpr zu))]
  · refine ((q z).div ((ĥ.sub (ὁ a)).pow n) (Ϩ n (ć.mpr 𝓖))).congr_of_eventuallyEq ?_
    filter_upwards[Ἴ.mem_nhds 𝓖] with w h; simp[g',show w≠a from h]
 refine ⟨g',hg',λ ρ s8=>?_,λ z=>by rw[Ὢ ha,hfg z,d z]; ring,λ w h=>?_⟩
 · rcases ᾷ.mp s8 with rfl | s8
   · simp[g',p]
   · exact λ l=>hgS ρ s8 (by rw[d ρ,l,𝒾])
 · rw[ᾷ,not_or] at h
   have e:g=(λ z=>(z-a)^n)*g':=funext d
   have r:𝒟 g w=𝒟 (λ z=>(z-a)^n) w+𝒟 g' w:=by rw[e]; exact ᾔ  Í  (hg'.analyticAt w)
   have l:𝒟 (λ z=>(z-a)^n) w=0:=ϥ.mpr (Or.inr (Ϩ n (ć.mpr h.1)))
   rw[l,Į] at r
   rw[← r,anf w h.2]
lemma aiy {f:ℂ → ℂ} (k:𝒦 ℂ f) (l:∀ ρ,𝒟 f ρ≠⊤) {a:ℂ} {u:ℝ} (e:0<u) (c:f a≠0) (S:ℿ ℂ)
  (j:∀ ρ∈S,ρ∈𝒴 a (2*u)) (d:∀ ρ∈𝒴 a (2*u),f ρ=0 → ρ∈S) {M:ℝ} (n:1 ≤ M) (b:∀ z∈𝒵 a (3*u),‖f z‖ ≤ M*‖f a‖):
  ‖𝒲 f a-∑ ρ∈S,(𝒞 f ρ:ℂ)/(a-ρ)‖ ≤ 2*(Ù M+(∑ ρ∈S,𝒞 f ρ)+1)/u:=by
 obtain ⟨g,t,γ,q,-⟩:=yb k l S
 set m:ℂ → ℕ:=λ ρ=>𝒞 f ρ
 set N:ℕ:=∑ ρ∈S,m ρ
 set P:ℂ → ℂ:=λ w=>∏ ρ∈S,(w-ρ)^m ρ
 have s:∀ w∈𝒴 a (2*u),g w≠0:=λ w o F=>if h:w∈S then γ w h F else h (d w o (by rw[q w,F,𝒾]))
 have x:g a≠0:=s a (mem_closedBall_self  À )
 have G:∀ w∈𝒵 a (3*u),u^N ≤ ‖P w‖:=λ w o=>by
  simp only[P,ᾗ,Ź]; rw[← Ἕ]; refine ἠ (λ _ _=>À) λ ρ s8=>à  À  ?_ _
  have y:=j ρ s8; rw[ῐ,Ĕ] at y; rw[𝓍,Ĕ] at o
  have:=Ὸ (w-a) (ρ-a); rw[(Ä:(w-a)-(ρ-a)=w-ρ)] at this;exact Á
 have H:‖P a‖ ≤ (2*u)^N:=by
  simp only[P,ᾗ,Ź]; rw[← Ἕ]; refine ἠ (λ _ _=>À) λ ρ s8=>à (á _) ?_ _
  have y:=j ρ s8; rw[ῐ,Ĕ] at y; rwa[norm_sub_rev]
 have J:∀ w∈𝒴 a (2*u),‖g w‖ ≤ M*2^N*‖g a‖:=λ w o=>by
  have K:‖g w‖ ≤ M*‖f a‖/u^N:=ℐ (U:=ball a (3*u)) isBounded_ball t.diffContOnCl (λ v p=>by
   rw[frontier_ball _  À ] at p
   have B:=G v p
   have L:‖f v‖=‖P v‖*‖g v‖:=by rw[q,ä]
   have:0<‖P v‖:=Ń  À  B
   have O:‖g v‖=‖f v‖/‖P v‖:=by rw[L]; field_simp
   exact O.le.trans (Ὀ  À  (b v p)  À  B))
   (by rw[ᾓ _  À ]; exact closedBall_subset_closedBall  Á  o)
  have Q:‖f a‖ ≤ ‖g a‖*(2*u)^N:=by rw[q,ä,ĝ]; exact Û H (á _)
  exact K.trans ((ĸ (Û Q  À )  À ).trans_eq (by rw[Ĉ]; field_simp))
 set φ:ℂ → ℂ:=λ w=>deriv g w/g w
 have hφ:𝒢 ℂ φ (ball a (2*u)):=λ w o=>(((t.analyticAt w).deriv.differentiableAt).div (t w) (s w (ball_subset_closedBall o))).differentiableWithinAt
 obtain ⟨h,E,r⟩:=hφ.isExactOn_ball.with_val_at a 0
 have η:∀ w∈ball a (2*u),g w*ü (-h w)=g a:=λ w o=>by
  have y:g w*ü (-h w)=g a*ü (-h a):=(isOpen_ball).is_const_of_deriv_eq_zero (convex_ball a _).isPreconnected
   (λ v p=>((t v).mul ((r v p).differentiableAt.neg.cexp)).differentiableWithinAt)
   (λ v p=>by rw[((t v).hasDerivAt.mul ((r v p).neg.cexp)).deriv]; have:=s v (ball_subset_closedBall p); simp only[φ,ὺ,ῗ]; field_simp; ring)
   o (mem_ball_self  À )
  rw[y,E,neg_zero,ᾰ,ó]
 set A:ℝ:=Ù M+N+1
 have θ:0<A:=by linarith[Ě n,è (α:=ℝ) N]
 have ι:∀ w∈ball a (2*u),(h w).re ≤ A:=λ w o=>by
  have T:g w=g a*ü (h w):=by rw[← η w o,Ļ,← Ϗ,neg_add_cancel,ᾰ,ó]
  have δ:=J w (ball_subset_closedBall o); rw[T,ä,ᾱ,ĝ (M*2^N)] at δ
  have V:=(ϸ (À:0<M*2^N)).mpr (ᾇ δ (Ρ.mpr x))
  rw[û  À   À ,Ā] at V
  have:Ù 2 ≤ 1:=by linarith[ĩ (Ã:(0:ℝ)<2)]
  nlinarith[è (α:=ℝ) N]
 have W:∀ v∈𝒵 a u,‖h v‖ ≤ 2*A:=λ v p=>by
  rw[𝓍,Ĕ] at p
  have ε:∀ w∈ball (0:ℂ) (2*u),a+w∈ball a (2*u):=λ w o=>by rw[Ῥ] at o; rw[mem_ball,Ĕ,ᾅ]; exact o
  have ζ:=ℑ (f:=λ w=>h (a+w)) (R:=2*u) θ (λ w o=>((r (a+w) (ε w o)).differentiableAt.comp w (ĥ.const_add a)).differentiableWithinAt)
   (λ w o=>ι (a+w) (ε w o))  À  (by rw[Ῥ,p]; linarith) (by simp[E])
  simp only[add_sub_cancel,p] at ζ; exact ζ.trans_eq (by field_simp; ring)
 have Y:‖deriv h a‖ ≤ 2*A/u:=ᾥ e (Ὓ (by rw[ᾓ _ e.ne']; exact λ v p=>(r v (closedBall_subset_ball  Á  p)).differentiableAt.differentiableWithinAt)) W
 have D:P a≠0:=λ F=>c (by rw[q a,show (∏ ρ∈S,(a-ρ)^m ρ)=P a from rfl,F,𝒿])
 have κ:𝒲 f a=𝒲 P a+𝒲 g a:=by rw[show f=λ w=>P w*g w from funext q]; exact logDeriv_mul a D x (by simp only[P]; fun_prop) (t a)
 have Z:𝒲 P a=∑ ρ∈S,(m ρ:ℂ)/(a-ρ):=by
  rw[show P=λ w=>∏ ρ∈S,(w-ρ)^m ρ from rfl,logDeriv_prod (f:=λ ρ w=>(w-ρ)^m ρ) (ὢ.mp D) (λ _ _=>by fun_prop)]
  exact Þ rfl λ ρ _=>by rw[logDeriv_fun_pow  Í ]; simp[Ἁ,Ũ]
 have β:𝒲 f a-∑ ρ∈S,(m ρ:ℂ)/(a-ρ)=deriv h a:=by
  rw[(r a (mem_ball_self  À )).deriv,κ,Z]; simp only[φ,Ἁ]; ring
 rw[β]; exact Y.trans_eq (by dsimp[A,N])
end bt.zd
namespace bt.abg
open Complex Set Filter Topology Metric bt.ZFR bt.zd
def GB (α A vd:ℝ):Prop:=∀ s:ℂ,vd ≤ |s.im| → 1-Ù |s.im|^(-α) ≤ s.re → s.re ≤ 3 → ‖ⅈ s‖ ≤ Ù |s.im|^A
def ZFR:Prop:=∀ K:ℝ,∃ afb:ℝ,∀ ρ:ℂ,ⅈ ρ=0 → 0<ρ.re → afb ≤ |ρ.im| → ρ.re ≤ 1-K*Ù (Ù |ρ.im|)/Ù |ρ.im|
lemma 𝔑 {s:ℂ} (a:s≠1):ⅉ s=(s-1)*ⅈ s:=by rw[riemannZeta_eq_inv_sub_mul a,← Ļ,mul_inv_cancel₀ (ć.mpr a),Ġ]
lemma tl (ρ:ℂ):𝒟 ⅉ ρ≠⊤:=by
 have a:𝒬 ℂ ⅉ univ:=λ z _=>ŷ.analyticAt z
 have b:ⅉ 2≠0:=by rw[𝔑  Ã ]; exact ϋ  Ã  (ῶ  Ã )
 exact a.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2) (mem_univ ρ) (by rw[ϥ.mpr (Or.inr b)]; exact ENat.zero_ne_top)
lemma 𝕯 {f:ℂ → ℂ} (a:𝒦 ℂ f) {U:Set ℂ} {ρ:ℂ} (b:ρ∈U):Ŀ f U ρ=(𝒞 f ρ:ℤ):=by
 rw[ℴ (λ z _=>(a.analyticAt z).meromorphicAt) b,(a.analyticAt ρ).meromorphicOrderAt_eq]
 unfold 𝒞; generalize 𝒟 f ρ=k; induction k using Ὕ <;> simp
lemma 𝕡 {t η u B:ℝ} (d:4 ≤ |t|) (hη:0<η) (e:η ≤ 1) (b:0<u) (k:u ≤ 1/4) (j:1 ≤ B)
  (a:∀ z∈𝒵 (((1+η:ℝ):ℂ)+t*I) (3*u),‖ⅈ z‖ ≤ B):
  (-𝒲 ⅈ (((1+η:ℝ):ℂ)+t*I)).re ≤ 1+8*(Ù (4*B/η)+1)/u∧
   ∀ ρ,ⅈ ρ=0 → ρ∈𝒴 (((1+η:ℝ):ℂ)+t*I) (2*u) →
    (-𝒲 ⅈ (((1+η:ℝ):ℂ)+t*I)).re ≤ 1+8*(Ù (4*B/η)+1)/u-(1/((((1+η:ℝ):ℂ)+t*I)-ρ)).re:=by
 set l:ℂ:=((1+η:ℝ):ℂ)+t*I
 have p:l.re=1+η:=by simp[l]
 have v:l.im=t:=by simp[l]
 have N:∀ w:ℂ,‖w-l‖ ≤ 3*u → w≠1:=λ w q h=>by rw[h] at q; have:=Ę (1-l); rw[sub_im,one_im,v,zero_sub,ϊ] at this;exact Á
 have o:l≠1:=N l (by rw[Υ,Χ]; linarith)
 have K:ⅉ l≠0:=by rw[𝔑 o]; exact ϋ (ć.mpr o) (ῶ (by rw[p]; linarith))
 have y:|t| *η/2 ≤ ‖ⅉ l‖:=by
  rw[𝔑 o,ä]
  have ζ:|t| ≤ ‖l-1‖:=by have:=Ę (l-1); rwa[sub_im,v,one_im,ļ] at this
  have A:=abf (s:=l) (by rw[p]; linarith); rw[p] at A
  have θ:η/2 ≤ (1+η-1)/(1+η):=by rw[(Ä:1+η-1=η),ñ  Ã   Á ];exact Å
  exact (Ä: |t| *η/2=|t| *(η/2)).le.trans (å ζ (θ.trans A)  Á  (á _))
 set M:ℝ:=4*B/η
 have δ:1 ≤ M:=by rw[ë hη];exact Á
 have n:∀ w∈𝒵 l (3*u),‖ⅉ w‖ ≤ M*‖ⅉ l‖:=λ w q=>by
  have O:‖w-l‖=3*u:=by rwa[𝓍,Ĕ] at q
  rw[𝔑 (N w O.le),ä]
  have ι:|w.re-(1+η)| ≤ 3*u:=by have:=ώ (w-l); rwa[sub_re,p,O] at this
  have φ:|w.im-t| ≤ 3*u:=by have:=Ę (w-l); rwa[sub_im,v,O] at this
  have κ:‖w-1‖ ≤ 2*|t|:=by
   have:=ύ (w-1); rw[sub_re,one_re,sub_im,one_im,ļ] at this; rw[𝒻] at ι
   have:|w.re-1| ≤ 2:=𝒻.mpr ⟨Á,by linarith⟩
   linarith[Ϣ w.im t]
  exact (å κ (a w q) (á _)  Á ).trans ((by dsimp[M]; rw[Ἃ,eq_div_iff hη.ne']; ring : 2*|t| *B=M*(|t| *η/2)).le.trans (Û y  Á ))
 set Z:Set ℂ:={ρ | ⅈ ρ=0∧ρ∈𝒴 l (2*u)}
 have P:Z.Finite:=((𝓆 l (2*u)).inter_riemannZetaZeros_finite).subset λ _ ⟨x,s8⟩=>⟨s8,x⟩
 set S:=P.toFinset
 have D:∀ ρ∈𝒴 l (2*u),ρ≠1:=λ ρ s8=>N ρ (by rw[ῐ,Ĕ] at s8; linarith)
 have ε:∀ ρ∈S,ρ∈𝒴 l (2*u):=λ ρ s8=>((Ć _).mp s8).2
 have E:∀ ρ∈𝒴 l (2*u),ⅉ ρ=0 → ρ∈S:=λ ρ s8 x=>by
  have Q:=D ρ s8; rw[𝔑 Q] at x; exact (Ć _).mpr ⟨(ᾠ.mp x).resolve_left (ć.mpr Q),s8⟩
 have T:1 ≤ M*‖ⅉ l‖:=by
  have:2*|t| *B ≤ M*‖ⅉ l‖:=(by dsimp[M]; rw[Ἃ,eq_div_iff hη.ne']; ring : 2*|t| *B=M*(|t| *η/2)).le.trans (Û y  Á )
  nlinarith[å d j  Ã  (Ė t)]
 have L:=ℋ (c:=l) (r:=2*u) (R:=3*u) (f:=ⅉ) (by rw[é  Á ]; linarith) (by rw[é  Á ,é  Á ]; linarith)
  T (λ z _=>ŷ.analyticAt z) K (by rw[é  Á ]; exact n)
 rw[é  Á ,mul_div_cancel_right₀ M (Ρ.mpr K).ne',show 3*u/(2*u)=3/2 by field_simp] at L
 have ν:Έ (Ŀ ⅉ (𝒴 l (2*u))) ⊆ ↑S:=λ w q=>by
  have F:=(Ŀ ⅉ _).supportWithinDomain q
  rw[Ă]; apply E w F; by_contra 𝓖; apply q; rw[𝕯 ŷ F]; simp[𝒞,ϥ.mpr (Or.inr 𝓖)]
 rw[Ῡ _ ν] at L; push_cast at L
 have χ:((∑ ρ∈S,𝒞 ⅉ ρ:ℕ):ℝ) ≤ 3*Ù M:=by
  rw[show ((∑ ρ∈S,𝒞 ⅉ ρ:ℕ):ℝ)=∑ ρ∈S,((Ŀ ⅉ (𝒴 l (2*u)) ρ:ℤ):ℝ) by simp only[Nat.cast_sum]; exact Þ rfl λ ρ s8=>by rw[𝕯 ŷ (ε ρ s8)]; simp]
  refine L.trans ((Ĺ (Ě δ) (Ã: (0:ℝ)<1/3) (by have:=Ţ (Ã:(0:ℝ)<3/2); norm_num at this; linarith)).trans_eq  Ä )
 set U:ℂ:=∑ ρ∈S,(𝒞 ⅉ ρ:ℂ)/(l-ρ)
 have V:‖𝒲 ⅉ l-U‖ ≤ 8*(Ù M+1)/u:=(aiy ŷ tl b K S ε E δ n).trans (ĸ  Á  b.le)
 have W:ⅈ =ᶠ[𝓝 l] λ w=>ⅉ w/(w-1):=by
  filter_upwards[Ἴ.mem_nhds o] with w q; rw[𝔑 q,ᾄ _ (ć.mpr q)]
 have Y:𝒲 ⅈ l=𝒲 ⅉ l-1/(l-1):=by
  rw[(logDeriv_congr_nhds W).self_of_nhds,logDeriv_div (f:=ⅉ) (g:=λ w=>w-1) l K (ć.mpr o) (ŷ l)  Í ]; congr 1; simp[Ἁ]
 have G:‖1/(l-1)‖ ≤ 1:=by rw[Ħ,𝒽,č (Ρ.mpr (ć.mpr o))]; have:=Ę (l-1); rw[sub_im,v,one_im,ļ] at this;exact Á
 have β:U.re=∑ ρ∈S,(𝒞 ⅉ ρ:ℝ)*(1/(l-ρ)).re:=by
  rw[Complex.re_sum]; exact Þ rfl λ ρ _=>by rw[Ἂ,← Ἑ,Complex.re_ofReal_mul]
 have γ:∀ ρ∈S,0 ≤ (1/(l-ρ)).re:=λ ρ s8=>by
  have Q:ρ.re<1:=by by_contra h; exact ł (𝓁.mp h) ((Ć _).mp s8).1
  rw[ń,Complex.inv_re]; exact ė (by rw[sub_re,p]; linarith) (Complex.normSq_nonneg _)
 have ξ:(-𝒲 ⅈ l).re ≤ 1+8*(Ù M+1)/u-∑ ρ∈S,(𝒞 ⅉ ρ:ℝ)*(1/(l-ρ)).re:=by
  rw[Y,neg_sub,sub_re,← β]
  have A:=ώ (𝒲 ⅉ l-U); rw[𝒻,sub_re] at A; linarith[ὒ (1/(l-1)),G,V,A.1]
 refine ⟨by linarith[ξ,ē (s:=S) λ ρ s8=>ô (è (α:=ℝ) (𝒞 ⅉ ρ)) (γ ρ s8)],λ ρ yw ahm=>?_⟩
 have H:ρ∈S:=(Ć _).mpr ⟨yw,ahm⟩
 have σ:(1:ℝ) ≤ 𝒞 ⅉ ρ:=by
  have x:ⅉ ρ=0:=by rw[𝔑 (D ρ ahm),yw,𝒾]
  have τ:𝒟 ⅉ ρ≠0:=λ h=>(ϥ.mp h).elim (· (ŷ.analyticAt ρ)) (· x)
  have J:1 ≤ 𝒞 ⅉ ρ:=by by_contra h; apply τ; rw[← ὰ (tl ρ),(Â:𝒞 ⅉ ρ=0)]; rfl
  exact É J
 have:=ἢ (f:=λ ρ=>(𝒞 ⅉ ρ:ℝ)*(1/(l-ρ)).re) (λ ρ s8=>ô (è _) (γ ρ s8)) H
 nlinarith[γ ρ H]
lemma apt:(∃ α<1,∃ A vd,GB α A vd) → ZFR:=by
 rintro ⟨α₀,hα₀,A₀,vd₀,hGB₀⟩
 set α:=max α₀ (1/2)
 set A:=max A₀ 0
 set vd:=max vd₀ 3
 have O:GB α A vd:=λ s hs M arh=>by
  have hl:1 ≤ Ù |s.im|:=by have:=õ (ê 1) (by linarith[Ϲ,(Č vd₀ 3).trans hs]:Ú 1 ≤ |s.im|); rwa[Ϝ] at this
  exact (hGB₀ s ((ï vd₀ 3).trans hs) (by linarith[ò hl (show -α ≤ -α₀ by linarith[ï α₀ (1/2)])]) arh).trans (ò hl (ï A₀ 0))
 have P:1/2 ≤ α:=Č _ _
 have bdo:α<1:=max_lt hα₀  Ã 
 have u:0 ≤ A:=Č _ _
 have l:3 ≤ vd:=Č _ _
 obtain ⟨N,ω,j,azx⟩:=z4
 intro K
 set c:ℝ:=2000*(A+4)
 set K':=max K 0
 set ε:=1-α
 have Q:0<c:=À
 have hε:0<ε:=Á
 set X₀:ℝ:=max (max 1 (4*(3*|j|+5))) (2/N)
 have e2:∀ᶠ L:ℝ in 𝒷,c*Ù L ≤ L^(1/2:ℝ):=by
  filter_upwards[(ᾒ (r:=1/2)  Ã ).bound (ℊ.mpr Q),𝒸 (1:ℝ)] with L hL hL1
  rw[î,î,ö (Ě hL1),ö (ě  Á  _)] at hL
  exact (Û hL Q.le).trans_eq (by field_simp)
 have e3:∀ᶠ L:ℝ in 𝒷,14*c*K'*Ù L^2 ≤ L^ε:=by
  set d:=14*c*K'
  filter_upwards[(ᾒ (r:=ε/2)  Á ).bound (ℊ.mpr (À:(0:ℝ)<d+1)),𝒸 (1:ℝ)] with L hL hL1
  rw[î,î,ö (Ě hL1),ö (ě  Á  _)] at hL
  have h2:Ù L^2 ≤ (1/(d+1))^2*L^ε:=by rw[← show (L^(ε/2))^2=L^ε by rw[← ă,← đ  Á ]; congr 1; push_cast; ring,← Ĉ]; exact à (Ě hL1) hL 2
  have R:d*(1/(d+1))^2 ≤ 1:=by rw[Ľ,Ϫ,ῲ,č  À ]; nlinarith[(À:0 ≤ d)]
  exact ((Û h2  À ).trans_eq  Ä ).trans ((ß R (ě  Á  _)).trans_eq (Ġ _))
 obtain ⟨L₁,azy⟩:=eventually_atTop.mp ((Ἲ.eventually_ge_atTop X₀).and (e2.and e3))
 refine ⟨max (vd+4) (Ú L₁),λ ρ yw _ hT=>?_⟩
 have S:ρ.re<1:=by by_contra h; exact ł (𝓁.mp h) yw
 set T:=|ρ.im|
 have f:vd+4 ≤ T:=(ï _ _).trans hT
 set L:=Ù T
 have U:L₁ ≤ L:=by have:=õ (ê _) ((Č _ _).trans hT); rwa[Ϝ] at this
 obtain ⟨hX,hc2,hc3⟩:=azy L U
 set b:=Ù L
 have a:1 ≤ b:=((ï _ _).trans (ï _ _)).trans hX
 have e:0<L:=Ξ  Á 
 have hL2:2 ≤ L:=by
  have:Ú 1 ≤ L:=by rw[← Ŏ e]; exact ÿ.mpr a
  exact Ï Ἰ
 set θ:ℝ:=(2*L)^(-α)
 have n:0<θ:=Ų  Á  _
 have J:θ ≤ 1:=ώ  Á   Á 
 have V:1/(2*L) ≤ θ:=by rw[ń,← ᾀ]; exact ò  Á   Á 
 have v:θ=(2:ℝ)^(-α)*L^(-α):=ģ  Ã  e.le
 have W:(1/2:ℝ) ≤ (2:ℝ)^(-α):=by rw[show (1/2:ℝ)=(2:ℝ)^(-1:ℝ) by rw[ᾀ]; norm_num]; exact ò  Ã   Á 
 have Y:c*b*θ ≤ 1:=by
  have q:θ ≤ L^(-(1/2:ℝ)):=by rw[v]; exact ((ß (ώ  Ã   Á ) (Ų e _).le).trans_eq (Ġ _)).trans (ò  Á   Á )
  exact (å hc2 q n.le (ě e.le _)).trans_eq (by rw[← ù e]; norm_num)
 have o:0<c*b:=À
 set η:ℝ:=θ/(c*b)
 have k:0<η:=À
 have Z:θ^2 ≤ η:=by rw[ë o]; linarith[Û Y n.le]
 have w:η ≤ θ/5:=Ĺ n.le  Ã  (by linarith[å (Á:5 ≤ c) a  Ã  Q.le])
 have p:η ≤ 1/b:=by rw[ñ o  Á ]; linarith[ß J (Á:(0:ℝ) ≤ b),ß (Á:(1:ℝ) ≤ c) (Á:(0:ℝ) ≤ b)]
 have β:η<N:=by
  have q:2 ≤ b*N:=by have:=((Č _ _).trans hX); rwa[ç ω] at this
  have h2:1/b ≤ N/2:=by rw[ñ  Á   Ã ];exact Á
  exact Á
 have δ:η*(3*|j|+5) ≤ 1/4:=by
  have h4:4*(3*|j|+5) ≤ b:=((Č _ _).trans (ï _ _)).trans hX
  exact (ß p  À ).trans (by rw[Ἃ,Ġ,ç  Á ]; linarith)
 set B:ℝ:=(2*L)^A
 have g:1 ≤ B:=Ł  Á  u
 have x:∀ t:ℝ,T ≤ |t| → |t| ≤ 2*T → ∀ z∈𝒵 (((1+η:ℝ):ℂ)+t*I) (3*(θ/4)),‖ⅈ z‖ ≤ B:=λ t htT bdm z 𝓖=>by
  rw[𝓍,Ĕ] at 𝓖
  have M:|z.re-(1+η)| ≤ 3*(θ/4):=by have:=ώ (z-(((1+η:ℝ):ℂ)+t*I)); rw[𝓖,show (z-(((1+η:ℝ):ℂ)+t*I)).re=z.re-(1+η) by simp] at this; exact this
  have um:|z.im-t| ≤ 3*(θ/4):=by have:=Ę (z-(((1+η:ℝ):ℂ)+t*I)); rw[𝓖,show (z-(((1+η:ℝ):ℂ)+t*I)).im=z.im-t by simp] at this; exact this
  rw[𝒻] at M
  have y:T-1 ≤ |z.im|:=by have:=Ϣ t z.im; rw[Ἷ] at this;exact Á
  have ζ:|z.im| ≤ 2*T+1:=by linarith[Ϣ z.im t]
  have D:0<Ù |z.im|:=Ξ  Á 
  have F:Ù |z.im| ≤ 2*L:=(õ (by linarith only[y,f,l]) (by nlinarith only[f,l,ζ] : |z.im| ≤ T^2)).trans_eq (by rw[Ā]; norm_num; rfl)
  have ι:θ ≤ Ù |z.im|^(-α):=ţ D F (Ó P)
  exact (O z (Õ y f) (by linarith only[M.1,k,ι,n]) (by linarith only[M.2,w,J])).trans (Ķ D.le F u)
 obtain ⟨hA1,awg⟩:=𝕡 (Õ f l) k (p.trans (by rw[č (Ó a)]; exact a))  À  (Ó J) g (x ρ.im 𝒹 (by linarith only[Ė ρ.im]))
 obtain ⟨hA2,-⟩:=𝕡 (by rw[Ŝ,abs_two]; linarith only[f,l]) k (p.trans (by rw[č (Ó a)]; exact a))  À  (Ó J) g (x (2*ρ.im) (by rw[Ŝ,abs_two]; linarith only[Ė ρ.im]) (by rw[Ŝ,abs_two]))
 set E:ℝ:=8*(Ù (4*B/η)+1)/(θ/4)
 have κ:4*B/η ≤ 4*B*(2*L)^2:=by
  rw[ç k]
  have h3:1 ≤ (2*L)^2*η:=((by rw[← Ĉ,mul_one_div_cancel (show 2*L≠0 by linarith only[e]),Ϫ] : (1:ℝ)=(2*L)^2*(1/(2*L))^2).le.trans
    (Û (à  À  V 2)  À )).trans (Û Z  À )
  linarith only[Û h3 (show (0:ℝ) ≤ 4*B by linarith only[g])]
 have ν:Ù (4*B/η)+1 ≤ (2*A+8)*b:=by
  have q:=õ (Ἄ (Ó g) k) κ
  rw[û  À   À ,û  Ã  (Ó g),ἄ (Ó e),Ā,û  Ã  e.ne'] at q; push_cast at q
  have h4:Ù 4 ≤ 3:=by linarith only[ĩ (Ã:(0:ℝ)<4)]
  have h5:Ù 2<1:=Ó Real.log_two_lt_d9
  linarith only[q,h4,h5,Û h5.le u,ô (show (0:ℝ) ≤ A+6 by linarith only[u]) (show (0:ℝ) ≤ b-1 by linarith only[a])]
 have ξ:E*η ≤ 1/20:=by
  rw[show E*η=32*(Ù (4*B/η)+1)/(c*b) by dsimp[E,η]; field_simp; ring,ç o]
  linarith only[ν,ô (show (0:ℝ) ≤ A+4 by linarith only[u]) (show (0:ℝ) ≤ b by linarith only[a])]
 have G:(((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I)-ρ=((1+η-ρ.re:ℝ):ℂ):=by apply ϐ <;> simp
 have H:0<1+η-ρ.re:=Õ k S
 have τ:η/7 ≤ 1-ρ.re:=by
  by_cases hin:ρ∈𝒴 (((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I) (2*(θ/4))
  · have hb:=awg ρ yw hin; rw[G,show (1/((1+η-ρ.re:ℝ):ℂ)).re=1/(1+η-ρ.re) by rw[← Complex.ofReal_one,← Complex.ofReal_div,ὕ]] at hb
    have φ:4*(1/(1+η-ρ.re)) ≤ 3*(1/η)+3*|j|+5+5*E:=by linarith only[ahk (σ:=1+η) (γ:=ρ.im) (Ó k),azx η k β,ό j,hA2,hb]
    have k3:4*η*(1/(1+η-ρ.re)) ≤ 7/2:=by have:=Û φ k.le; rw[ἐ,ἐ,ἐ,show η*(3*(1/η))=3 by field_simp] at this; linarith only[this,δ,ξ]
    have k4:=ß k3 H.le; rw[show 4*η*(1/(1+η-ρ.re))*(1+η-ρ.re)=4*η by field_simp] at k4; linarith only[k4]
  · rw[ῐ,Ĕ,not_le] at hin
    rw[show ‖ρ-(((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I)‖=1+η-ρ.re by rw[← norm_neg,neg_sub,G,ĉ,î,é H]] at hin; linarith only[hin,w,k]
 have χ:L^ε/2 ≤ θ*L:=by
  have hLε:L^ε=L^(-α)*L:=by rw[show ε=-α+1 by dsimp[ε]; ring,ù e,ō]
  rw[v,Ļ,← hLε]
  exact (Ä: L^ε/2=(1/2)*L^ε).le.trans (ß W (ě e.le _))
 have uq:K'*b/L ≤ η/7:=by
  have ψ:0<7*c*b:=À
  rw[ç e,show η/7*L=θ*L/(7*c*b) by dsimp[η]; ring,ë ψ]; linarith only[hc3,χ]
 linarith only[τ,uq,ĸ (ß (ï K 0) (by linarith only[a]:(0:ℝ) ≤ b)) e.le]
end bt.abg
end
section
namespace bt.abw
open Complex Real Filter Finset
def 𝔩 (T:ℝ):Set ℂ:={ρ | ⅈ ρ=0∧0<ρ.re∧|ρ.im| ≤ T}
lemma 𝕬 (T:ℝ):(𝔩 T).Finite:=((𝓆 (0:ℂ) (T+1)).inter_riemannZetaZeros_finite).subset λ ρ ⟨h0,tu,um⟩=>
 ⟨by
  rw[ῐ,ᾐ]
  have:ρ.re<1:=by by_contra h; exact ł (𝓁.mp h) h0
  have:=ύ ρ; rw[é tu] at this; linarith,h0⟩
export bt.abg (ZFR)
lemma aho (a:ZFR) {K:ℝ} (b:0 ≤ K):∃ ahp:ℝ,∀ T:ℝ,ahp ≤ T → ∀ ρ∈𝔩 T,ρ.re ≤ 1-K*Ù (Ù T)/Ù T:=by
 obtain ⟨n,o⟩:=a K; set c:=max n (Ú (Ú 1))
 have j:∃ g:ℝ,0<g∧∀ ρ∈𝔩 c,ρ.re ≤ 1-g:=by
  set F:=(𝕬 c).toFinset
  by_cases te:F.Nonempty
  · obtain ⟨f,p,q⟩:=F.exists_min_image (λ ρ=>1-ρ.re) te
    have v:f.re<1:=by by_contra h; exact ł (𝓁.mp h) ((Ć _).mp p).1
    exact ⟨1-f.re,Á,λ ρ s8=>by linarith[q ρ ((Ć _).mpr s8)]⟩
  · exact ⟨1,one_pos,λ ρ s8=>absurd ⟨ρ,(Ć _).mpr s8⟩ te⟩
 obtain ⟨g,r,s⟩:=j
 have v:𝒶 (λ T=>K*(Ù (Ù T)/Ù T)) 𝒷 (nhds 0):=by
  simpa using ((by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero : 𝒶 (λ u=>Ù u/u) 𝒷 (nhds 0)).comp Ἲ).const_mul K
 obtain ⟨ahp,t⟩:=((v.eventually (gt_mem_nhds r)).and (𝒸 c)).exists_forall_of_atTop
 refine ⟨ahp,λ T hT ρ ⟨awl,tu,um⟩=>?_⟩
 obtain ⟨w,x⟩:=t T hT; rw[Ῠ]
 by_cases wz:|ρ.im| ≤ c
 · linarith[s ρ ⟨awl,tu,wz⟩,show K*(Ù (Ù T)/Ù T)<g from w]
 · push Not at wz
   have k:=o ρ awl tu ((ï _ _).trans wz.le); rw[Ῠ] at k
   have l:Ú (Ú 1) ≤ |ρ.im|:=(Č _ _).trans wz.le
   have d:Ú 1 ≤ Ù |ρ.im|:=by rw[ϸ (Ń (ê _) l)]; exact l
   have e:Ù |ρ.im| ≤ Ù T:=õ (Ń (ê _) l) um
   linarith[Û (Real.log_div_self_antitoneOn (Set.mem_Ici.mpr d) (Set.mem_Ici.mpr (d.trans e)) e) b]
end bt.abw
end


section
namespace bt.ZD
open Complex Finset
open scoped Real
def 𝓕 (x:ℝ):ℂ:=ü (((2*π*x:ℝ):ℂ)*I)
lemma 𝔎 (x:ℝ):‖𝓕 x‖=1:=Ὅ _
lemma 𝔟 (x y:ℝ):𝓕 (x+y)=𝓕 x*𝓕 y:=by
 unfold 𝓕; rw[ ←  Ϗ]; congr 1;exact È
lemma an1 (k:ℤ):𝓕 k=1:=by
 unfold 𝓕
 have:(((2*π*(k:ℝ):ℝ):ℂ)*I)=(k:ℂ)*(2*π*I):=È
 rw[this,Complex.exp_int_mul_two_pi_mul_I]
lemma ahq (x:ℝ) (k:ℤ):𝓕 (x+k)=𝓕 x:=by
 rw[𝔟,an1,ó]
lemma 𝔉 (x:ℝ):𝓕 (-x)=Ø (𝓕 x):=by
 unfold 𝓕
 rw[ ←  Ἐ,Ż,ἕ,n1]
 congr 1;exact È
lemma 𝖃 (d:ℝ):𝓕 d=(ċ (2*π*d):ℂ)+(ú (2*π*d):ℂ)*I:=by
 unfold 𝓕; rw[Complex.exp_mul_I, ←  Complex.ofReal_cos, ←  Complex.ofReal_sin]
lemma 𝔡 {x y:ℝ} (a:0<x) (b:x ≤ y) (c:y<π):
  ċ y/ú y ≤ ċ x/ú x:=by
 have d:0<ú x:=Ϻ a  Á 
 have e:0<ú y:=Ϻ  Á  c
 rw[ñ e d]
 have h:=Real.sin_nonneg_of_nonneg_of_le_pi (ϩ.mpr b)  Á 
 rw[Real.sin_sub] at h
 exact Á
lemma an2 {x:ℝ} (b:0<x) (a:x ≤ π/2):0 ≤ ċ x/ú x:=
 ė (Real.cos_nonneg_of_mem_Icc ⟨Á,a⟩)
  (Ϻ b (Ï ī)).le
lemma an3 {x:ℝ} (a:0<x) (b:x ≤ π/2):ċ x/ú x ≤ 1/x:=by
 have c:0<ú x:=Ϻ a (Ï ī)
 rw[ñ c a]
 rcases ὀ b with h | h
 ·rw[h,Real.cos_pi_div_two]; simp[Real.sin_pi_div_two]
 ·have d:0<ċ x:=Real.cos_pos_of_mem_Ioo ⟨Á,h⟩
  have:=Real.lt_tan a h
  rw[Real.tan_eq_sin_div_cos,Ἅ d] at this
  exact Á
lemma ahr {d:ℝ} (a:ú (π*d)≠0):
  ((-1/2:ℂ)+((-(ċ (π*d)/ú (π*d))/2:ℝ):ℂ)*I)*(𝓕 d-1)=1:=by
 rw[𝖃]
 have e:2*π*d=2*(π*d):=Ä
 rw[e,Real.cos_two_mul,Real.sin_two_mul]
 set s:=ú (π*d)
 set c:=ċ (π*d)
 have b:s^2+c^2=1:=Real.sin_sq_add_cos_sq _
 apply ϐ
 ·simp only[mul_re,add_re,sub_re,ofReal_re,I_re,mul_im,ofReal_im,I_im,add_im,sub_im, one_re,one_im,div_ofNat_re,neg_re,div_ofNat_im,neg_im]
  field_simp
  ring
 ·simp only[mul_re,add_re,sub_re,ofReal_re,I_re,mul_im,ofReal_im,I_im,add_im,sub_im, one_re,one_im,div_ofNat_re,neg_re,div_ofNat_im,neg_im]
  field_simp
  linear_combination (-2*c:ℝ)*b
lemma apx (κ:ℕ → ℝ) (z:ℕ → ℂ) (𝓖:∀ j,‖z j‖=1) (K:ℕ)
  (a:∀ j,j+1<K+1 → κ j ≤ κ (j+1)):
  ‖∑ j∈ħ (K+1),(κ j:ℂ)*(z (j+1)-z j)-(κ K:ℂ)*z (K+1)+(κ 0:ℂ)*z 0‖
    ≤  κ K-κ 0:=by
 induction K with
 | zero=>
  rw[Υ,norm_le_zero_iff,Finset.sum_range_one]; ring
 | succ K b=>
  have ih':=b (λ j d=>a j  Â )
  have c:=a K  Â 
  rw[Ŕ]
  have e:∑ j∈ħ (K+1),(κ j:ℂ)*(z (j+1)-z j)+
    (κ (K+1):ℂ)*(z (K+1+1)-z (K+1))-(κ (K+1):ℂ)*z (K+1+1)+
    (κ 0:ℂ)*z 0=
    (∑ j∈ħ (K+1),(κ j:ℂ)*(z (j+1)-z j)-(κ K:ℂ)*z (K+1)+
     (κ 0:ℂ)*z 0)+((κ K-κ (K+1):ℝ):ℂ)*z (K+1):=by
   exact È
  rw[e]
  refine (Ē _ _).trans ?_
  rw[ä,𝓖,ó,ĉ,î,𝓂  Á ]
  exact Á
lemma adx (φ:ℕ → ℝ) (K:ℕ) {δ:ℝ} (a:0<δ) (f:δ ≤ 1/2)
  (b:∀ j<K,δ ≤ φ (j+1)-φ j∧φ (j+1)-φ j ≤ 1-δ)
  (c:∀ j,j+1<K → φ (j+1)-φ j ≤ φ (j+2)-φ (j+1)):
  ‖∑ j∈ħ (K+1),𝓕 (φ j)‖ ≤ 1+2*(ċ (π*δ)/ú (π*δ)):=by
 have q:0<π*δ:=ġ ī a
 have v:π*δ ≤ π/2:=Ð ī
 have E:=an2 q v
 rcases ş K with rfl | hK
 ·simp[𝔎];exact Á
 set d:ℕ → ℝ:=λ j=>φ (j+1)-φ j with s
 set B:ℝ:=ċ (π*δ)/ú (π*δ)
 set κ:ℕ → ℝ:=λ j=>-(ċ (π*d j)/ú (π*d j))/2 with hκ
 set z:ℕ → ℂ:=λ j=>𝓕 (φ j) with t
 have o:∀ j,‖z j‖=1:=λ j=>𝔎 _
 have n:∀ j<K,π*δ ≤ π*d j∧π*d j ≤ π-π*δ:=by
  intro j k
  obtain ⟨p,u⟩:=b j k
  constructor
  ·exact Û p ī.le
  ·have:=Û u ī.le;exact Á
 have w:∀ j<K,ú (π*d j)≠0:=by
  intro j k
  obtain ⟨p,u⟩:=n j k
  exact (Ϻ  Á   Á ).ne'
 have r:∀ j<K,-B/2 ≤ κ j∧κ j ≤ B/2:=by
  intro j k
  obtain ⟨p,u⟩:=n j k
  have N:ċ (π*d j)/ú (π*d j) ≤ B:=
   𝔡 q p  Á 
  have F:ċ (π-π*δ)/ú (π-π*δ) ≤ 
    ċ (π*d j)/ú (π*d j):=
   𝔡  Á  u  Á 
  rw[Real.cos_pi_sub,Real.sin_pi_sub,ὂ] at F
  simp only[hκ]
  constructor <;> linarith
 have x:∀ j,j+1<K → κ j ≤ κ (j+1):=by
  intro j k
  obtain ⟨p,_⟩:=n j  Â 
  obtain ⟨_,M⟩:=n (j+1) k
  have G:=c j k
  have:ċ (π*d (j+1))/ú (π*d (j+1)) ≤ 
    ċ (π*d j)/ú (π*d j):=
   𝔡  Á  (Û (by simpa [s] using G)
    ī.le)  Á 
  simp only[hκ];exact Á
 have y:∀ j<K,z j=((-1/2:ℂ)+(κ j:ℂ)*I)*(z (j+1)-z j):=by
  intro j k
  have A:z (j+1)=z j*𝓕 (d j):=by
   simp only[t,s]; rw[ ←  𝔟]; congr 1; ring
  rw[A,(Ä:z j*𝓕 (d j)-z j=z j*(𝓕 (d j)-1)),mul_left_comm,
   ahr (w j k),ó]
 obtain ⟨g,rfl⟩:∃ g,K=g+1:=⟨K-1,Â⟩
 have H:∑ j∈ħ (g+1),(-1/2:ℂ)*(z (j+1)-z j)=
   (-1/2:ℂ)*(z (g+1)-z 0):=by
  rw[ ←  í,ῄ (λ j=>z j)]
 have D:∑ j∈ħ (g+1),z j=(-1/2:ℂ)*(z (g+1)-z 0)+
   I*∑ j∈ħ (g+1),(κ j:ℂ)*(z (j+1)-z j):=by
  rw[Þ rfl (λ j k=>y j (Ď.mp k)), ←  H,í,
    ←  ŉ]
  exact Þ rfl (λ j _=>Ä)
 have l:∑ j∈ħ (g+1+1),z j=
   z (g+1)+(-1/2:ℂ)*(z (g+1)-z 0)+
    I*∑ j∈ħ (g+1),(κ j:ℂ)*(z (j+1)-z j):=by
  rw[Ŕ,D]; ring
 have J:=apx κ z o g (λ j k=>x j k)
 set T:=∑ j∈ħ (g+1),(κ j:ℂ)*(z (j+1)-z j)
 have O:‖T‖ ≤ (κ g-κ 0)+|κ g|+|κ 0|:=by
  have e:T=(T-(κ g:ℂ)*z (g+1)+(κ 0:ℂ)*z 0)+(κ g:ℂ)*z (g+1)-
    (κ 0:ℂ)*z 0:=Ä
  rw[e]
  refine (ĺ _ _).trans ?_
  refine (Ĝ (Ē _ _) 𝒹).trans ?_
  rw[ä,ä,o,o,ó,ó,ĉ,ĉ,
   î,î]
  exact Á
 rw[t] at l
 simp only at l
 rw[l]
 have L:𝓕 (φ (g+1))+(-1/2:ℂ)*(𝓕 (φ (g+1))-𝓕 (φ 0))=
   (1/2:ℂ)*𝓕 (φ (g+1))+(1/2:ℂ)*𝓕 (φ 0):=Ä
 rw[L]
 refine (Ē _ _).trans ?_
 refine (Ĝ (Ē _ _) 𝒹).trans ?_
 rw[ä,ä,ä,𝔎,𝔎,Ὄ]
 have p:‖(1/2:ℂ)‖=1/2:=Ã
 rw[p]
 obtain ⟨P,Q⟩:=r g  Â 
 obtain ⟨R,S⟩:=r 0  Â 
 have:(κ g-κ 0)+|κ g|+|κ 0| ≤ 2*B:=by
  rcases abs_cases (κ g) with ⟨h,_⟩ | ⟨h,_⟩ <;>
  rcases abs_cases (κ 0) with ⟨h',_⟩ | ⟨h',_⟩ <;> linarith
 exact Á
lemma arp {δ:ℝ} (a:0<δ) (b:δ ≤ 1/2):
  1+2*(ċ (π*δ)/ú (π*δ)) ≤ 2/δ:=by
 have c:0<π*δ:=ġ ī a
 have d:π*δ ≤ π/2:=Ð ī
 have h:=an3 c d
 have e:3<π:=ἀ
 have f:1/(π*δ) ≤ 1/(3*δ):=Ϥ  À   Å 
 have g:2/δ-(1+2*(1/(3*δ)))=(4/3-δ)/δ:=Ç
 have j:0 ≤ (4/3-δ)/δ:=ė  Á  a.le
 exact Á
lemma 𝕪 (φ:ℕ → ℝ) {A B:ℕ} (c:A ≤ B) {δ:ℝ} (a:0<δ) (b:δ ≤ 1/2)
  (k:ℤ) (d:∀ n,A ≤ n → n<B → k+δ ≤ φ (n+1)-φ n∧φ (n+1)-φ n ≤ k+1-δ)
  (f:∀ n,A ≤ n → n+1<B → φ (n+1)-φ n ≤ φ (n+2)-φ (n+1)):
  ‖∑ n∈Icc A B,𝓕 (φ n)‖ ≤ 2/δ:=by
 set ψ:ℕ → ℝ:=λ j=>φ (A+j)-k*(A+j:ℕ)
 have l:=adx ψ (B-A) a b
  (by
   intro j q
   obtain ⟨r,s⟩:=d (A+j)  Â   Â 
   simp only[ψ]; push_cast
   have e:A+(j+1)=A+j+1:=Ä
   rw[e]; constructor <;> linarith)
  (by
   intro j q
   have h:=f (A+j)  Â   Â 
   simp only[ψ]; push_cast
   have o:A+(j+1)=A+j+1:=Ä
   have p:A+(j+2)=A+j+2:=Ä
   rw[o,p]; linarith)
 have g:∑ n∈Icc A B,𝓕 (φ n)=∑ j∈ħ (B-A+1),𝓕 (ψ j):=by
  rw[ ←  Ŭ,ϒ]
  rw[(Â:B+1-A=B-A+1)]
  refine Þ rfl (λ j _=>?_)
  simp only[ψ]
  rw[ὅ,show (-( (k:ℝ)*((A+j:ℕ):ℝ)))=(((-(k*(A+j:ℕ)):ℤ)):ℝ) by
   push_cast; ring,ahq]
 rw[g]
 exact l.trans (arp a b)
lemma ady (φ:ℕ → ℝ) {A B:ℕ} (c:A ≤ B) {δ:ℝ} (d:0<δ)
  (f:δ ≤ 1/2) (k:ℤ)
  (g:∀ n,A ≤ n → n<B → k+δ ≤ φ (n+1)-φ n∧φ (n+1)-φ n ≤ k+1-δ)
  (h:∀ n,A ≤ n → n+1<B → φ (n+2)-φ (n+1) ≤ φ (n+1)-φ n):
  ‖∑ n∈Icc A B,𝓕 (φ n)‖ ≤ 2/δ:=by
 have j:=𝕪 (λ n=>-φ n) c d f (-k-1)
  (by
   intro n l o
   obtain ⟨a,b⟩:=g n l o
   push_cast; constructor <;> linarith)
  (by intro n l o; have:=h n l o; linarith)
 have e:∑ n∈Icc A B,𝓕 (-φ n)=Ø (∑ n∈Icc A B,𝓕 (φ n)):=by
  rw[Œ]; exact Þ rfl (λ n _=>𝔉 _)
 rw[e,į] at j
 exact j
def 𝓗 (φ:ℕ → ℝ) (n:ℕ):ℝ:=φ (n+1)-φ n
lemma 𝔞 (φ:ℕ → ℝ) {A B:ℕ} {a:ℝ}
  (b:∀ n,A ≤ n → n+2 ≤ B → a ≤ 𝓗 φ (n+1)-𝓗 φ n):
  ∀ j n,A ≤ n → n+j+1 ≤ B → (j:ℝ)*a ≤ 𝓗 φ (n+j)-𝓗 φ n:=by
 intro j
 induction j with
 | zero=>intro n _ _; simp
 | succ j ih=>
  intro n c f
  have d:=ih n c  Â 
  have e:=b (n+j)  Â   Â 
  rw[(Ä:n+(j+1)=n+j+1)]
  push_cast;exact Á
lemma 𝕺 (G:ℿ ℕ) (c:G.Nonempty)
  (d:∀ a∈G,∀ b∈G,∀ m,a ≤ m → m ≤ b → m∈G):
  G=Icc (G.min' c) (G.max' c):=by
 ext n
 constructor
 ·intro e
  exact ã.mpr ⟨G.min'_le n e,G.le_max' n e⟩
 ·intro e
  rw[ã] at e
  exact d _ (G.min'_mem c) _ (G.max'_mem c) n e.1 e.2
lemma 𝔲 (s:ℿ ℕ) (φ:ℕ → ℝ):‖∑ n∈s,𝓕 (φ n)‖ ≤ s.card:=by
 refine (Ą _ _).trans ?_
 simp[𝔎]
lemma aeo (G:ℿ ℕ) (c:ℝ) (d:0 ≤ c)
  (h:∀ a∈G,∀ b∈G,a ≤ b → (b:ℝ)-a ≤ c):(G.card:ℝ) ≤ c+1:=by
 rcases G.eq_empty_or_nonempty with k | te
 ·rw[k]; simp;exact Á
 have e:G.min' te ≤ G.max' te:=G.min'_le _ (G.max'_mem te)
 have j:G ⊆ Icc (G.min' te) (G.max' te):=λ n g=>
  ã.mpr ⟨G.min'_le n g,G.le_max' n g⟩
 have f:=Ģ j
 rw[ű] at f
 have l:=h _ (G.min'_mem te) _ (G.max'_mem te) e
 have o:((G.max' te+1-G.min' te:ℕ):ℝ)=(G.max' te:ℝ)-G.min' te+1:=by
  rw[š  Â ];exact È
 have p:(G.card:ℝ) ≤ ((G.max' te+1-G.min' te:ℕ):ℝ):=É f
 exact Á
lemma 𝕱             (φ : ℕ → ℝ) {A B : ℕ} (d : A + 1 ≤ B) {lam δ : ℝ} (e   : 0 < lam)
    (f : 0 < δ) (h  : δ ≤ 1 / 2)
    (c : ∀ n, A ≤ n → n + 2 ≤ B → lam ≤ 𝓗 φ (n + 1) - 𝓗 φ n) :
    ‖∑ n ∈ Icc A B, 𝓕 (φ n)‖ ≤
      1 + (𝓗 φ (B - 1) - 𝓗 φ A + 2) * (2 * δ / lam + 1 + 2 / δ) := by
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1,Â⟩
  simp only [έ]
  have u := 𝔞    φ c
  have mono : ∀ n m, A ≤ n → n ≤ m → m ≤ j → 𝓗 φ n ≤ 𝓗 φ m := by
    intro n m o v M
    have := u (m - n) n o  Â 
    rw [(Â:n + (m - n) = m)] at this
    have : (0 : ℝ) ≤ ((m - n : ℕ) : ℝ) * lam :=À
    exact Á
  set κ : ℕ → ℤ := λ n => ⌊𝓗 φ n + δ⌋ with hκ
  have p   : ∀ n m, A ≤ n → n ≤ m → m ≤ j → κ n ≤ κ m := by
    intro n m o v M
    exact Int.floor_le_floor (by linarith [mono n m o v M])
  have q : ∀ n, (κ n : ℝ) ≤ 𝓗 φ n + δ ∧ 𝓗 φ n + δ < κ n + 1 := λ n =>
    ⟨Ἤ _, Ὦ _⟩
  rw [Finset.sum_Icc_succ_top  Â , ← Ŋ
    (g := κ) (t := Icc (κ A) (κ j)) (by
      intro n o
      rw [ã] at o ⊢
      exact ⟨p   A n 𝒹 o.1 o.2, p   n j o.1 o.2 𝒹⟩)]
  set W : ℝ := 2 * δ / lam + 1 + 2 / δ
  have N   : ∀ k : ℤ, ‖∑ n ∈ Icc A j with κ n = k, 𝓕 (φ n)‖ ≤ W := by
    intro k
    rw [← Ů _ (λ n => 𝓗 φ n < k + δ)]
    refine (Ē _ _).trans ?_
    rw [ὧ, ὧ]
    set D := (Icc A j).filter (λ n => κ n = k ∧ 𝓗 φ n < k + δ)
    set l := (Icc A j).filter (λ n => κ n = k ∧ ¬ 𝓗 φ n < k + δ)
    have E : ‖∑ n ∈ D, 𝓕 (φ n)‖ ≤ 2 * δ / lam + 1 := by
      refine (𝔲                  _ _).trans ?_
      refine aeo               D (2 * δ / lam)  À  ?_
      intro a r b w H
      simp only [D, Ý, ã] at r w
      have K := u (b - a) a r.1.1  Â 
      rw [(Â:a + (b - a) = b), š H] at K
      have O  := (q a).1
      rw [r.2.1] at O 
      have P := w.2.2
      rw [ë e  ];exact Á
    have K : ‖∑ n ∈ l, 𝓕 (φ n)‖ ≤ 2 / δ := by
      rcases l.eq_empty_or_nonempty with T | te 
      · rw [T]; simp;exact À
      have L    : ∀ a ∈ l, ∀ b ∈ l, ∀ m, a ≤ m → m ≤ b → m ∈ l := by
        intro a r b E m x J
        simp only [l, Ý, ã] at r E ⊢
        refine ⟨⟨Â, by omega⟩, ?_, ?_⟩
        · have := p   a m r.1.1 x  Â 
          have := p   m b  Â  J E.1.2
          omega
        · have := mono a m r.1.1 x  Â 
          intro Z ; exact r.2.2  Á 
      rw [𝕺            l te  L   ]
      have F : l.min' te  ≤ l.max' te  := l.min'_le _ (l.max'_mem te )
      have G   : ∀ n, l.min' te  ≤ n → n ≤ l.max' te  → n ∈ l := λ n y c =>
        L    _ (l.min'_mem te ) _ (l.max'_mem te ) n y c
      refine 𝕪           φ F f h  k ?_ ?_
      · intro n y s
        have o := G   n y s.le
        simp only [l, Ý, ã] at o
        have := q n
        rw [o.2.1] at this
        change k + δ ≤ 𝓗 φ n ∧ 𝓗 φ n ≤ k + 1 - δ
        constructor
        · push Not at o; exact o.2.2
        · exact Ï this.2
      · intro n y s
        have o := G   (n + 1)  Â  s.le
        simp only [l, Ý, ã] at o
        have := mono n (n + 1) (by have := (G   n y  Â ); simp only [l, Ý, ã] at this; exact this.1.1)  Â  o.1.2
        simpa [𝓗] using this
    exact Á
  have Q    : (((Icc (κ A) (κ j)).card : ℕ) : ℝ) ≤ 𝓗 φ j - 𝓗 φ A + 2 := by
    rw [Ζ]
    have R : κ A ≤ κ j := p   A j 𝒹  Â  𝒹
    have S : (0 : ℤ) ≤ κ j + 1 - κ A :=Â
    have : (((κ j + 1 - κ A).toNat : ℕ) : ℝ) = ((κ j + 1 - κ A : ℤ) : ℝ) := by
      have := ā (λ z : ℤ => (z : ℝ)) (Ἡ S)
      exact É this
    rw [this]; push_cast
    have U := (q A).2
    have V := (q j).1
    exact Á
  have Y : 0 ≤ W :=À
  calc ‖∑ k ∈ Icc (κ A) (κ j), ∑ n ∈ Icc A j with κ n = k, 𝓕 (φ n) + 𝓕 (φ (j + 1))‖
      ≤ ‖∑ k ∈ Icc (κ A) (κ j), ∑ n ∈ Icc A j with κ n = k, 𝓕 (φ n)‖ + 1 := by
        refine (Ē _ _).trans ?_; rw [𝔎     ]
    _ ≤ (∑ k ∈ Icc (κ A) (κ j), W) + 1 := by
        gcongr
        exact (Ą _ _).trans (â (λ k _ => N   k))
    _ = ((Icc (κ A) (κ j)).card : ℝ) * W + 1 := by rw [ð, ø]
    _ ≤ (𝓗 φ j - 𝓗 φ A + 2) * W + 1 := by gcongr
    _ = _ :=Ä
lemma afg (φ:ℕ → ℝ) {A B:ℕ} (c:A+1 ≤ B) {a:ℝ} (b:0<a)
  (d:∀ n,A ≤ n → n+2 ≤ B → a ≤ 𝓗 φ (n+1)-𝓗 φ n):
  ‖∑ n∈Icc A B,𝓕 (φ n)‖ ≤ (𝓗 φ (B-1)-𝓗 φ A+2)*(6+4/Ü a):=by
 have p:0 ≤ 𝓗 φ (B-1)-𝓗 φ A:=by
  have:=𝔞 φ d (B-1-A) A 𝒹  Â 
  rw[(Â:A+(B-1-A)=B-1)] at this
  have:(0:ℝ) ≤ ((B-1-A:ℕ):ℝ)*a:=À
  exact Á
 have f:0<Ü a:=Ť.mpr b
 have q:Ü a^2=a:=Ϟ b.le
 have g:∃ δ:ℝ,0<δ∧δ ≤ 1/2∧2*δ/a+1+2/δ ≤ 5+4/Ü a:=by
  by_cases hl:a ≤ 1/4
  ·refine ⟨Ü a,f, ?_, ?_⟩
   ·rw[show (1/2:ℝ)=Ü (1/4) by
     rw[(Ã:(1/4:ℝ)=(1/2)^2),ķ  Ã ]]
    exact ĵ hl
   ·have h:=Ŵ b.le
    have:2*Ü a/a=2/Ü a:=by
     rw[div_eq_div_iff b.ne' f.ne']; linear_combination 2*h
    rw[this]
    have:4/Ü a=2/Ü a+2/Ü a:=Ä
    exact Á
  ·push Not at hl
   refine ⟨1/2,Ã,𝒹, ?_⟩
   have j:1/Ü a ≤ 4:=by
    rw[ç f]
    have:(1/4:ℝ) ≤ Ü a:=by
     rw[show (1/4:ℝ)=Ü (1/16) by
      rw[(Ã:(1/16:ℝ)=(1/4)^2),ķ  Ã ]]
     exact ĵ  Á 
    exact Á
   have h2':2*(1/2)/a=(1/Ü a)*(1/Ü a):=by
    rw[div_mul_div_comm,Ġ,Ŵ b.le]; ring
   rw[h2']
   have:(1/Ü a)*(1/Ü a) ≤ 4*(1/Ü a):=
    ß j  À 
   have e:4/Ü a=4*(1/Ü a):=Ä
   have k:2/(1/2:ℝ)=4:=Ã
   rw[e,k];exact Á
 obtain ⟨δ,l,o,s⟩:=g
 have:=𝕱 φ c b l o d
 have r:0 ≤ 4/Ü a:=À
 calc ‖∑ n∈Icc A B,𝓕 (φ n)‖ ≤ 1+(𝓗 φ (B-1)-𝓗 φ A+2)*(2*δ/a+1+2/δ):=
       this
  _ ≤ 1+(𝓗 φ (B-1)-𝓗 φ A+2)*(5+4/Ü a):=by gcongr
  _ ≤ _:=Å
lemma 𝕽 (f:ℕ → ℂ) {A B H r:ℕ} (a:H ≤ A) (c:r<H)
  (b:∀ n,(n<A∨B<n) → f n=0):
  ∑ m∈Icc (A+1-H) B,f (m+r)=∑ n∈Icc A B,f n:=by
 rw[ ←  Ŭ, ←  Ŭ,Finset.sum_Ico_add']
 symm
 apply Finset.sum_subset
 ·intro n d
  simp only[Ş] at d ⊢
  omega
 ·intro n _ d
  apply b
  simp only[Ş] at d
  omega
lemma arq (z:ℕ → ℂ) {A B H:ℕ} (a:H ≤ A)
  (b:∀ n,(n<A∨B<n) → z n=0):
  (H:ℝ)^2*‖∑ n∈Icc A B,z n‖^2 ≤ ((B+H-A:ℕ):ℝ)*
   ∑ r∈ħ H,∑ r'∈ħ H,
    ‖∑ m∈Icc (A+1-H) B,z (m+r)*Ø (z (m+r'))‖:=by
 set M:=Icc (A+1-H) B
 set v:ℕ → ℂ:=λ m=>∑ r∈ħ H,z (m+r)
 have c:M.card=B+1-(A+1-H):=by simp only[M,ű]
 have d:(H:ℂ)*∑ n∈Icc A B,z n=∑ m∈M,v m:=by
  simp only[v]
  rw[Ĩ]
  rw[Þ rfl (λ r j=>𝕽 z a (Ď.mp j) b)]
  rw[ð,ľ,ø]
 have f:‖∑ m∈M,v m‖^2 ≤ (M.card:ℝ)*∑ m∈M,‖v m‖^2:=by
  calc ‖∑ m∈M,v m‖^2 ≤ (∑ m∈M,‖v m‖)^2:=by
        gcongr; exact Ą _ _
   _ ≤ _:=sq_sum_le_card_mul_sum_sq
 have g:∀ m,(‖v m‖^2:ℝ)=(∑ r∈ħ H,∑ r'∈ħ H,
   z (m+r)*Ø (z (m+r'))).re:=by
  intro m
  have:v m*Ø (v m)=∑ r∈ħ H,∑ r'∈ħ H,
    z (m+r)*Ø (z (m+r')):=by
   simp only[v]; rw[Œ,ŭ]
  rw[ ←  this,Ϯ]
  norm_cast
 have k:∑ m∈M,‖v m‖^2 ≤ ∑ r∈ħ H,∑ r'∈ħ H,
   ‖∑ m∈M,z (m+r)*Ø (z (m+r'))‖:=by
  simp_rw[g]
  rw[ ←  Complex.re_sum]
  rw[Ĩ]
  simp_rw[Ĩ (s:=M)]
  refine (ὒ _).trans ?_
  exact (Ą _ _).trans (â (λ r _=>Ą _ _))
 have e:(H:ℝ)^2*‖∑ n∈Icc A B,z n‖^2=‖∑ m∈M,v m‖^2:=by
  rw[ ←  d,ä,Ĉ,Ž]
 have h:M.card ≤ B+H-A:=by rw[c]; omega
 rw[e]
 refine f.trans ?_
 have l:0 ≤ ∑ m∈M,‖v m‖^2:=ē (λ _ _=>À)
 calc (M.card:ℝ)*∑ m∈M,‖v m‖^2 ≤ ((B+H-A:ℕ):ℝ)*∑ m∈M,‖v m‖^2:=by
       gcongr
  _ ≤ _:=by gcongr
def 𝔙 (φ:ℕ → ℝ) (n:ℕ):ℝ:=𝓗 φ (n+1)-𝓗 φ n
def 𝔅 (φ:ℕ → ℝ) (n:ℕ):ℝ:=𝔙 φ (n+1)-𝔙 φ n
lemma 𝖒 (u:ℕ → ℝ) {A:ℕ} {c:ℝ}:
  ∀ j,(∀ n,A ≤ n → n<A+j → u (n+1)-u n ≤ c) → u (A+j)-u A ≤ j*c:=by
 intro j
 induction j with
 | zero=>intro _; simp
 | succ j ih=>
  intro h
  have a:=ih (λ n a b=>h n a  Â )
  have b:=h (A+j)  Â   Â 
  rw[(Ä:A+(j+1)=A+j+1)]
  push_cast;exact Á
lemma 𝕦 (φ:ℕ → ℝ) (h m:ℕ):
  𝓗 (λ m=>φ (m+h)-φ m) m=∑ j∈ħ h,𝔙 φ (m+j):=by
 have:=ῄ (λ j=>𝓗 φ (m+j)) h
 have e:∑ j∈ħ h,𝔙 φ (m+j)=∑ j∈ħ h,(𝓗 φ (m+(j+1))-𝓗 φ (m+j)):=by
  refine Þ rfl (λ j _=>?_)
  simp only[𝔙]; rw[(Ä:m+(j+1)=m+j+1)]
 rw[e,this]
 simp only[𝓗]
 rw[(Ä:m+1+h=m+h+1)]
 simp only[Τ]
 ring
lemma 𝔷 (φ:ℕ → ℝ) (h n:ℕ):
  𝓗 (λ m=>φ (m+h)-φ m) (n+1)-𝓗 (λ m=>φ (m+h)-φ m) n=
   ∑ j∈ħ h,𝔅 φ (n+j):=by
 rw[𝕦,𝕦, ←  ϑ]
 refine Þ rfl (λ j _=>?_)
 simp only[𝔅]
 rw[(Ä:n+1+j=n+j+1)]
lemma agg (φ:ℕ → ℝ) {A B:ℕ} (d:A ≤ B) {ν κ:ℝ} (hν:0<ν)
  (a:ν^2 ≤ 1/2) (hκ:1 ≤ κ) (f:2/ν ≤ A)
  (b:∀ n,A ≤ n → n+3 ≤ B → ν^4 ≤ 𝔅 φ n∧𝔅 φ n ≤ κ*ν^4):
  ‖∑ n∈Icc A B,𝓕 (φ n)‖^2 ≤ 
   22*κ*((B-A+1:ℕ):ℝ)^2*ν+22*((B-A+1:ℕ):ℝ)/ν^2:=by
 set N:ℕ:=B-A+1 with α
 have δ:ν ≤ 1:=Å
 have G:1 ≤ 1/ν:=by rw[ë hν];exact Á
 have ε:1 ≤ 1/ν^2:=by rw[ë  À ];exact Å
 have ζ:(1:ℝ) ≤ N:=by exact_mod_cast (Â:1 ≤ N)
 have u:((Icc A B).card:ℝ)=N:=by
  rw[ű,α,(Â:B+1-A=B-A+1)]
 have U:‖∑ n∈Icc A B,𝓕 (φ n)‖ ≤ N:=by
  rw[ ←  u]; exact 𝔲 _ _
 set H:ℕ:=⌈1/ν⌉₊ with hH
 have v:1/ν ≤ H:=ĳ _
 have w:(H:ℝ) ≤ 2/ν:=by
  have:=Ō (À:0 ≤ 1/ν)
  have:(2:ℝ)/ν=1/ν+1/ν:=Ä
  exact Á
 have η:(1:ℝ) ≤ H:=G.trans v
 have q:H ≤ A:=É (w.trans f)
 by_cases hHN:N<H
 ·
  have h1:(N:ℝ)<1/ν:=Nat.lt_ceil.mp hHN
  have J:1/ν ≤ 1/ν^2:=by
   rw[ñ hν  À ];exact Å
  have hp:0 ≤ 22*κ*(N:ℝ)^2*ν:=À
  have h3':(N:ℝ)*(1/ν^2) ≤ 22*N/ν^2:=by
   rw[ῲ]; gcongr;exact Á
  have θ:‖∑ n∈Icc A B,𝓕 (φ n)‖^2 ≤ (N:ℝ)*(N:ℝ):=by
   rw[sq]; exact å U U (á _)  À 
  have h4:(N:ℝ)*(N:ℝ) ≤ (N:ℝ)*(1/ν^2):=
   Û  Á   À 
  exact Á
 push Not at hHN
 set o:ℝ:=10*N*κ*ν+11/ν^2 with s
 have ι:0 ≤ o:=À
 set z:ℕ → ℂ:=λ n=>if A ≤ n∧n ≤ B then 𝓕 (φ n) else 0 with 𝓖
 have D:∀ n,(n<A∨B<n) → z n=0:=by
  intro n l; simp only[𝓖]; rw[if_neg  Â ]
 have hS':∑ n∈Icc A B,𝓕 (φ n)=∑ n∈Icc A B,z n:=by
  refine Þ rfl (λ n l=>?_)
  rw[ã] at l; simp only[𝓖]; rw[if_pos l]
 set C:ℕ → ℕ → ℂ:=λ r k=>
  ∑ m∈Icc (A+1-H) B,z (m+r)*Ø (z (m+k)) with hC
 have x:∀ r k,k<r → r<H → 
   C r k=∑ n∈Icc A (B-(r-k)),𝓕 (φ (n+(r-k))-φ n):=by
  intro r k hrr p
  set h:=r-k
  have ξ:C r k=∑ m∈Icc (A+1-H) B,
    (λ n=>z (n+h)*Ø (z n)) (m+k):=by
   refine Þ rfl (λ m _=>?_)
   simp only
   rw[(Â:m+k+h=m+r)]
  rw[ξ,𝕽 (λ n=>z (n+h)*Ø (z n)) q  Â 
   (λ n l=>by simp only[D n l,map_zero,𝒾])]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  ·intro n l; simp only[ã] at l ⊢; omega
  ·intro n l
   simp only[Finset.mem_sdiff,ã] at l
   rw[D (n+h)  Â ,𝒿]
  ·intro n l
   simp only[ã] at l
   simp only[𝓖]
   rw[if_pos  Â ,if_pos  Â , ←  𝔉, ←  𝔟]
   ring_nf
 have K:∀ r k,C r k=Ø (C k r):=by
  intro r k
  simp only[hC,Œ,Ż,Complex.conj_conj]
  exact Þ rfl (λ m _=>ĝ _ _)
 have L:∀ r,r<H → ‖C r r‖ ≤ N:=by
  intro r p
  have:C r r=∑ n∈Icc A B,(λ n=>z n*Ø (z n)) n:=by
   rw[ ←  𝕽 (λ n=>z n*Ø (z n)) q p
    (λ n l=>by simp only[D n l,𝒿])]
  rw[this]
  refine (Ą _ _).trans ?_
  have:∀ n∈Icc A B,‖z n*Ø (z n)‖ ≤ 1:=by
   intro n l
   rw[ã] at l
   simp only[𝓖]; rw[if_pos l,ä,į,𝔎];exact Ã
  refine (â this).trans ?_
  rw[ð,ø,ó,u]
 have y:∀ h,1 ≤ h → h<H → 
   ‖∑ n∈Icc A (B-h),𝓕 (φ (n+h)-φ n)‖ ≤ o:=by
  intro h R S
  set g:ℕ → ℝ:=λ m=>φ (m+h)-φ m with β
  have ρ:1 ≤ o:=by
   have:0 ≤ 10*N*κ*ν:=À
   have e:(11:ℝ)/ν^2=11*(1/ν^2):=Ä
   rw[s,e];exact Á
  by_cases hlen:A+1 ≤ B-h
  ·have J:∀ n,A ≤ n → n+2 ≤ B-h → ν^4 ≤ 𝓗 g (n+1)-𝓗 g n:=by
    intro n l T
    rw[β,𝔷]
    have:∀ j∈ħ h,ν^4 ≤ 𝔅 φ (n+j):=λ j F=>
     (b (n+j)  Â  (by have:=Ď.mp F; omega)).1
    have E:=â this
    rw[ð,ľ,ø] at E
    have:(1:ℝ) ≤ h:=É R
    nlinarith[ą hν 4]
   have σ:0<ν^2:=À
   have M:=𝕱 g hlen (ą hν 4) σ a J
   have hD:𝓗 g (B-h-1)-𝓗 g A ≤ N*(2*κ*ν^3):=by
    have V:=𝖒 (𝓗 g) (A:=A) (c:=h*(κ*ν^4)) (B-h-1-A) (by
     intro n l T
     rw[β,𝔷]
     have:∀ j∈ħ h,𝔅 φ (n+j) ≤ κ*ν^4:=λ j F=>
      (b (n+j)  Â  (by have:=Ď.mp F; omega)).2
     have E:=â this
     rw[ð,ľ,ø] at E
     exact E)
    rw[(Â:A+(B-h-1-A)=B-h-1)] at V
    have F:((B-h-1-A:ℕ):ℝ) ≤ N:=by
     rw[α]; exact_mod_cast  Â 
    have τ:(h:ℝ)*ν ≤ 2:=by
     have:(h:ℝ) ≤ H:=É S.le
     have:=(ë hν).mp (this.trans w);exact Á
    have W:0 ≤ (h:ℝ)*(κ*ν^4):=À
    calc 𝓗 g (B-h-1)-𝓗 g A ≤ ((B-h-1-A:ℕ):ℝ)*(h*(κ*ν^4)):=V
     _ ≤ N*(h*(κ*ν^4)):=by gcongr
     _=N*(κ*ν^3)*(h*ν):=Ä
     _ ≤ N*(κ*ν^3)*2:=by gcongr
     _=_:=Ä
   have hw:2*ν^2/ν^4+1+2/ν^2 ≤ 5/ν^2:=by
    have e:2*ν^2/ν^4=2/ν^2:=by field_simp
    rw[e]
    have χ:(5:ℝ)/ν^2=2/ν^2+2/ν^2+1/ν^2:=Ä
    rw[χ];exact Á
   have ψ:0 ≤ 𝓗 g (B-h-1)-𝓗 g A:=by
    have:=𝔞 g J (B-h-1-A) A 𝒹  Â 
    rw[(Â:A+(B-h-1-A)=B-h-1)] at this
    have:(0:ℝ) ≤ ((B-h-1-A:ℕ):ℝ)*ν^4:=À
    exact Á
   have ω:0 ≤ 2*ν^2/ν^4+1+2/ν^2:=À
   calc ‖∑ n∈Icc A (B-h),𝓕 (φ (n+h)-φ n)‖
      ≤  1+(𝓗 g (B-h-1)-𝓗 g A+2)*(2*ν^2/ν^4+1+2/ν^2):=M
    _ ≤ 1+(N*(2*κ*ν^3)+2)*(5/ν^2):=by gcongr
    _=1+10*N*κ*ν+10/ν^2:=Ç
    _ ≤ o:=by
     rw[s]
     have e:(11:ℝ)/ν^2=10/ν^2+1/ν^2:=Ä
     rw[e];exact Á
  ·
   have W:(Icc A (B-h)).card ≤ 1:=by rw[ű]; omega
   refine (𝔲 _ _).trans ?_
   have:((Icc A (B-h)).card:ℝ) ≤ 1:=É W
   exact Á
 have O:∀ r,r<H → ∀ k,k<H → ‖C r k‖ ≤ (if k=r then (N:ℝ) else 0)+o:=by
  intro r p k t
  rcases lt_trichotomy k r with γ | heq | hgt
  ·rw[if_neg γ.ne,x r k γ p,Į]
   exact y (r-k)  Â   Â 
  ·rw[if_pos heq,heq]; linarith[L r p]
  ·rw[if_neg hgt.ne',K,į,x k r hgt t,Į]
   exact y (k-r)  Â   Â 
 have P:∀ r,r<H → ∑ k∈ħ H,‖C r k‖ ≤ N+H*o:=by
  intro r p
  refine (â (λ k t=>O r p k (Ď.mp t))).trans ?_
  rw[ŉ,Finset.sum_ite_eq' (ħ H) r,if_pos (Ď.mpr p),
   ð,ľ,ø]
 have bd4:∑ r∈ħ H,∑ k∈ħ H,‖C r k‖ ≤ H*(N+H*o):=by
  refine (â (λ r p=>P r (Ď.mp p))).trans ?_
  rw[ð,ľ,ø]
 have Y:=arq z q D
 rw[ ←  hS'] at Y
 have hBH:((B+H-A:ℕ):ℝ) ≤ 2*N:=by
  have:B+H-A ≤ 2*N:=Â
  exact É this
 have Z:(H:ℝ)^2*‖∑ n∈Icc A B,𝓕 (φ n)‖^2 ≤ (2*N)*(H*(N+H*o)):=by
  refine Y.trans ?_
  have h0:0 ≤ ∑ r∈ħ H,∑ k∈ħ H,‖C r k‖:=
   ē (λ _ _=>ē (λ _ _=>á _))
  calc ((B+H-A:ℕ):ℝ)*∑ r∈ħ H,∑ k∈ħ H,‖C r k‖
     ≤  (2*N)*∑ r∈ħ H,∑ k∈ħ H,‖C r k‖:=by gcongr
   _ ≤ _:=by gcongr
 have Q:(0:ℝ)<H:=Á
 have e:(2*(N:ℝ))*(H*(N+H*o))=(H:ℝ)^2*(2*N*(N/H+o)):=by
  field_simp
 rw[e] at Z
 have hX:=ᾇ Z  À 
 have hNH:(N:ℝ)/H ≤ N*ν:=by
  rw[ç Q]
  have:=(ç hν).mp v
  exact Å
 calc ‖∑ n∈Icc A B,𝓕 (φ n)‖^2 ≤ 2*N*(N/H+o):=hX
  _ ≤ 2*N*(N*ν+o):=by gcongr
  _ = 2*(N:ℝ)^2*ν+20*κ*(N:ℝ)^2*ν+22*N/ν^2:=by
      rw[s];exact Ç
  _ ≤ _:=by
      have:2*(N:ℝ)^2*ν ≤ 2*κ*(N:ℝ)^2*ν:=by
       have:0 ≤ (N:ℝ)^2*ν:=À
       exact Å
      exact Á
end bt.ZD
namespace bt.ZD
open Complex Finset Filter Topology
open scoped Real
def 𝓦 (s:ℂ) (n:ℕ):ℂ:=
 ∫ x in (n:ℝ)..(n+1),((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)
lemma ahs {x:ℝ} (a:0<x) (r:ℂ):(x:ℂ)^(r+1)=x*(x:ℂ)^r:=by
 rw[ž _ _ (ofReal_ne_zero.mpr a.ne'),Ἒ,ĝ]
lemma zw (s:ℂ) {n:ℕ} (a:1 ≤ n):
  𝒩 (λ x:ℝ=>((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) (ϟ (n:ℝ) (n+1)):=by
 have d:(0:ℝ)<n:=É a
 intro x b
 rw[ť  Á ] at b
 have c:0<x:=Ï b.1
 apply ℒ
 apply ℛ
 ·exact (continuous_ofReal.comp (continuous_id.sub ϣ)).continuousAt
 ·exact continuousAt_ofReal_cpow_const x _ (Or.inr c.ne')
lemma 𝕛 {s:ℂ} (b:s≠0) (c:s≠1) {n:ℕ} (a:1 ≤ n):
  𝓦 s n=((n+1:ℂ)^(1-s)-(n:ℂ)^(1-s))/(1-s)+
   n*((n+1:ℂ)^(-s)-(n:ℂ)^(-s))/s:=by
 have o:(0:ℝ)<n:=É a
 have e:(1-s)≠0:=ć.mpr (Ϛ c)
 set F:ℝ → ℂ:=λ y=>(y:ℂ)^(1-s)/(1-s)+n*(y:ℂ)^(-s)/s with l
 have f:∀ x∈ϟ (n:ℝ) (n+1),𝒱 F
   (((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) x:=by
  intro x h
  rw[ť  Á ] at h
  have g:0<x:=Ï h.1
  have j:=(Ό g.ne' e).div_const (1-s)
  have 𝔙:=((Ό g.ne' (neg_ne_zero.mpr b)).const_mul
   (n:ℂ)).div_const s
  refine (j.add 𝔙).congr_deriv ?_
  have k:(1-s-1:ℂ)=(-s-1)+1:=Ä
  rw[k,ahs g]
  field_simp
  push_cast
  ring
 have d:=(zw s a).intervalIntegrable (μ:=MeasureTheory.volume)
 unfold 𝓦
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt f d]
 simp only[l]
 push_cast
 field_simp
 ring
lemma 𝔨 {s:ℂ} (d:0 ≤ s.re) {n:ℕ} (c:1 ≤ n):
  ‖𝓦 s n‖ ≤ (n:ℝ)^(-s.re-1):=by
 have g:(0:ℝ)<n:=É c
 have:=ℼ (a:=(n:ℝ)) (b:=n+1)
  (C:=(n:ℝ)^(-s.re-1))
  (f:=λ x:ℝ=>((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) (by
   intro x e
   rw[Set.uIoc_of_le  Á ] at e
   have h:0<x:=Ï e.1
   rw[ä,ĉ,î,norm_cpow_eq_rpow_re_of_pos h]
   have j:|x-n| ≤ 1:=by rw[𝒻]; constructor <;> linarith[e.1,e.2]
   have k:x^(-s-1).re ≤ (n:ℝ)^(-s.re-1):=by
    have:(-s-1).re=-s.re-1:=Ê
    rw[this]
    exact ţ g e.1.le  Á 
   calc |x-n| *x^(-s-1).re ≤ 1*(n:ℝ)^(-s.re-1):=by
         gcongr
    _=_:=Ġ _)
 unfold 𝓦
 simpa using this
lemma alp {s:ℂ} (b:0<s.re) {n:ℕ} (a:1 ≤ n):
  ‖𝓦 s n‖ ≤ ((n:ℝ)^(-s.re)-((n:ℝ)+1)^(-s.re))/s.re:=by
 have k:(0:ℝ)<n:=É a
 have c:(n:ℝ) ≤ n+1:=Á
 unfold 𝓦
 refine (intervalIntegral.norm_integral_le_integral_norm c).trans ?_
 have f:𝒩 (λ x:ℝ=>x^(-s.re-1)) (ϟ (n:ℝ) (n+1)):=by
  intro x d
  rw[ť c] at d
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (Ï d.1))).continuousWithinAt
 have g:∫ x in (n:ℝ)..(n+1),‖((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)‖ ≤ 
   ∫ x in (n:ℝ)..(n+1),x^(-s.re-1):=by
  apply ἇ c
  ·exact ((zw s a).norm).intervalIntegrable
  ·exact f.intervalIntegrable
  ·intro x d
   have j:0<x:=Ï d.1
   rw[ä,ĉ,î,norm_cpow_eq_rpow_re_of_pos j]
   have l:|x-n| ≤ 1:=by rw[𝒻]; constructor <;> linarith[d.1,d.2]
   have:(-s-1).re=-s.re-1:=Ê
   rw[this]
   calc |x-n| *x^(-s.re-1) ≤ 1*x^(-s.re-1):=by gcongr
    _=_:=Ġ _
 refine g.trans (ő ?_)
 rw[ῴ (Or.inr ⟨Á,by
  rw[ť c]; intro h; linarith[h.1]⟩)]
 have e:-s.re-1+1=-s.re:=Ä
 rw[e]
 have hs':-s.re≠0:=Á
 field_simp
 ring
lemma aiz {s:ℂ} (c:s≠0) (a:s≠1) {M:ℕ} (b:1 ≤ M):
  1/((M:ℂ)+1)^s=
   ((M:ℂ)^(1-s)-((M:ℂ)+1)^(1-s))/(s-1)-s*𝓦 s M:=by
 have d:(0:ℝ)<M:=É b
 have e:(M:ℂ)≠0:=É d.ne'
 have f:(M:ℂ)+1≠0:=by
  have:(0:ℝ)<M+1:=Á
  exact É this.ne'
 have g:(1-s)≠0:=ć.mpr (Ϛ a)
 have h:(s-1)≠0:=ć.mpr a
 have j:(M:ℂ)^(1-s)=M*(M:ℂ)^(-s):=by
  rw[(Ä:(1-s:ℂ)=-s+1),ž _ _ e,Ἒ,ĝ]
 have k:((M:ℂ)+1)^(1-s)=((M:ℂ)+1)*((M:ℂ)+1)^(-s):=by
  rw[(Ä:(1-s:ℂ)=-s+1),ž _ _ f,Ἒ,ĝ]
 have l:1/((M:ℂ)+1)^s=((M:ℂ)+1)^(-s):=by
  rw[Complex.cpow_neg,ń]
 rw[𝕛 c a b,l,j,k]
 field_simp
 ring
lemma agi {s:ℂ} (a:s≠0) (b:s≠1) {N:ℕ} (c:1 ≤ N) (j:ℕ):
  ∑ k∈ħ (N+j),1/((k:ℂ)+1)^s=
   ∑ k∈ħ N,1/((k:ℂ)+1)^s+((N:ℂ)^(1-s)-((N+j:ℕ):ℂ)^(1-s))/
    (s-1)-s*∑ k∈ħ j,𝓦 s (k+N):=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[(Ä:N+(j+1)=(N+j)+1),Ŕ,ih,Ŕ,
   aiz a b (Â:1 ≤ N+j)]
  push_cast
  rw[(Ä:j+N=N+j)]
  ring
lemma ad0 {s:ℂ} (a:1<s.re) {N:ℕ} (b:1 ≤ N):
  ⅈ s=∑ k∈ħ N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
   s*∑' k,𝓦 s (k+N):=by
 have e:s≠0:=by intro h; rw[h] at a; simp at a;exact Á
 have f:s≠1:=by intro h; rw[h] at a; simp at a
 have c:HasSum (λ k:ℕ=>1/((k:ℂ)+1)^s) (ⅈ s):=by
  rw[zeta_eq_tsum_one_div_nat_add_one_cpow a]
  have:𝒮 (λ k:ℕ=>1/((k:ℂ)+1)^s):=by
   have:=(Ϧ 1).mpr (ᾦ.mpr a)
   simpa using this
  exact this.hasSum
 have d:𝒮 (λ k:ℕ=>𝓦 s (k+N)):=by
  refine ῥ (g:=λ k:ℕ=>((k+N:ℕ):ℝ)^(-s.re-1)) ?_ ?_
  ·exact (Ϧ N).mpr (ἷ.mpr  Á )
  ·intro k; exact 𝔨  Á   Â 
 have l:𝒶 (λ j=>∑ k∈ħ (N+j),1/((k:ℂ)+1)^s) 𝒷
   (𝓝 (ⅈ s)):=by
  have:=c.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
  refine this.congr (λ j=>?_)
  simp only[Ἠ,add_comm j N]
 have n:𝒶 (λ j:ℕ=>((N+j:ℕ):ℂ)^(1-s)) 𝒷 (𝓝 0):=by
  rw[tendsto_zero_iff_norm_tendsto_zero]
  have o:𝒶 (λ j:ℕ=>((N+j:ℕ):ℝ)^(-(s.re-1))) 𝒷 (𝓝 0):=by
   have:=(Ὁ (Á:0<s.re-1)).comp
    (Ὺ.comp (tendsto_add_atTop_nat N))
   refine this.congr (λ j=>?_)
   simp only[Ἠ]; push_cast; ring_nf
  refine o.congr (λ j=>?_)
  have p:(0:ℝ)<((N+j:ℕ):ℝ):=by exact_mod_cast (Â:0<N+j)
  rw[show (((N+j:ℕ):ℂ))=(((N+j:ℕ):ℝ):ℂ) by push_cast; rfl,
   norm_cpow_eq_rpow_re_of_pos p]
  congr 1; simp
 have q:𝒶 (λ j=>∑ k∈ħ j,𝓦 s (k+N)) 𝒷 (𝓝 (∑' k,𝓦 s (k+N))):=
  d.hasSum.tendsto_sum_nat
 have r:𝒶 (λ j=>∑ k∈ħ N,1/((k:ℂ)+1)^s+
   ((N:ℂ)^(1-s)-((N+j:ℕ):ℂ)^(1-s))/(s-1)-
    s*∑ k∈ħ j,𝓦 s (k+N)) 𝒷
   (𝓝 (∑ k∈ħ N,1/((k:ℂ)+1)^s+((N:ℂ)^(1-s)-0)/(s-1)-
    s*∑' k,𝓦 s (k+N))):=by
  refine ((Ἀ.add ((Ἀ.sub n).div_const _)).sub
   (Ἀ.mul q))
 have:=tendsto_nhds_unique l (r.congr (λ j=>(agi e f b j).symm))
 rw[this,ļ]
def 𝔄:Set ℂ:={s | 1/8<s.re∧1/2<s.im}
lemma 𝕼:IsOpen 𝔄:=
 (n2 ϣ ϫ).inter
  (n2 ϣ Complex.continuous_im)
lemma aht:Convex ℝ 𝔄:=
 (convex_halfSpace_re_gt (1/8)).inter (convex_halfSpace_im_gt (1/2))
lemma 𝕵 {s:ℂ} (a:s∈𝔄):s≠0∧s≠1:=by
 obtain ⟨_,b⟩:=a
 constructor <;> (intro h; rw[h] at b; simp at b; try linarith)
lemma adb (N k:ℕ) (a:1 ≤ N):
  𝒢 ℂ (λ s=>𝓦 s (k+N)) 𝔄:=by
 have j:1 ≤ k+N:=Â
 have g:((k+N:ℕ):ℂ)≠0:=by exact_mod_cast (Â:k+N≠0)
 have h:((k+N:ℕ):ℂ)+1≠0:=by
  have:(0:ℝ)<((k+N:ℕ):ℝ)+1:=À
  exact É this.ne'
 refine DifferentiableOn.congr (f:=λ s:ℂ=>
   ((((k+N:ℕ):ℂ)+1)^(1-s)-((k+N:ℕ):ℂ)^(1-s))/(1-s)+
   ((k+N:ℕ):ℂ)*((((k+N:ℕ):ℂ)+1)^(-s)-((k+N:ℕ):ℂ)^(-s))/s) ?_ ?_
 ·intro s e
  obtain ⟨c,d⟩:=𝕵 e
  have b:(1-s)≠0:=ć.mpr (Ϛ d)
  apply Ἔ
  apply DifferentiableAt.add
  ·apply Ὑ _ _ b
   ·exact ((ĥ.const_sub 1).const_cpow (Or.inl h)).sub
     ((ĥ.const_sub 1).const_cpow (Or.inl g))
   ·exact ĥ.const_sub 1
  ·apply Ὑ _ ĥ c
   exact (((ĥ.neg).const_cpow (Or.inl h)).sub
    ((ĥ.neg).const_cpow (Or.inl g))).const_mul _
 ·intro s e
  obtain ⟨c,d⟩:=𝕵 e
  show 𝓦 s (k+N)=_
  rw[𝕛 c d j]
lemma 𝔫 {s:ℂ} (a:s∈𝔄) {N:ℕ} (b:1 ≤ N):
  ⅈ s=∑ k∈ħ N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
   s*∑' k,𝓦 s (k+N):=by
 set g:ℂ → ℂ:=λ s=>∑ k∈ħ N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
     s*∑' k,𝓦 s (k+N) with v
 have c:(N:ℂ)≠0:=by exact_mod_cast (Â:N≠0)
 have r:𝒬 ℂ ⅈ 𝔄:=by
  apply ᾶ _ 𝕼
  intro s a
  exact (Ἶ (𝕵 a).2).differentiableWithinAt
 have d:𝒢 ℂ g 𝔄:=by
  have e:𝒢 ℂ (λ s=>∑' k,𝓦 s (k+N)) 𝔄:=by
   refine differentiableOn_tsum_of_summable_norm
    (u:=λ k:ℕ=>((k+N:ℕ):ℝ)^(-(9/8:ℝ)))
    ((Ϧ N).mpr (ἷ.mpr  Ã ))
    (λ k=>adb N k b) 𝕼 ?_
   intro k s a
   refine (𝔨 (Ï a.1)  Â ).trans ?_
   apply ò
   ·exact_mod_cast (Â:1 ≤ k+N)
   ·exact Ï a.1
  intro s a
  obtain ⟨q,t⟩:=𝕵 a
  have f:s-1≠0:=ć.mpr t
  apply ℜ
  ·apply DifferentiableWithinAt.add
   ·apply Ἔ
    apply ᾴ
    intro k _
    have j:((k:ℂ)+1)≠0:=by
     have:(0:ℝ)<(k:ℝ)+1:=À
     exact É this.ne'
    apply Ὑ (ὁ _) _
    ·exact ᾧ q |>.mpr j |> λ h=>by
      simpa using (ᾧ q).mpr j
    ·exact ĥ.const_cpow (Or.inl j)
   ·apply Ἔ
    exact ((ĥ.const_sub 1).const_cpow (Or.inl c)).div
     (ĥ.sub_const 1) f
  ·exact differentiableWithinAt_id.mul (e s a)
 have l:𝒬 ℂ g 𝔄:=d.analyticOnNhd 𝕼
 have n:(2+2*I:ℂ)∈𝔄:=by
  constructor <;> norm_num
 have o:ⅈ =ᶠ[𝓝 (2+2*I)] g:=by
  have p:IsOpen {s:ℂ | 1<s.re}:=n2 ϣ ϫ
  filter_upwards[p.mem_nhds (Ã:(1:ℝ)<(2+2*I:ℂ).re)]
   with s a
  exact ad0 a b
 exact r.eqOn_of_preconnected_of_eventuallyEq l aht.isPreconnected n o a
lemma 𝔥 {s:ℂ} (a:0<s.re) {N:ℕ} (b:1 ≤ N):
  ‖s*∑' k,𝓦 s (k+N)‖ ≤ ‖s‖*((N:ℝ)^(-s.re)/s.re):=by
 have c:𝒮 (λ k:ℕ=>‖𝓦 s (k+N)‖):=by
  refine ŏ (λ _=>á _) (λ k=>𝔨 a.le  Â )
   ((Ϧ N).mpr (ἷ.mpr  Á ))
 rw[ä]
 gcongr
 refine (ϧ c).trans ?_
 refine c.tsum_le_of_sum_range_le (λ j=>?_)
 have d:∀ k∈ħ j,‖𝓦 s (k+N)‖ ≤ 
   (((k+N:ℕ):ℝ)^(-s.re)-(((k+1+N:ℕ):ℝ))^(-s.re))/s.re:=by
  intro k _
  refine (alp a  Â ).trans (ő ?_)
  push_cast; ring_nf
 refine (â d).trans ?_
 rw[ ←  ŋ]
 have:=ῃ (λ k=>(((k+N:ℕ):ℝ))^(-s.re)) j
 rw[this]
 simp only[Į]
 have:0 ≤ (((j+N:ℕ):ℝ))^(-s.re):=À
 gcongr
 exact Á
lemma 𝓷 {s:ℂ} (a:1/5 ≤ s.re) (b:1 ≤ s.im):
  ‖ⅈ s‖ ≤ 1+1/‖s-1‖+‖s‖*s.re⁻¹:=by
 have d:0<s.re:=Á
 rw[𝔫 ⟨Á,by linarith⟩ (N:=1) 𝒹]
 have c:=𝔥 d (N:=1) 𝒹
 simp only[Finset.sum_range_one,ά,Į,one_cpow,div_one,ἳ, Ὶ] at c ⊢
 rw[ń] at c
 have:=ĺ (1+1/(s-1)) (s*∑' k,𝓦 s (k+1))
 have:=Ē (1:ℂ) (1/(s-1))
 rw[𝒽,Ħ,𝒽] at this;exact Á
lemma 𝓨 {s:ℂ} (b:1/5 ≤ s.re) (c:s.re ≤ 6) (a:1 ≤ |s.im|):
  ‖ⅈ s‖ ≤ 2+5*(6+|s.im|):=by
 have e:∀ w:ℂ,1/5 ≤ w.re → w.re ≤ 6 → 1 ≤ w.im → ‖ⅈ w‖ ≤ 2+5*(6+w.im):=λ w f l g=>by
  have h:0<w.re:=Á
  have h1':=𝓷 f g
  have j:‖w‖ ≤ 6+w.im:=by have:=ύ w;rw[é h,é  Á ] at this;exact Á
  have k:1 ≤ ‖w-1‖:=by have:=Ę (w-1);simp at this;rw[é  Á ] at this;exact Á
  have:1/‖w-1‖ ≤ 1:=by rw[č  Á ];exact Á
  have:w.re⁻¹ ≤ 5:=by rw[inv_le_comm₀ h  Ã ];exact Á
  nlinarith[á w]
 rcases le_total 0 s.im with d|d
 · rw[ö d] at a ⊢;exact e s b c a
 · rw[𝓂 d] at a ⊢
   rw[← į,← riemannZeta_conj]
   simpa using e (Ø s) (by simpa using b) (by simpa using c) (by simpa using a)

lemma 𝔍 {s:ℂ} (a:1/5 ≤ s.re) (b:s.re ≤ 6) (c:1 ≤ |s.im|):‖ⅈ s‖ ≤ 40*s.im^2:=by
 have:=𝓨 a b c
 have:s.im^2=|s.im|^2:=(𝓀 _).symm
 nlinarith[ì (|s.im|-1)]
end bt.ZD
namespace bt.ZD
open Complex Finset Filter Topology
open scoped Real
lemma 𝖌 {x:ℝ} (a:0<x):
  1/(x+1) ≤ Ù (x+1)-Ù x∧Ù (x+1)-Ù x ≤ 1/x:=by
 have c:0<x+1:=Á
 rw[ ←  ŵ c.ne' a.ne']
 have b:0<(x+1)/x:=À
 constructor
 ·have:=Ţ b
  have e:1-((x+1)/x)⁻¹=1/(x+1):=Ç
  exact Á
 ·have:=ĩ b
  have e:(x+1)/x-1=1/x:=Ç
  exact Á
lemma 𝖋 {x:ℝ} (a:0<x):
  1/(x+1)^2 ≤ -(Ù (x+2)-2*Ù (x+1)+Ù x):=by
 have d:0<x+1:=Á
 have b:0<x+2:=Á
 have e:-(Ù (x+2)-2*Ù (x+1)+Ù x)=
   Ù ((x+1)^2/(x*(x+2))):=by
  rw[ŵ  À   À ,û a.ne' b.ne',Ā]
  exact È
 rw[e]
 have c:0<(x+1)^2/(x*(x+2)):=À
 have:=Ţ c
 have f:1-((x+1)^2/(x*(x+2)))⁻¹=1/(x+1)^2:=Ç
 exact Á
lemma 𝖊 {x:ℝ} (a:0<x):
  2/(x+3)^3 ≤ Ù (x+3)-3*Ù (x+2)+3*Ù (x+1)-Ù x∧
  Ù (x+3)-3*Ù (x+2)+3*Ù (x+1)-Ù x ≤ 2/x^3:=by
 have j:0<x+1:=Á
 have f:0<x+2:=Á
 have c:0<x+3:=Á
 set r:=(x+1)^3*(x+3)/(x*(x+2)^3) with b
 have d:0<r:=À
 have e:Ù (x+3)-3*Ù (x+2)+3*Ù (x+1)-Ù x=
   Ù r:=by
  rw[b,ŵ  À   À ,û  À 
   c.ne',û a.ne'  À ,Ā,Ā]
  exact È
 rw[e]
 have g:r-1=(2*x+3)/(x*(x+2)^3):=by rw[b];exact Ç
 have h:1-r⁻¹=(2*x+3)/((x+1)^3*(x+3)):=by rw[b];exact Ç
 constructor
 ·have:=Ţ d
  have:2/(x+3)^3 ≤ (2*x+3)/((x+1)^3*(x+3)):=by
   rw[ñ  À   À ]
   nlinarith[ì x,ġ a a,ġ (ġ a a) a]
  exact Á
 ·have:=ĩ d
  have:(2*x+3)/(x*(x+2)^3) ≤ 2/x^3:=by
   rw[ñ  À   À ]
   nlinarith[ì x,ġ a a,ġ (ġ a a) a]
  exact Á
def 𝓓 (c:ℝ) (n:ℕ):ℝ:=c*Ù n
lemma 𝖉 {c:ℝ} (a:0 ≤ c) {n:ℕ} (b:1 ≤ n):
  2*c/((n:ℝ)+3)^3 ≤ 𝔅 (𝓓 c) n∧𝔅 (𝓓 c) n ≤ 2*c/(n:ℝ)^3:=by
 have d:(0:ℝ)<n:=É b
 obtain ⟨f,g⟩:=𝖊 d
 have e:𝔅 (𝓓 c) n=c*(Ù ((n:ℝ)+3)-3*Ù ((n:ℝ)+2)+
   3*Ù ((n:ℝ)+1)-Ù n):=by
  simp only[𝔅,𝔙,𝓗,𝓓]; push_cast; ring_nf
 rw[e]
 constructor
 ·have:=Û f a
  calc 2*c/((n:ℝ)+3)^3=c*(2/((n:ℝ)+3)^3):=by ring
   _ ≤ _:=this
 ·have:=Û g a
  calc _ ≤ c*(2/(n:ℝ)^3):=this
   _=_:=Ä
lemma ap2 {c:ℝ} (a:0 ≤ c) {n:ℕ} (b:1 ≤ n):
  c/((n:ℝ)+1)^2 ≤ 𝓗 (λ m=>-𝓓 c m) (n+1)-𝓗 (λ m=>-𝓓 c m) n:=by
 have d:(0:ℝ)<n:=É b
 have h:=𝖋 d
 have e:𝓗 (λ m=>-𝓓 c m) (n+1)-𝓗 (λ m=>-𝓓 c m) n=
   c*(-(Ù ((n:ℝ)+2)-2*Ù ((n:ℝ)+1)+Ù n)):=by
  simp only[𝓗,𝓓]; push_cast; ring_nf
 rw[e]
 have:=Û h a
 calc c/((n:ℝ)+1)^2=c*(1/((n:ℝ)+1)^2):=by ring
  _ ≤ _:=this
lemma 𝔜 {c:ℝ} (a:0 ≤ c) {n:ℕ} (b:1 ≤ n):
  c/((n:ℝ)+1) ≤ 𝓗 (𝓓 c) n∧𝓗 (𝓓 c) n ≤ c/n:=by
 have d:(0:ℝ)<n:=É b
 obtain ⟨f,g⟩:=𝖌 d
 have e:𝓗 (𝓓 c) n=c*(Ù ((n:ℝ)+1)-Ù n):=by
  simp only[𝓗,𝓓];exact È
 rw[e]
 constructor
 ·have:=Û f a
  calc c/((n:ℝ)+1)=c*(1/((n:ℝ)+1)):=by ring
   _ ≤ _:=this
 ·have:=Û g a
  calc _ ≤ c*(1/(n:ℝ)):=this
   _=_:=Ä
lemma alq {c:ℝ} (b:0 ≤ c) {n:ℕ} (a:1 ≤ n):
  𝓗 (𝓓 c) (n+1) ≤ 𝓗 (𝓓 c) n:=by
 have f:(0:ℝ)<n:=É a
 have e:∀ m:ℕ,1 ≤ m → 𝓗 (𝓓 c) m=c*Ù (((m:ℝ)+1)/m):=by
  intro m g
  have d:(0:ℝ)< m:=É g
  simp only[𝓗,𝓓]; push_cast
  rw[ŵ  À  d.ne']; ring
 rw[e n a,e (n+1)  Â ]
 apply Û _ b
 apply õ  À 
 push_cast
 rw[ñ  À  f]
 exact Å
lemma 𝔊 {τ:ℝ} (a:4 ≤ τ):
  0<τ^5/(2*π)∧τ^5/(2*π) ≤ τ^5∧τ^5/8 ≤ τ^5/(2*π)∧
   (16:ℝ) ≤ τ^2∧(1024:ℝ) ≤ τ^5:=by
 have c:3<π:=ἀ
 have d:π<4:=ἂ
 have b:0<τ:=Á
 have e:(1024:ℝ) ≤ τ^5:=by
  have:=à  Ã  a 5; norm_num at this;exact Á
 refine ⟨À, ?_, ?_,Å,e⟩
 ·rw[ç  À ]; nlinarith[ą b 5]
 ·rw[ñ  Ã   À ]; nlinarith[ą b 5]
lemma a34 {τ c:ℝ} {P m:ℕ} (a:m<2*P) (d:0<τ) (b:(P:ℝ) ≤ τ^2):
  ‖∑ n∈Icc P m,𝓕 (𝓓 c n)‖^2 ≤ 2000*P*τ^2:=by
 have g:((Icc P m).card:ℝ) ≤ P:=by
  rw[ű]; exact_mod_cast (Â:m+1-P ≤ P)
 have e:=(𝔲 (Icc P m) (𝓓 c)).trans g
 have f:(0:ℝ) ≤ P:=À
 have h:‖∑ n∈Icc P m,𝓕 (𝓓 c n)‖^2 ≤ (P:ℝ)*(P:ℝ):=by
  rw[sq]; exact å e e (á _) f
 have j:(P:ℝ)*(P:ℝ) ≤ (P:ℝ)*τ^2:=Û b f
 have k:(P:ℝ)*τ^2 ≤ 2000*P*τ^2:=by
  have:0 ≤ (P:ℝ)*τ^2:=À
  exact Á
 exact Á
lemma a0c {τ c:ℝ} (g:4 ≤ τ) (d:c=τ^5/(2*π)) {P m:ℕ} (k:1 ≤ P)
  (f:P ≤ m) (o:m<2*P) (l:τ^2<P) (j:(P:ℝ) ≤ τ^3):
  ‖∑ n∈Icc P m,𝓕 (𝓓 c n)‖^2 ≤ 2000*P*τ^2:=by
 obtain ⟨r,s,-,-,Z⟩:=𝔊 g
 rw[ ←  d] at r s
 have γ:0<τ:=Á
 have G:(1:ℝ) ≤ P:=É k
 have H:(0:ℝ)<P:=Á
 set ν:ℝ:=(c/(4*(P:ℝ)^3))^((4:ℕ)⁻¹:ℝ) with Y
 have E:0<c/(4*(P:ℝ)^3):=À
 have q:0<ν:=Ų E _
 have p:ν^4=c/(4*(P:ℝ)^3):=ϻ E.le  Ã 
 have J:τ^6 ≤ (P:ℝ)^3:=by
  have:=à  À  l.le 3
  calc τ^6=(τ^2)^3:=by ring
   _ ≤ _:=this
 have K:τ^5 ≤ τ^6:=Ÿ  Á   Ã 
 have L:ν^4 ≤ 1/4:=by
  rw[p,ñ  À   Ã ];exact Á
 have t:ν^2 ≤ 1/2:=by
  have e:ν^4=(ν^2)^2:=Ä
  nlinarith[ì (ν^2)]
 have M:64 ≤ c:=by
  have N:π<4:=ἂ
  rw[d,ë  À ];exact Å
 have O:2/ν ≤ P:=by
  have u:(2/ν)^4 ≤ (P:ℝ)^4:=by
   rw[Ľ,p,ç  À ]
   have e:(P:ℝ)^4*(c/(4*(P:ℝ)^3))=P*c/4:=by field_simp
   rw[e]
   have:(64:ℝ) ≤ P*c:=Å
   exact Á
  exact (ŧ  À  H.le  Ã ).mp u
 have Q:∀ n,P ≤ n → n+3 ≤ m → ν^4 ≤ 𝔅 (𝓓 c) n∧𝔅 (𝓓 c) n ≤ 8*ν^4:=by
  intro n α β
  obtain ⟨a,b⟩:=𝖉 r.le (Â:1 ≤ n)
  have R:(P:ℝ) ≤ n:=É α
  have S:(0:ℝ)<n:=Á
  have v:(n:ℝ)+3 ≤ 2*P:=by
   have:n+3 ≤ 2*P:=Â
   exact É this
  rw[p]
  constructor
  ·refine Ğ ?_ a
   rw[ñ  À   À ]
   have h:=à  À  v 3
   have h':=Û h r.le
   have e:c*(2*(P:ℝ))^3=2*c*(4*(P:ℝ)^3):=Ä
   exact Á
  ·refine b.trans ?_
   have:=à  À  R 3
   rw[ç  À ]
   have e:8*(c/(4*(P:ℝ)^3))*(n:ℝ)^3=2*c*((n:ℝ)^3/(P:ℝ)^3):=by
    exact Ç
   rw[e]
   have:1 ≤ (n:ℝ)^3/(P:ℝ)^3:=by rw[ë  À ];exact Á
   exact Å
 have T:=agg (𝓓 c) f q t  Ã  O Q
 have w:((m-P+1:ℕ):ℝ) ≤ P:=by exact_mod_cast (Â:m-P+1 ≤ P)
 have x:(0:ℝ) ≤ ((m-P+1:ℕ):ℝ):=À
 have y:(P:ℝ)*ν ≤ τ^2:=by
  have z:((P:ℝ)*ν)^4 ≤ (τ^2)^4:=by
   rw[Ĉ,p]
   have e:(P:ℝ)^4*(c/(4*(P:ℝ)^3))=P*c/4:=by field_simp
   rw[e,ç  Ã ]
   have:(P:ℝ)*c ≤ τ^3*τ^5:=å j s r.le  À 
   have F:(τ^2)^4=τ^3*τ^5:=Ä
   have:0 ≤ τ^3*τ^5:=À
   exact Á
  exact (ŧ  À   À   Ã ).mp z
 have A:1/ν^2 ≤ 6*τ^2:=by
  have z:(1/ν^2)^2 ≤ (6*τ^2)^2:=by
   have e:(1/ν^2)^2=4*(P:ℝ)^3/c:=by
    rw[Ľ,Ϫ, ←  Ū,p]; field_simp
   rw[e,ç r]
   have U:(P:ℝ)^3 ≤ τ^9:=by
    have:=à  À  j 3
    calc (P:ℝ)^3 ≤ (τ^3)^3:=this
     _=τ^9:=Ä
   have B:τ^5/8 ≤ c:=(𝔊 g).2.2.1.trans (ő d.symm)
   have h:=Û B (À:(0:ℝ) ≤ 36*τ^4)
   have F:(6*τ^2)^2=36*τ^4:=Ä
   have δ:36*τ^4*(τ^5/8)=9/2*τ^9:=Ä
   rw[F]
   exact Á
  exact (ŧ  À   À   Ã ).mp z
 have V:0 ≤ 1/ν^2:=À
 have ε:22*((m-P+1:ℕ):ℝ)/ν^2=22*((m-P+1:ℕ):ℝ)*(1/ν^2):=by
  ring
 have ζ:22*8*((m-P+1:ℕ):ℝ)^2*ν ≤ 176*P*τ^2:=by
  have D:((m-P+1:ℕ):ℝ)^2 ≤ (P:ℝ)*P:=by
   rw[sq]; exact å w w x  À 
  have h1':((m-P+1:ℕ):ℝ)^2*ν ≤ (P:ℝ)*P*ν:=
   ß D q.le
  have h2':(P:ℝ)*P*ν ≤ P*τ^2:=by
   rw[Ļ]; exact Û y  À 
  have e:22*8*((m-P+1:ℕ):ℝ)^2*ν=176*(((m-P+1:ℕ):ℝ)^2*ν):=by
   ring
  rw[e];exact Á
 have η:22*((m-P+1:ℕ):ℝ)*(1/ν^2) ≤ 132*P*τ^2:=by
  have:((m-P+1:ℕ):ℝ)*(1/ν^2) ≤ P*(6*τ^2):=
   å w A V  À 
  have e:22*((m-P+1:ℕ):ℝ)*(1/ν^2)=22*(((m-P+1:ℕ):ℝ)*(1/ν^2)):=by
   ring
  rw[e];exact Á
 have W:0 ≤ (P:ℝ)*τ^2:=À
 exact Á
lemma 𝖈 {τ c:ℝ} (d:4 ≤ τ) (f:c=τ^5/(2*π)) {P m:ℕ} (b:1 ≤ P)
  (a:P+1 ≤ m) (h:m<2*P) (g:τ^3<P) (j:(P:ℝ) ≤ τ^5):
  ‖∑ n∈Icc P m,𝓕 (𝓓 c n)‖^2 ≤ 2000*P*τ^2:=by
 obtain ⟨o,r,w,H,-⟩:=𝔊 d
 rw[ ←  f] at o r w
 have p:0<τ:=Á
 have y:(1:ℝ) ≤ P:=É b
 have K:(0:ℝ)<P:=Á
 set l:ℝ:=c/(4*(P:ℝ)^2) with x
 have q:0<l:=À
 have h2':∀ n,P ≤ n → n+2 ≤ m → l ≤ 𝓗 (λ k=>-𝓓 c k) (n+1)-
   𝓗 (λ k=>-𝓓 c k) n:=by
  intro n U J
  refine Ğ ?_ (ap2 o.le (Â:1 ≤ n))
  have z:(n:ℝ)+1 ≤ 2*P:=by
   have:n+1 ≤ 2*P:=Â
   exact É this
  rw[x,ñ  À   À ]
  have:=à  À  z 2
  exact Å
 have s:=afg (λ k=>-𝓓 c k) a q h2'
 have L:𝓗 (λ k=>-𝓓 c k) (m-1)-𝓗 (λ k=>-𝓓 c k) P ≤ c/P:=by
  have M:=(𝔜 o.le (Â:1 ≤ m-1)).1
  have N:=(𝔜 o.le b).2
  have A:𝓗 (λ k=>-𝓓 c k) (m-1)=-𝓗 (𝓓 c) (m-1):=by simp only[𝓗]; ring
  have B:𝓗 (λ k=>-𝓓 c k) P=-𝓗 (𝓓 c) P:=by simp only[𝓗]; ring
  rw[A,B]
  have:0 ≤ c/(((m-1:ℕ):ℝ)+1):=À
  exact Á
 have t:‖∑ n∈Icc P m,𝓕 (𝓓 c n)‖ ≤ (c/P+2)*(6+4/Ü l):=by
  have e:∑ n∈Icc P m,𝓕 (𝓓 c n)=Ø (∑ n∈Icc P m,𝓕 (-𝓓 c n)):=by
   rw[Œ]
   exact Þ rfl (λ n _=>by rw[𝔉,Complex.conj_conj])
  rw[e,į]
  refine s.trans ?_
  have:0 ≤ 6+4/Ü l:=À
  exact ß  Á  this
 have D:(c/P+2)^2 ≤ 2*(c/P)^2+8:=by nlinarith[ì (c/P-2)]
 have O:(4/Ü l)^2=16/l:=by
  rw[Ľ,Ϟ q.le];exact Ã
 have E:(6+4/Ü l)^2 ≤ 72+2*(16/l):=by
  nlinarith[ì (6-4/Ü l)]
 have u:16/l=64*(P:ℝ)^2/c:=by rw[x];exact Ç
 have Q:(c/P)^2 ≤ P*τ^2:=by
  rw[Ľ,ç  À ]
  have F:τ^9 ≤ (P:ℝ)^3:=by
   have:=à  À  g.le 3
   calc τ^9=(τ^3)^3:=by ring
    _ ≤ _:=this
  have:c^2 ≤ τ^10:=by
   have:=à o.le r 2
   calc c^2 ≤ (τ^5)^2:=this
    _=τ^10:=Ä
  have e:(P:ℝ)*τ^2*(P:ℝ)^2=(P:ℝ)^3*τ^2:=Ä
  rw[e]
  nlinarith[ą p 9,ą p 2,ą p 10]
 have R:c ≤ P*τ^2:=by
  have:τ^3*τ^2 ≤ P*τ^2:=by gcongr
  nlinarith[ą p 5]
 have S:(P:ℝ)^2/c ≤ P*τ^2:=by
  rw[ç o]
  have:(P:ℝ) ≤ τ^2*c:=by
   have:τ^5 ≤ τ^2*(τ^5/8):=by nlinarith[ą p 5]
   exact Å
  exact Å
 have v:‖∑ n∈Icc P m,𝓕 (𝓓 c n)‖^2 ≤ 
   (2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c)):=by
  have G:0 ≤ ‖∑ n∈Icc P m,𝓕 (𝓓 c n)‖:=á _
  calc ‖∑ n∈Icc P m,𝓕 (𝓓 c n)‖^2 ≤ ((c/P+2)*(6+4/Ü l))^2:=
        à G t 2
   _=(c/P+2)^2*(6+4/Ü l)^2:=Ä
   _ ≤ (2*(c/P)^2+8)*(72+2*(16/l)):=
       å D E  À   À 
   _=_:=by rw[u]
 have e:(2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c))=
   144*(c/P)^2+256*c+576+1024*((P:ℝ)^2/c):=by
  exact Ç
 rw[e] at v
 have T:(1:ℝ) ≤ P*τ^2:=Å
 exact Á
lemma a0e {τ c:ℝ} (g:4 ≤ τ) (f:c=τ^5/(2*π)) {P m:ℕ} (h:1 ≤ P)
  (d:P ≤ m) (k:m<2*P) (l:τ^5<P) (j:(P:ℝ) ≤ 2*τ^10):
  ‖∑ n∈Icc P m,𝓕 (𝓓 c n)‖^2 ≤ 2000*P*τ^2:=by
 obtain ⟨q,w,o,J,-⟩:=𝔊 g
 rw[ ←  f] at q w o
 have z:3<π:=ἀ
 have r:0<τ:=Á
 have A:(1:ℝ) ≤ P:=É h
 have x:(0:ℝ)<P:=Á
 set δ:ℝ:=c/(2*P) with p
 have s:0<δ:=À
 have B:δ ≤ 1/2:=by
  rw[p,ñ  À   Ã ];exact Å
 have t:(3/2)*c ≤ P:=by
  have:(3/2)*c ≤ τ^5:=by
   rw[f]
   have e:(3/2:ℝ)*(τ^5/(2*π))=τ^5*(3/(4*π)):=Ä
   rw[e]
   have:3/(4*π) ≤ 1:=by rw[č  À ];exact Á
   nlinarith[ą r 5]
  exact Á
 have D:∀ n,P ≤ n → n< m → ((0:ℤ):ℝ)+δ ≤ 𝓓 c (n+1)-𝓓 c n∧
   𝓓 c (n+1)-𝓓 c n ≤ ((0:ℤ):ℝ)+1-δ:=by
  intro n y K
  obtain ⟨a,b⟩:=𝔜 q.le (Â:1 ≤ n)
  simp only[𝓗] at a b
  have E:(P:ℝ) ≤ n:=É y
  have F:(n:ℝ)+1 ≤ 2*P:=by
   have:n+1 ≤ 2*P:=Â
   exact É this
  simp only[Int.cast_zero,Į]
  constructor
  ·refine Ğ ?_ a
   rw[p,ñ  À   À ];exact Å
  ·refine b.trans ?_
   have L:c/n ≤ c/P:=Ĺ q.le x E
   have M:c/P+δ ≤ 1:=by
    rw[p]
    have e:c/P+c/(2*P)=(3/2)*c/P:=Ç
    rw[e,č x]; exact t
   exact Á
 have u:=ady (𝓓 c) d s B 0 D (by
  intro n y F
  have:=alq q.le (Â:1 ≤ n)
  simpa [𝓗] using this)
 have v:‖∑ n∈Icc P m,𝓕 (𝓓 c n)‖ ≤ 4*P/c:=by
  refine u.trans (ő ?_)
  rw[p];exact Ç
 have G:τ^10/64 ≤ c^2:=by
  have:=à  À  o 2
  calc τ^10/64=(τ^5/8)^2:=by ring
   _ ≤ _:=this
 have H:0 ≤ ‖∑ n∈Icc P m,𝓕 (𝓓 c n)‖:=á _
 calc ‖∑ n∈Icc P m,𝓕 (𝓓 c n)‖^2 ≤ (4*P/c)^2:=à H v 2
  _=16*P*P/c^2:=Ä
  _ ≤ _:=by
      rw[ç  À ]
      have:16*(P:ℝ) ≤ 2000*c^2*τ^2:=by
       nlinarith[ą r 10,ą r 12]
      exact Å
lemma 𝔪 {τ:ℝ} (b:4 ≤ τ) {P m:ℕ} (c:1 ≤ P) (a:P ≤ m) (d:m<2*P)
  (e:(P:ℝ) ≤ 2*τ^10):
  ‖∑ n∈Icc P m,𝓕 (𝓓 (τ^5/(2*π)) n)‖^2 ≤ 2000*P*τ^2:=by
 have j:0<τ:=Á
 by_cases hmP:m=P
 ·have f:‖∑ n∈Icc P m,𝓕 (𝓓 (τ^5/(2*π)) n)‖=1:=by
   rw[hmP,Finset.Icc_self,K,𝔎]
  rw[f]
  have k:(1:ℝ) ≤ P:=É c
  have:(16:ℝ) ≤ τ^2:=(𝔊 b).2.2.2.1
  exact Å
 rcases ğ (P:ℝ) (τ^2) with f | f
 ·exact a34 d j f
 rcases ğ (P:ℝ) (τ^3) with g | g
 ·exact a0c b rfl c a d f g
 rcases ğ (P:ℝ) (τ^5) with h | h
 ·exact 𝖈 b rfl c  Â  d g h
 ·exact a0e b rfl c a d h e
lemma ai0 (a:ℕ → ℝ) (w:ℕ → ℂ) (P:ℕ) (J:ℕ):
  ∑ j∈ħ (J+1),(a (P+j):ℂ)*w (P+j)=
   (a (P+J):ℂ)*∑ i∈ħ (J+1),w (P+i)+
    ∑ j∈ħ J,((a (P+j)-a (P+j+1):ℝ):ℂ)*∑ i∈ħ (j+1),w (P+i):=by
 induction J with
 | zero=>simp
 | succ J ih=>
  rw[Ŕ,ih,Ŕ (λ j=>((a (P+j)-a (P+j+1):ℝ):ℂ)*_),
   Ŕ (λ i=>w (P+i)) (J+1)]
  rw[(Ä:P+(J+1)=P+J+1)]
  push_cast
  ring
lemma 𝕟 (a:ℕ → ℝ) (w:ℕ → ℂ) {P Q:ℕ} (d:P ≤ Q)
  (b:∀ n,P ≤ n → n ≤ Q → 0 ≤ a n) (e:∀ n,P ≤ n → n<Q → a (n+1) ≤ a n)
  {K:ℝ} (c:∀ m,P ≤ m → m ≤ Q → ‖∑ n∈Icc P m,w n‖ ≤ K):
  ‖∑ n∈Icc P Q,(a n:ℂ)*w n‖ ≤ a P*K:=by
 obtain ⟨J,rfl⟩:∃ J,Q=P+J:=⟨Q-P,Â⟩
 have g:∀ (f:ℕ → ℂ) (j:ℕ),∑ n∈Icc P (P+j),f n=∑ i∈ħ (j+1),f (P+i):=by
  intro f j
  rw[ ←  Ŭ,ϒ]
  rw[(Â:P+j+1-P=j+1)]
 have p:0 ≤ K:=(á _).trans (c P 𝒹  Â )
 rw[g,ai0]
 refine (Ē _ _).trans ?_
 have hW':∀ j,j ≤ J → ‖∑ i∈ħ (j+1),w (P+i)‖ ≤ K:=by
  intro j h
  have:=c (P+j)  Â   Â 
  rwa[g] at this
 have q:‖(a (P+J):ℂ)*∑ i∈ħ (J+1),w (P+i)‖ ≤ a (P+J)*K:=by
  rw[ä,ĉ,î,ö (b _  Â  𝒹)]
  exact Û (hW' J 𝒹) (b _  Â  𝒹)
 have l:‖∑ j∈ħ J,((a (P+j)-a (P+j+1):ℝ):ℂ)*∑ i∈ħ (j+1),w (P+i)‖
    ≤  ∑ j∈ħ J,(a (P+j)-a (P+j+1))*K:=by
  refine (Ą _ _).trans (â (λ j h=>?_))
  have h:=Ď.mp h
  have k:0 ≤ a (P+j)-a (P+j+1):=by
   have:=e (P+j)  Â   Â ;exact Á
  rw[ä,ĉ,î,ö k]
  exact Û (hW' j h.le) k
 have o:∑ j∈ħ J,(a (P+j)-a (P+j+1))*K=(a P-a (P+J))*K:=by
  rw[ ←  ſ]
  have:=ῃ (λ j=>a (P+j)) J
  simp only[Τ] at this
  rw [show ∑ j∈ħ J,(a (P+j)-a (P+j+1))=
      ∑ j∈ħ J,(a (P+j)-a (P+(j+1))) by rfl,this]
 rw[o] at l
 have:a (P+J)*K+(a P-a (P+J))*K=a P*K:=Ä
 exact Á
lemma 𝕩 {n:ℕ} (a:1 ≤ n) (t:ℝ):
  1/(n:ℂ)^((1/2:ℂ)+t *I)=
   ((1/Ü n:ℝ):ℂ)*𝓕 (-𝓓 (t/(2*π)) n):=by
 have c:(0:ℝ)<n:=É a
 have b:(n:ℂ)≠0:=É c.ne'
 rw[ž _ _ b]
 have d:(n:ℂ)^(1/2:ℂ)=((Ü n:ℝ):ℂ):=by
  rw[ų,ἔ c.le]; push_cast; ring_nf
 have e:(n:ℂ)^((t:ℂ)*I)=ü (((t *Ù n:ℝ):ℂ)*I):=by
  rw[Ϭ b,show (n:ℂ)=((n:ℝ):ℂ) by push_cast; rfl,
    ←  ϭ c.le]
  congr 1;exact È
 rw[d,e]
 unfold 𝓕 𝓓
 have g:(Ü n:ℂ)≠0:=by
  exact_mod_cast (Ť.mpr c).ne'
 have f:(((2*π*-(t/(2*π)*Ù n):ℝ):ℂ)*I)=
   -(((t *Ù n:ℝ):ℂ)*I):=by
  push_cast; field_simp
 rw[f,Complex.exp_neg]
 push_cast
 field_simp
lemma 𝕴 (N j:ℕ):
  ∀ n∈(Icc 1 N).filter (λ n=>æ 2 n=j),2^j ≤ n∧n<2^(j+1):=by
 intro n a
 simp only[Ý,ã] at a
 obtain ⟨⟨b,_⟩,h2⟩:=a
 constructor
 ·rw[ ←  h2]; exact ϙ 2  Â 
 ·rw[ ←  h2]; exact Nat.lt_pow_succ_log_self  Ã  n
lemma ach {τ:ℝ} (d:4 ≤ τ) {N:ℕ} (f:(N:ℝ) ≤ 2*τ^10):
  ‖∑ n∈Icc 1 N,1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)‖ ≤ 
   45*τ*(æ 2 N+1):=by
 set c:=τ^5/(2*π) with S
 have z:0<τ:=Á
 rw[ ←  Ŋ (g:=λ n=>æ 2 n) (t:=ħ (æ 2 N+1))
  (by
   intro n l
   simp only[ã] at l
   exact Ď.mpr (Ϸ (Μ l.2)))]
 refine (Ą _ _).trans ?_
 have A:∀ j,‖∑ n∈(Icc 1 N).filter (λ n=>æ 2 n=j),
   1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)‖ ≤ 45*τ:=by
  intro j
  set G:=(Icc 1 N).filter (λ n=>æ 2 n=j) with y
  rcases G.eq_empty_or_nonempty with L | te
  ·rw[L,ϖ,Χ];exact À
  have B:∀ a∈G,∀ b∈G,∀ m,a ≤ m → m ≤ b → m∈G:=by
   intro a M b O m v w
   simp only[y,Ý,ã] at M O ⊢
   refine ⟨⟨Â,by omega⟩, ?_⟩
   have:=Μ (b:=2) v
   have:=Μ (b:=2) w
   omega
  rw[𝕺 G te B]
  set p:=G.min' te
  set q:=G.max' te
  have Q:=𝕴 N j p (G.min'_mem te)
  have R:=𝕴 N j q (G.max'_mem te)
  have o:p ≤ q:=G.min'_le _ (G.max'_mem te)
  have h:=G.min'_mem te
  have r:=G.max'_mem te
  simp only[y,Ý,ã] at h r
  have k:1 ≤ p:=h.1.1
  have D:q<2*p:=by
   have:2^(j+1)=2*2^j:=Ä
   omega
  have s:(p:ℝ) ≤ 2*τ^10:=by
   have:(p:ℝ) ≤ N:=É h.1.2
   exact Á
  have E:∀ n∈Icc p q,1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)=
    ((1/Ü n:ℝ):ℂ)*𝓕 (-𝓓 c n):=by
   intro n l
   rw[ã] at l
   exact 𝕩  Â  _
  rw[Þ rfl E]
  have u:∀ m,p ≤ m → m ≤ q → ‖∑ n∈Icc p m,𝓕 (-𝓓 c n)‖ ≤ 
    Ü (2000*p*τ^2):=by
   intro m x P
   have e:∑ n∈Icc p m,𝓕 (-𝓓 c n)=Ø (∑ n∈Icc p m,𝓕 (𝓓 c n)):=by
    rw[Œ]; exact Þ rfl (λ n _=>𝔉 _)
   rw[e,į]
   apply Ἱ
   exact 𝔪 d k x  Â  s
  have:=𝕟 (λ n=>1/Ü n) (λ n=>𝓕 (-𝓓 c n)) o
   (λ n _ _=>À)
   (λ n l _=>by
    have F:(0:ℝ)<Ü n:=Ť.mpr (by exact_mod_cast (Â:0<n))
    apply Ϥ F
    exact ĵ (by push_cast; linarith))
   u
  refine this.trans ?_
  have H:(0:ℝ)<p:=É k
  have J:0<Ü p:=Ť.mpr H
  rw[ἃ  À ,ἃ  Ã ,ķ z.le]
  have K:Ü 2000 ≤ 45:=by
   calc Ü 2000 ≤ Ü (45^2):=ĵ  Ã 
    _=45:=ķ  Ã 
  calc 1/Ü p*(Ü 2000*Ü p*τ)=Ü 2000*τ:=by
        field_simp
   _ ≤ 45*τ:=by gcongr
 calc ∑ j∈ħ (æ 2 N+1),‖∑ n∈(Icc 1 N).filter (λ n=>æ 2 n=j),
       1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)‖
    ≤  ∑ j∈ħ (æ 2 N+1),45*τ:=â (λ j _=>A j)
  _=_:=by rw[ð,ľ,ø];exact È
lemma ade {t:ℝ} (a:1024 ≤ t):
  ‖ⅈ ((1/2:ℂ)+t *I)‖ ≤ 
   45*t^((5:ℕ)⁻¹:ℝ)*(æ 2 ⌈t^2⌉₊+1)+6:=by
 have c:0<t:=Á
 set τ:ℝ:=t^((5:ℕ)⁻¹:ℝ) with D
 have b:τ^5=t:=ϻ c.le  Ã 
 have u:0<τ:=Ų c _
 have h:4 ≤ τ:=by
  have:(4:ℝ)^5 ≤ τ^5:=by rw[b]; norm_num;exact Á
  exact (ŧ  Ã  u.le  Ã ).mp this
 set N:ℕ:=⌈t^2⌉₊ with E
 have j:t^2 ≤ N:=ĳ _
 have v:(N:ℝ)<t^2+1:=Ō  À 
 have w:(1:ℝ) ≤ t^2:=Å
 have g:0<N:=by
  have:(0:ℝ)<N:=Á
  exact É this
 have l:(0:ℝ)<N:=É g
 set s:ℂ:=(1/2:ℂ)+t *I with d
 have o:s.re=1/2:=by simp[d]
 have p:s.im=t:=by simp[d]
 have q:s∈𝔄:=⟨by rw[o]; norm_num,by rw[p]; linarith⟩
 rw[𝔫 q g]
 have f:∑ k∈ħ N,1/((k:ℂ)+1)^s=∑ n∈Icc 1 N,1/(n:ℂ)^s:=by
  rw[ ←  Ŭ,ϒ,(Â:N+1-1=N)]
  refine Þ rfl (λ k _=>?_)
  push_cast; ring_nf
 have F:‖∑ k∈ħ N,1/((k:ℂ)+1)^s‖ ≤ 45*τ*(æ 2 N+1):=by
  rw[f]
  have hs':s=(1/2:ℂ)+((τ^5:ℝ):ℂ)*I:=by rw[d,b]
  rw[hs']
  apply ach h
  have:(2:ℝ)*τ^10=2*t^2:=by rw[ ←  b]; ring
  rw[this];exact Á
 have x:Ü N ≤ 2*t:=by
  have:Ü N ≤ Ü ((2*t)^2):=ĵ  Å 
  rwa[ķ  Á ] at this
 have r:t ≤ Ü N:=by
  have:Ü (t^2) ≤ Ü N:=ĵ j
  rwa[ķ c.le] at this
 have G:‖(N:ℂ)^(1-s)/(s-1)‖ ≤ 2:=by
  rw[Ħ,𝓌 g]
  have y:(1-s).re=1/2:=by simp[d];exact Ã
  rw[y, ←  ų]
  have H:t ≤ ‖s-1‖:=by
   have:=Ę (s-1)
   have e:(s-1).im=t:=by simp[d]
   rw[e,é c] at this; exact this
  rw[ç  Á ]
  exact Á
 have z:‖s*∑' k,𝓦 s (k+N)‖ ≤ 4:=by
  refine (𝔥 (by rw[o]; norm_num) g).trans ?_
  rw[o]
  have A:‖s‖ ≤ 2*t:=by
   rw[d]
   refine (Ē _ _).trans ?_
   rw[ä,Ὄ,ó,ĉ,î,
    é c]
   have:‖(1/2:ℂ)‖=1/2:=Ã
   rw[this];exact Á
  have B:(N:ℝ)^(-(1/2:ℝ)) ≤ 1/t:=by
   rw[Ο l.le, ←  ų, ←  ń]
   exact Ϥ c r
  calc ‖s‖*((N:ℝ)^(-(1/2:ℝ))/(1/2)) ≤ (2*t)*((1/t)/(1/2)):=by
        gcongr
   _=4:=Ç
 calc ‖∑ k∈ħ N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
       s*∑' k,𝓦 s (k+N)‖
    ≤  ‖∑ k∈ħ N,1/((k:ℂ)+1)^s‖+‖(N:ℂ)^(1-s)/(s-1)‖+
       ‖s*∑' k,𝓦 s (k+N)‖:=by
       refine (ĺ _ _).trans ?_
       gcongr
       exact Ē _ _
  _ ≤ 45*τ*(æ 2 N+1)+2+4:=by gcongr
  _=_:=Ä
lemma agn {t:ℝ} (a:1024 ≤ t):
  ‖ⅈ ((1/2:ℂ)+t *I)‖ ≤ 200*t^((5:ℕ)⁻¹:ℝ)*Ù t:=by
 have d:0<t:=Á
 have h:=ade a
 set N:ℕ:=⌈t^2⌉₊ with p
 have f:(N:ℝ)<t^2+1:=Ō  À 
 have c:0<N:=by
  have:(0:ℝ)<N:=Ń  À  (ĳ (t^2))
  exact É this
 have g:(2:ℝ)/3<Ù 2:=by
  have:=ś;exact Á
 have j:6 ≤ Ù t:=by
  have q:Ú 6 ≤ 1024:=by
   have:=Ϲ
   have e:Ú 6=Ú 1^6:=by rw[ ←  Ī];exact Ã
   rw[e]
   calc Ú 1^6 ≤ (2.7182818286:ℝ)^6:=by gcongr
    _ ≤ 1024:=Ã
  rw[ϸ d];exact Á
 have k:(æ 2 N:ℝ)*Ù 2 ≤ Ù 2+2*Ù t:=by
  have l:2^æ 2 N ≤ N:=ϙ 2 c.ne'
  have n:((2:ℝ)^æ 2 N) ≤ N:=É l
  have:=õ  À  n
  rw[Ā] at this
  have b:(N:ℝ) ≤ 2*t^2:=Å
  have:=this.trans (õ (by exact_mod_cast c) b)
  rw[û  Ã   À ,Ā] at this
  push_cast at this;exact Á
 have o:(æ 2 N:ℝ)+1 ≤ 4*Ù t:=by
  have r:(0:ℝ) ≤ æ 2 N:=À
  have:(æ 2 N:ℝ) ≤ 1+3*Ù t:=by
   by_contra hc
   push Not at hc
   have:(1+3*Ù t)*Ù 2<(æ 2 N:ℝ)*Ù 2:=
    mul_lt_mul_of_pos_right hc  Á 
   exact Å
  exact Á
 have s:1 ≤ t^((5:ℕ)⁻¹:ℝ):=Ł  Á   Ã 
 calc ‖ⅈ ((1/2:ℂ)+t *I)‖
    ≤  45*t^((5:ℕ)⁻¹:ℝ)*(æ 2 N+1)+6:=h
  _ ≤ 45*t^((5:ℕ)⁻¹:ℝ)*(4*Ù t)+6:=by gcongr
  _ ≤ 200*t^((5:ℕ)⁻¹:ℝ)*Ù t:=Å
end bt.ZD
namespace bt.ZD
open Complex MeasureTheory Set Metric
open scoped Real
lemma aci {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α → ℝ}
  (_hf0:∀ x,0 ≤ f x) (_hg0:∀ x,0 ≤ g x) (b:𝒯 (λ x=>f x^2) μ)
  (c:𝒯 (λ x=>g x^2) μ) (a:𝒯 (λ x=>f x*g x) μ):
  ∫ x,f x*g x ∂μ ≤ Ü (∫ x,f x^2 ∂μ)*Ü (∫ x,g x^2 ∂μ):=by
 set A:=∫ x,f x^2 ∂μ
 set B:=∫ x,g x^2 ∂μ
 have s:0 ≤ A:=𝓐 (λ x=>ì _)
 have t:0 ≤ B:=𝓐 (λ x=>ì _)
 have d:∀ l:ℝ,0<l → ∫ x,f x*g x ∂μ ≤ (l*A+B/l)/2:=by
  intro l y
  have u:∫ x,f x*g x ∂μ ≤ ∫ x,(l*f x^2+g x^2/l)/2 ∂μ:=by
   apply 𝓎 a
   ·exact ((b.const_mul l).add (c.div_const l)).div_const 2
   ·intro x
    have:0 ≤ (l*f x-g x)^2/l:=À
    have e:(l*f x^2+g x^2/l)/2-f x*g x=(l*f x-g x)^2/l/2:=by
     exact Ç
    simp only
    exact Á
  have v:∫ x,(l*f x^2+g x^2/l)/2 ∂μ=(l*A+B/l)/2:=by
   rw[integral_div,𝓏 (b.const_mul l) (c.div_const l),ℳ,
    integral_div]
  exact Á
 rcases ὀ s with k | agb
 ·
  rw[ ←  k,Real.sqrt_zero,𝒿]
  refine Ώ (λ ε hε=>?_)
  have:=d (B/ε+1)  À 
  rw[ ←  k,𝒾,Į] at this
  have w:B/(B/ε+1)/2 ≤ ε:=by
   rw[div_div,ç  À ]
   have:B ≤ ε*((B/ε+1)*2):=by
    have:ε*((B/ε+1)*2)=2*B+2*ε:=by field_simp
    rw[this];exact Á
   exact this
  exact Á
 rcases ὀ t with n | a0i
 ·rw[ ←  n,Real.sqrt_zero,𝒾]
  refine Ώ (λ ε hε=>?_)
  have:=d (ε/(A+1))  À 
  rw[ ←  n,𝓅,Τ] at this
  have w:ε/(A+1)*A/2 ≤ ε:=by
   have:ε/(A+1)*A ≤ ε:=by
    rw[Ἃ,ç  À ];exact Å
   exact Á
  exact Á
 ·have hA':A=Ü A*Ü A:=(Ŵ s).symm
  have hB':B=Ü B*Ü B:=(Ŵ t).symm
  obtain ⟨h,o⟩:∃ x,x=Ü A:=⟨_,rfl⟩
  obtain ⟨j,p⟩:∃ x,x=Ü B:=⟨_,rfl⟩
  rw[ ←  o] at hA' ⊢
  rw[ ←  p] at hB' ⊢
  have q:0<h:=by rw[o]; exact Ť.mpr agb
  have r:0<j:=by rw[p]; exact Ť.mpr a0i
  have:=d (j/h)  À 
  have u:j/h*A=j*h:=by
   rw[Ἃ,ᾣ q.ne',hA']; ring
  have v:B/(j/h)=j*h:=by
   rw[ᾑ,ᾣ r.ne',hB']; ring
  rw[u,v] at this
  exact Á
lemma 𝔓 {x w:ℂ} {r:ℝ} (h:‖x-w‖ ≤ r):w.re-r ≤ x.re∧x.re ≤ w.re+r:=by
 have:=ώ (x-w)
 rw[Complex.sub_re] at this
 have:=𝒻.mp (this.trans h)
 constructor <;> linarith[this.1,this.2]
def 𝓛 (F:ℂ → ℂ) (σ:ℝ):ℝ:=∫ t:ℝ,‖F (σ+t *I)‖^2
lemma ahw (F:ℂ → ℂ) {a b δ M:ℝ} (d:a<b) (n:0<δ)
  (e:𝒢 ℂ F {s | a-δ<s.re∧s.re<b+δ})
  (c:∀ s:ℂ,a-δ<s.re → s.re<b+δ → ‖F s‖ ≤ M)
  (f:𝒯 (λ t:ℝ=>‖F (a+t *I)‖^2))
  (j:𝒯 (λ t:ℝ=>‖F (b+t *I)‖^2))
  {u:ℝ} (l:a ≤ u) (k:u ≤ b) (R:ℝ):
  ∫ t in Icc (-R) R,‖F (u+t *I)‖^2 ≤ 
   𝓛 F a^((b-u)/(b-a))*𝓛 F b^((u-a)/(b-a)):=by
 set D:Set ℂ:={s | a-δ<s.re∧s.re<b+δ} with hD
 have Y:IsOpen D:=
  (n2 ϣ ϫ).inter
   (n2 ϫ ϣ)
 have G:0 ≤ M:=(á _).trans (c a  Ì   Ì )
 set μ:Measure ℝ:=volume.restrict (Icc (-R) R) with hμ
 have :IsFiniteMeasure μ:=by rw[hμ]; exact isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
 have Z:𝒩 F D:=e.continuousOn
 have v:∀ z:ℂ,a-δ<z.re → z.re<b+δ → 𝒪 (λ t:ℝ=>F (z+t *I)):=by
  intro z E r
  have hc:𝒪 (λ t:ℝ=>z+(t:ℂ)*I):=Í
  refine Z.comp_continuous hc (λ t=>?_)
  show z+(t:ℂ)*I∈D
  simp only[hD,Ĭ,add_re,mul_re,ofReal_re,I_re,𝒾,ofReal_im,I_im, ó,Υ,Τ]
  exact ⟨E,r⟩
 set g:ℝ → ℂ:=λ t=>Ø (F (u+t *I)) with hg
 have p:𝒪 g:=by
  have:=v u  Ì   Ì 
  exact continuous_conj.comp this
 have q:∀ t,‖g t‖ ≤ M:=by
  intro t; simp only[hg,į]
  exact c _  Ì   Ì 
 set K:ℝ:=∫ t,‖F (u+t *I)‖^2 ∂μ with hK
 have W:0 ≤ K:=𝓐 (λ _=>ì _)
 set Φ:ℂ → ℂ:=λ z=>∫ t,F (z+t *I)*g t ∂μ with hΦ
 have α:Φ u=(K:ℂ):=by
  simp only[hΦ,hK,hg]
  rw[ ←  ℇ]
  refine 𝓑 (Ċ (λ t=>?_))
  simp only
  rw[Ϯ];exact È
 have β:∀ w:ℂ,a-δ/2<w.re → w.re<b+δ/2 → ‖deriv F w‖ ≤ M/(δ/4):=by
  intro w E r
  apply ᾥ  À 
  ·apply Ὓ
   apply e.mono
   intro x o
   rw[ᾓ w (À:δ/4≠0)] at o
   rw[ῐ,Ĕ] at o
   have:=𝔓 o
   show a-δ<x.re∧x.re<b+δ
   constructor <;> linarith[this.1,this.2]
  ·intro x o
   rw[𝓍,Ĕ] at o
   have:=𝔓 o.le
   exact c x (Ï this.1) (Ï this.2)
 have γ:∀ z:ℂ,a-δ/4 ≤ z.re → z.re ≤ b+δ/4 → 𝒥 ℂ Φ z:=by
  intro z E r
  have H:∀ x∈ball z (δ/8),a-δ/2<x.re∧x.re<b+δ/2:=by
   intro x o
   rw[mem_ball,Ĕ] at o
   have:=𝔓 o.le
   constructor <;> linarith[this.1,this.2]
  have B:∀ (x:ℂ) (t:ℝ),(x+t *I).re=x.re:=by intro x t; simp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
   (F:=λ x t=>F (x+t *I)*g t) (F':=λ x t=>deriv F (x+t *I)*g t)
   (x₀:=z) (bound:=λ _=>M/(δ/4)*M) (ball_mem_nhds z (À:(0:ℝ)<δ/8))
   ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  ·filter_upwards[ball_mem_nhds z (À:(0:ℝ)<δ/8)] with x o
   have:=H x o
   exact ((v x (Ï this.1) (Ï this.2)).mul p).aestronglyMeasurable
  ·refine Integrable.of_bound (C:=M*M) ?_ ?_
   ·exact ((v z  Á   Á ).mul p).aestronglyMeasurable
   ·refine Ċ (λ t=>?_)
    rw[ä]
    exact å (c _ (by rw[B]; linarith) (by rw[B]; linarith)) (q t)
     (á _) G
  ·exact (((measurable_deriv F).comp (Í:Measurable λ t:ℝ=>z+t *I)).mul
    p.measurable).aestronglyMeasurable
  ·refine Ċ (λ t x o=>?_)
   rw[ä]
   have:=H x o
   exact å (β _ (by rw[B]; linarith[this.1]) (by rw[B]; linarith[this.2]))
    (q t) (á _)  À 
  ·exact integrable_const _
  ·refine Ċ (λ t x o=>?_)
   have:=H x o
   have hd:𝒥 ℂ F (x+t *I):=
    e.differentiableAt (Y.mem_nhds (by
     simp only[hD,mem_ofPred_eq,B]; constructor <;> linarith[this.1,this.2]))
   have E:𝒱 (λ x=>x+(t:ℂ)*I) 1 x:=(hasDerivAt_id x).add_const _
   have r:=hd.hasDerivAt.comp x E
   simp only[ó] at r
   exact r.mul_const (g t)
 have ε:∀ z:ℂ,a-δ/4 ≤ z.re → z.re ≤ b+δ/4 → ‖Φ z‖ ≤ M*M*μ.real univ:=by
  intro z E r
  refine norm_integral_le_of_norm_le_const (Ċ (λ t=>?_))
  rw[ä]
  have B:(z+t *I).re=z.re:=Ê
  exact å (c _ (by rw[B]; linarith) (by rw[B]; linarith)) (q t)
   (á _) G
 have ζ:∫ t,‖g t‖^2 ∂μ=K:=by
  simp only[hg,į,hK]
 have J:∀ (σ:ℝ),(σ=a∨σ=b) → 
   𝒯 (λ t:ℝ=>‖F (σ+t *I)‖^2) → ∀ z:ℂ,z.re=σ → 
   ‖Φ z‖ ≤ Ü (𝓛 F σ)*Ü K:=by
  intro σ hσ V z 𝓖
  have L:a-δ<σ:=by rcases hσ with h | h <;> rw[h] <;> linarith
  have N:σ<b+δ:=by rcases hσ with h | h <;> rw[h] <;> linarith
  have O:𝒪 (λ t:ℝ=>F (z+t *I)):=v z (by rw[𝓖]; exact L)
   (by rw[𝓖]; exact N)
  have P:∀ t:ℝ,‖F (z+t *I)‖ ≤ M:=λ t=>c _ (by simp[𝓖]; exact L)
   (by simp[𝓖]; exact N)
  have η:𝒯 (λ t:ℝ=>‖F (z+t *I)‖^2) μ:=
   Integrable.of_bound (C:=M^2) (O.norm.pow 2).aestronglyMeasurable
    (Ċ (λ t=>by
     rw[î,ö (ì _)]
     exact à (á _) (P t) 2))
  have ι:𝒯 (λ t:ℝ=>‖g t‖^2) μ:=
   Integrable.of_bound (C:=M^2) (p.norm.pow 2).aestronglyMeasurable
    (Ċ (λ t=>by
     rw[î,ö (ì _)]
     exact à (á _) (q t) 2))
  have κ:𝒯 (λ t:ℝ=>‖F (z+t *I)‖*‖g t‖) μ:=
   Integrable.of_bound (C:=M*M) (O.norm.mul p.norm).aestronglyMeasurable
    (Ċ (λ t=>by
     rw[î,ö  À ]
     exact å (P t) (q t) (á _) G))
  have E:‖Φ z‖ ≤ ∫ t:ℝ,‖F (z+t *I)‖*‖g t‖ ∂μ:=by
   refine (norm_integral_le_integral_norm _).trans (ő ?_)
   exact 𝓑 (Ċ (λ t=>ä _ _))
  have r:=aci (μ:=μ) (λ t:ℝ=>á (F (z+t *I)))
   (λ t:ℝ=>á (g t)) η ι κ
  have h3:∫ t:ℝ,‖F (z+t *I)‖^2 ∂μ ≤ 𝓛 F σ:=by
   have wu:∀ t:ℝ,z+(t:ℂ)*I=σ+((t+z.im:ℝ):ℂ)*I:=by
    intro t; apply ϐ <;> simp[𝓖]; ring
   have S:(λ t:ℝ=>‖F (z+t *I)‖^2)=
     (λ t:ℝ=>‖F (σ+((t+z.im:ℝ):ℂ)*I)‖^2):=by
    funext t; rw[wu t]
   have ν:𝒯 (λ t:ℝ=>‖F (z+t *I)‖^2):=by
    rw[S]; exact V.comp_add_right z.im
   calc ∫ t:ℝ,‖F (z+t *I)‖^2 ∂μ ≤ ∫ t:ℝ,‖F (z+t *I)‖^2:=
         setIntegral_le_integral ν (Ċ (λ _=>ì _))
    _ = 𝓛 F σ:=by
        rw[S,𝓛]
        exact integral_add_right_eq_self (λ t:ℝ=>‖F (σ+t *I)‖^2) z.im
  rw[ζ] at r
  refine E.trans (r.trans ?_)
  gcongr
 have 𝓖:(u:ℂ)∈HadamardThreeLines.verticalClosedStrip a b:=by
  simp[HadamardThreeLines.verticalClosedStrip]; exact ⟨l,k⟩
 have ξ:DiffContOnCl ℂ Φ (HadamardThreeLines.verticalStrip a b):=by
  apply Ὓ
  intro z A
  have ρ:closure (HadamardThreeLines.verticalStrip a b) ⊆
    HadamardThreeLines.verticalClosedStrip a b:=
   closure_minimal (λ x o=>Ioo_subset_Icc_self o)
    (isClosed_Icc.preimage ϫ)
  have:=ρ A
  simp only[HadamardThreeLines.verticalClosedStrip,mem_preimage,mem_Icc] at this
  exact (γ z (Ï this.1) (Ï this.2)).differentiableWithinAt
 have hB:BddAbove ((norm∘Φ) '' HadamardThreeLines.verticalClosedStrip a b):=by
  refine ⟨M*M*μ.real univ, ?_⟩
  rintro _ ⟨z,A,rfl⟩
  simp only[HadamardThreeLines.verticalClosedStrip,mem_preimage,mem_Icc] at A
  exact ε z (Ï A.1) (Ï A.2)
 have y:=HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' d 𝓖 ξ hB
  (λ z A=>J a (Or.inl rfl) f z A) (λ z A=>J b (Or.inr rfl) j z A)
 rw[α,ĉ,î,ö W] at y
 simp only[ofReal_re] at y
 set θ:=(u-a)/(b-a) with hθ
 have T:b-a≠0:=ne_of_gt (sub_pos.mpr d)
 have zj:1-θ=(b-u)/(b-a):=by
  rw[hθ,eq_div_iff T,sub_mul,ὄ _ T]; ring
 rw[ ←  zj]
 have τ:0 ≤ 𝓛 F a:=𝓐 (λ _=>ì _)
 have φ:0 ≤ 𝓛 F b:=𝓐 (λ _=>ì _)
 have am9:0 ≤ θ:=ė  Á   Á 
 have bcp:0 ≤ 1-θ:=by rw[zj]; exact ė  Á   Á 
 change K ≤ _
 rcases ὀ W with a4c | atm
 ·rw[ ←  a4c];exact À
 have e1:(Ü (𝓛 F a)*Ü K)^(1-θ)*
   (Ü (𝓛 F b)*Ü K)^θ=
   Ü K*(Ü (𝓛 F a)^(1-θ)*Ü (𝓛 F b)^θ):=by
  rw[ģ (Ĵ _) (Ĵ _),
   ģ (Ĵ _) (Ĵ _)]
  have:Ü K^(1-θ)*Ü K^θ=Ü K:=by
   rw[ ←  ù (Ť.mpr atm)]; simp
  calc _=(Ü K^(1-θ)*Ü K^θ)*
        (Ü (𝓛 F a)^(1-θ)*Ü (𝓛 F b)^θ):=Ä
   _=_:=by rw[this]
 rw[e1] at y
 set Q:=Ü (𝓛 F a)^(1-θ)*Ü (𝓛 F b)^θ with hQ
 have U:=Ť.mpr atm
 have χ:K=Ü K*Ü K:=(Ŵ W).symm
 have h4:Ü K ≤ Q:=by
  have ψ:Ü K*Ü K ≤ Ü K*Q:=by
   rw[Ŵ W]; exact y
  exact ᾇ ψ U
 have ω:0 ≤ Q:=À
 have h5:K ≤ Q*Q:=by
  calc K=Ü K*Ü K:=χ
   _ ≤ Q*Q:=å h4 h4 U.le ω
 have e2:Q*Q=𝓛 F a^(1-θ)*𝓛 F b^θ:=by
  rw[hQ]
  have ea:Ü (𝓛 F a)^(1-θ)*Ü (𝓛 F a)^(1-θ)=
    𝓛 F a^(1-θ):=by
   rw[ ←  ģ (Ĵ _) (Ĵ _),Ŵ τ]
  have eb:Ü (𝓛 F b)^θ*Ü (𝓛 F b)^θ=𝓛 F b^θ:=by
   rw[ ←  ģ (Ĵ _) (Ĵ _),Ŵ φ]
  calc _=(Ü (𝓛 F a)^(1-θ)*Ü (𝓛 F a)^(1-θ))*
        (Ü (𝓛 F b)^θ*Ü (𝓛 F b)^θ):=Ä
   _=_:=by rw[ea,eb]
 rw[ ←  e2]; exact h5
end bt.ZD

namespace bt.ZD
open Complex Finset MeasureTheory
open scoped Real
lemma 𝕲 (T:ℿ ℕ) (p:ℕ) (b:1 ≤ p) (a:∀ k∈T,p<k):∑ k∈T,1/(k:ℝ)^2 ≤ 1/(p:ℝ):=by
 rcases T.eq_empty_or_nonempty with rfl | te; · simp
 have c:∀ j,∑ i∈ħ j,1/((p+1+i:ℕ):ℝ)^2 ≤ 1/(p:ℝ)-1/((p+j:ℕ):ℝ):=λ j=>by
  induction j with
  | zero => simp
  | succ j ih =>
    rw[Ŕ]
    have e:(0:ℝ)<((p+j:ℕ):ℝ):=by exact_mod_cast (Â:0<p+j)
    have f:1/((p+1+j:ℕ):ℝ)^2 ≤ 1/((p+j:ℕ):ℝ)-1/((p+(j+1):ℕ):ℝ):=by
     rw[show ((p+1+j:ℕ):ℝ)=((p+j:ℕ):ℝ)+1 by push_cast; ring,show ((p+(j+1):ℕ):ℝ)=((p+j:ℕ):ℝ)+1 by push_cast; ring,div_sub_div _ _ e.ne'  À ,ñ  À   À ]
     exact Å
    exact Á
 set M:=T.max' te
 have g:=a M (T.max'_mem te)
 refine (ı (t:=Icc (p+1) M) (λ k d=>ã.mpr ⟨a k d,T.le_max' k d⟩) λ _ _ _=>À).trans ?_
 rw[← Ŭ,ϒ,(Â:M+1-(p+1)=M-p)]
 exact (c (M-p)).trans (by linarith[(À:(0:ℝ) ≤ 1/((p+(M-p):ℕ):ℝ))])
def 𝓴 (t:ℝ) (n:ℕ):ℂ:=ü (-((t*Ù n:ℝ):ℂ)*I)
lemma 𝕮 (S:ℿ ℕ) (d:∀ n∈S,1 ≤ n) (b:ℕ → ℂ) {Y:ℝ} (e:6 ≤ Y):
  ∫ t:ℝ,‖∑ n∈S,b n*𝓴 t n‖^2*Ú (-(1/Y^2)*t^2) ≤ Ü π*∑ n∈S,‖b n‖^2*(3*Y+18*n):=by
 have M:0<Y:=Á
 have s:∀ {x:ℝ},0<x → Ú (-x) ≤ 1/x:=λ {x} Z=>by rw[ϝ,← ń]; exact Ϥ Z (by linarith[ŀ x])
 set j:ℕ → ℕ → ℝ:=λ m n=>Ú (-(Y^2*(Ù m-Ù n)^2/4))
 have v:∀ m n,j m n=j n m:=λ m n=>by dsimp[j]; congr 2; ring
 have N:∀ n,1 ≤ n → ∑ m∈S,j m n ≤ 3+18*n/Y:=λ n ρ=>by
  have w:(0:ℝ)<n:=É ρ
  set K:ℕ:=⌈4*(n:ℝ)/Y⌉₊
  have p:1 ≤ K:=Ἥ.mpr (Nat.ceil_pos.mpr  À ).ne'
  have O:4*(n:ℝ)/Y ≤ K:=ĳ _
  have β:(K:ℝ)<4*(n:ℝ)/Y+1:=Ō  À 
  have γ:(0:ℝ)<K:=É p
  set c:ℝ:=16*(n:ℝ)^2/Y^2
  have y:∀ {k:ℕ} {u:ℝ},1 ≤ k → (k:ℝ)/(2*n) ≤ |u| → Ú (-(Y^2*u^2/4)) ≤ c*(1/(k:ℝ)^2):=λ {k u} o hu=>by
   have δ:(0:ℝ)<k:=É o
   have P:((k:ℝ)/(2*n))^2 ≤ u^2:=by rw[← 𝓀 u]; exact à  À  hu 2
   set x:=Y^2*(k:ℝ)^2/(16*(n:ℝ)^2)
   have Z:x ≤ Y^2*u^2/4:=by rw[show x=Y^2*((k:ℝ)/(2*n))^2/4 by dsimp[x]; field_simp; ring]; gcongr
   exact ((ÿ.mpr (Á:-(Y^2*u^2/4) ≤ -x)).trans (s  À )).trans_eq (by dsimp[x,c]; field_simp)
  have Q:∀ m∈S,j m n ≤ (if 2*n < m then 3/Y*((n:ℝ)^2*(1/(m:ℝ)^2)) else 0)+(if m ≤ 2*n∧m ≤ n+K∧n ≤ m+K then 1 else 0)+(if m ≤ 2*n∧n+K < m then c*(1/((m-n:ℕ):ℝ)^2) else 0)+(if m+K < n then c*(1/((n-m:ℕ):ℝ)^2) else 0):=λ m J=>by
   have R:=d m J
   have l:(0:ℝ) < m:=É R
   by_cases q:2*n < m
   · rw[if_pos q,if_neg  Â ,if_neg  Â ,if_neg  Â ]
     set u:=Ù m-Ù n
     have z:u=Ù ((m:ℝ)/n):=(ŵ l.ne' w.ne').symm
     have P:Ù 2 ≤ u:=by rw[z]; exact õ  Ã  (by rw[ë w]; exact_mod_cast q.le)
     have ε:4 ≤ Y*u:=Ð ś
     have L:Ú (-(2*u))=(n:ℝ)^2*(1/(m:ℝ)^2):=by rw[ϝ,(Ä:2*u=u+u),þ,z,Ŏ  À ]; field_simp
     have T:Ú (-((Y-2)*u)) ≤ 3/Y:=(s (Ð ś)).trans (by rw[ñ (Ð ś) M]; nlinarith[ś])
     have α:j m n ≤ (n:ℝ)^2*(1/(m:ℝ)^2)*(3/Y):=((ÿ.mpr (Å: -(Y^2*u^2/4) ≤ -(Y*u))).trans_eq (show Ú (-(Y*u))=Ú (-(2*u))*Ú (-((Y-2)*u)) by rw[← þ]; congr 1; ring)).trans (by rw[L]; exact Û T  À )
     exact Á
   rw[if_neg q]
   by_cases L:m ≤ 2*n∧m ≤ n+K∧n ≤ m+K
   · rw[if_pos L,if_neg  Â ,if_neg  Â ]; have:j m n ≤ 1:=ἁ.mpr (by linarith[(À:0 ≤ Y^2*(Ù m-Ù n)^2/4)]);exact Á
   rw[if_neg L]
   by_cases T:n+K < m
   · rw[if_pos ⟨Â,T⟩,if_neg  Â ]
     have U:(((m-n:ℕ):ℝ)/(2*n)) ≤ Ù m-Ù n:=by
      rw[← ŵ l.ne' w.ne',š (Â:n ≤ m)]
      have:=Ţ (À:(0:ℝ) < m/n); rw[show 1-((m:ℝ)/n)⁻¹=((m:ℝ)-n)/m by field_simp] at this
      exact (Ĺ (by linarith[show (n:ℝ) < m by exact_mod_cast (Â:n < m)]) l (by exact_mod_cast (Â:m ≤ 2*n))).trans this
     have:=y (Â:1 ≤ m-n) (U.trans (ό _));exact Á
   · have α:m+K < n:=by omega
     rw[if_neg  Â ,if_pos α]
     have U:(((n-m:ℕ):ℝ)/(2*n)) ≤ Ù n-Ù m:=by
      rw[← ŵ w.ne' l.ne',š (Â:m ≤ n)]
      have:=Ţ (À:(0:ℝ) < n/m); rw[show 1-((n:ℝ)/m)⁻¹=((n:ℝ)-m)/n by field_simp] at this
      exact (by rw[ñ  À  w]; nlinarith[show (m:ℝ) < n by exact_mod_cast (Â:m < n)] : ((n:ℝ)-m)/(2*n) ≤ ((n:ℝ)-m)/n).trans this
     have:=y (Â:1 ≤ n-m) (u:=Ù m-Ù n) (by rw[Ἷ]; exact U.trans (ό _));exact Á
  refine (â Q).trans ?_
  simp only[ŉ,← Β]
  have σ:∑ m∈S.filter (λ m=>2*n < m),3/Y*((n:ℝ)^2*(1/(m:ℝ)^2)) ≤ 3/2*(n/Y):=by
   rw[← í,← í]
   exact (Û (Û (𝕲 _ (2*n)  Â  λ k o=>(Ý.mp o).2)  À )  À ).trans_eq (by push_cast; field_simp)
  have τ:∑ m∈S.filter (λ m=>m ≤ 2*n∧m ≤ n+K∧n ≤ m+K),(1:ℝ) ≤ 2*K+1:=by
   rw[ð,ø,ó]
   have:=Ģ (show S.filter (λ m=>m ≤ 2*n∧m ≤ n+K∧n ≤ m+K) ⊆ Icc (n-K) (n+K) from λ m J=>by simp only[Ý,ã] at J ⊢; omega)
   rw[ű] at this; exact_mod_cast (Â:(S.filter (λ m=>m ≤ 2*n∧m ≤ n+K∧n ≤ m+K)).card ≤ 2*K+1)
  have ζ:∑ m∈S.filter (λ m=>m ≤ 2*n∧n+K < m),c*(1/((m-n:ℕ):ℝ)^2) ≤ c*(1/K):=by
   rw[← í]; apply Û _  À 
   rw[← ϳ (f:=λ k:ℕ=>1/(k:ℝ)^2) (g:=λ m=>m-n) λ a W b B r=>by simp only[ἡ,Ĭ] at W B; dsimp at r; omega]
   exact 𝕲 _ K p λ k o=>by simp only[Đ,Ý] at o; rcases o with ⟨m,⟨_,_,h⟩,rfl⟩; omega
  have η:∑ m∈S.filter (λ m=>m+K < n),c*(1/((n-m:ℕ):ℝ)^2) ≤ c*(1/K):=by
   rw[← í]; apply Û _  À 
   rw[← ϳ (f:=λ k:ℕ=>1/(k:ℝ)^2) (g:=λ m=>n-m) λ a W b B r=>by simp only[ἡ,Ĭ] at W B; dsimp at r; omega]
   exact 𝕲 _ K p λ k o=>by simp only[Đ,Ý] at o; rcases o with ⟨m,⟨_,h⟩,rfl⟩; omega
  have θ:c*(1/K) ≤ 4*(n/Y):=by
   rw[show c*(1/K)=16*(n:ℝ)^2/Y^2/K by dsimp[c]; ring,ç γ]
   have:=ß O (À:0 ≤ 4*((n:ℝ)/Y))
   rw[show 16*(n:ℝ)^2/Y^2=4*(n:ℝ)/Y*(4*((n:ℝ)/Y)) by field_simp; ring];exact Á
  have:0 ≤ (n:ℝ)/Y:=À
  rw[(Ä:18*(n:ℝ)/Y=18*(n/Y))]; linarith[(Ä:4*(n:ℝ)/Y=4*(n/Y))]
 set E:ℝ → ℝ → ℂ:=λ u t=>ü (-(1/(Y:ℂ)^2)*(t:ℂ)^2+(-(u:ℂ)*I)*t+0)
 set G:ℕ → ℕ → ℝ:=λ m n=>Ü π*Y*j m n
 have A:∀ u,𝒯 (E u):=λ u=>integrable_cexp_quadratic (by rw[show (1/(Y:ℂ)^2)=((1/Y^2:ℝ):ℂ) by push_cast; ring,ofReal_re]; positivity) _ _
 have V:∀ m n:ℕ,∫ t,E (Ù m-Ù n) t=(G m n:ℂ):=λ m n=>by
  have B:(-(1/(Y:ℂ)^2)).re<0:=by rw[show (1/(Y:ℂ)^2)=((1/Y^2:ℝ):ℂ) by push_cast; ring,← ofReal_neg,ofReal_re]; linarith[(À:0<1/Y^2)]
  dsimp[E,G,j]; rw[integral_cexp_quadratic B,show (π:ℂ)/ -(-(1/(Y:ℂ)^2))=((π*Y^2:ℝ):ℂ) by push_cast; field_simp,show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast; ring,← ἔ  À ,← ų,ἃ ī.le,ķ M.le,show (0:ℂ)-(-((Ù m-Ù n:ℝ):ℂ)*I)^2/(4*-(1/(Y:ℂ)^2))=((-(Y^2*(Ù m-Ù n)^2/4):ℝ):ℂ) by push_cast; field_simp[show (Y:ℂ)≠0 by exact_mod_cast M.ne']; rw[I_sq]; ring,← ὓ]
  exact È
 have Q:∀ t:ℝ,((‖∑ n∈S,b n*𝓴 t n‖^2*Ú (-(1/Y^2)*t^2):ℝ):ℂ)=∑ m∈S,∑ n∈S,b m*Ø (b n)*E (Ù m-Ù n) t:=λ t=>by
  rw[show ((‖∑ n∈S,b n*𝓴 t n‖^2*Ú (-(1/Y^2)*t^2):ℝ):ℂ)=(∑ n∈S,b n*𝓴 t n)*Ø (∑ n∈S,b n*𝓴 t n)*(Ú (-(1/Y^2)*t^2):ℂ) by rw[Ϯ]; push_cast; ring,Œ,ŭ,ſ]
  refine Þ rfl λ m _=>?_
  rw[ſ]
  refine Þ rfl λ n _=>?_
  dsimp[E,𝓴]; rw[Ż,← Ἐ,show Ø (-((t*Ù n:ℝ):ℂ)*I)=((t*Ù n:ℝ):ℂ)*I by rw[Ż,map_neg,ἕ,n1]; ring,ὓ,(Ä:b m*ü (-((t*Ù m:ℝ):ℂ)*I)*(Ø (b n)*ü (((t*Ù n:ℝ):ℂ)*I))*ü ((-(1/Y^2)*t^2:ℝ):ℂ)=b m*Ø (b n)*(ü (-((t*Ù m:ℝ):ℂ)*I)*ü (((t*Ù n:ℝ):ℂ)*I)*ü ((-(1/Y^2)*t^2:ℝ):ℂ))),← Ϗ,← Ϗ]
  congr 2;exact È
 have D:∫ t:ℝ,‖∑ n∈S,b n*𝓴 t n‖^2*Ú (-(1/Y^2)*t^2)=(∑ m∈S,∑ n∈S,b m*Ø (b n)*(G m n:ℂ)).re:=by
  have q:=ℇ (μ:=volume) (f:=λ t=>‖∑ n∈S,b n*𝓴 t n‖^2*Ú (-(1/Y^2)*t^2))
  rw[𝓑 (Ċ Q),integral_finsetSum _ λ m _=>integrable_finsetSum _ λ n _=>(A _).const_mul _] at q
  rw[Þ (g:=λ m=>∑ n∈S,b m*Ø (b n)*(G m n:ℂ)) rfl λ m _=>by
   rw[integral_finsetSum _ λ n _=>(A _).const_mul _]
   exact Þ rfl λ n _=>by rw[ℳ,V]] at q
  rw[q,ὕ]
 rw[D]
 have F:∀ m n,0 ≤ G m n:=λ m n=>by dsimp[G,j];exact À
 have H:(∑ m∈S,∑ n∈S,b m*Ø (b n)*(G m n:ℂ)).re ≤ ∑ m∈S,∑ n∈S,(‖b m‖^2+‖b n‖^2)/2*G m n:=
  (ὒ _).trans ((Ą _ _).trans (â λ m _=>(Ą _ _).trans (â λ n _=>by rw[ä,ä,į,ĉ,î,ö (F m n)]; exact ß (by nlinarith[ì (‖b m‖-‖b n‖)]) (F m n))))
 have ι:∑ m∈S,∑ n∈S,(‖b m‖^2+‖b n‖^2)/2*G m n=∑ m∈S,‖b m‖^2*∑ n∈S,G n m:=by
  have κ:∑ m∈S,∑ n∈S,(‖b m‖^2+‖b n‖^2)/2*G m n=(∑ m∈S,∑ n∈S,‖b m‖^2*G m n)/2+(∑ m∈S,∑ n∈S,‖b n‖^2*G m n)/2:=by
   rw[ŋ,ŋ,← ŉ]; exact Þ rfl λ m _=>by rw[ŋ,ŋ,← ŉ]; exact Þ rfl λ n _=>by ring
  have ν:∑ m∈S,∑ n∈S,‖b n‖^2*G m n=∑ m∈S,∑ n∈S,‖b m‖^2*G m n:=by rw[Ĩ]; exact Þ rfl λ m _=>Þ rfl λ n _=>by dsimp[G]; rw[v]
  rw[κ,ν,Þ (g:=λ m=>‖b m‖^2*∑ n∈S,G n m) rfl λ m _=>by rw[í]; exact Þ rfl λ n _=>by dsimp[G]; rw[v]]; ring
 rw[ι] at H; refine H.trans ?_; rw[í]
 refine â λ m J=>?_
 have ξ:∑ n∈S,G n m ≤ Ü π*(3*Y+18*m):=by
  dsimp[G]; rw[← í]; exact (Û (N m (d m J))  À ).trans_eq (by field_simp)
 exact (Û ξ  À ).trans_eq  Ä 
end bt.ZD
namespace bt.ZD
open Complex Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
lemma 𝕰 {σ:ℝ} (hσ:1<σ) (Z:ℕ):∑ x∈Icc 1 Z,(x:ℝ)^(-σ) ≤ 1+1/(σ-1):=by
 have h:=bt.ZFR.ux (a:=σ-1)  Á  (Z+1); rw[(Ä:-(1+(σ-1))=-σ)] at h
 exact (ı (λ x b=>by simp only[ã,Ď] at b ⊢; omega) λ _ _ _=>À).trans h
lemma 𝕨 {α:Type*} [DecidableEq α] (B:ℿ α) (a:α → ℕ) (Z:ℕ) (b:∀ q∈B,1 ≤ a q) (f:ℕ → ℝ) (c:∀ n,0 ≤ f n):
  ∑ n∈Icc 1 Z,((B.filter (λ q=>a q=n)).card:ℝ)*f n ≤ ∑ q∈B,f (a q):=by
 have e:∑ n∈Icc 1 Z,((B.filter (λ q=>a q=n)).card:ℝ)*f n=∑ q∈B.filter (λ q=>a q ≤ Z),f (a q):=by
  rw[← Ŋ (g:=a) (t:=Icc 1 Z) λ q d=>ã.mpr ⟨b q (Ý.mp d).1,(Ý.mp d).2⟩]
  refine Þ rfl λ n j=>?_
  rw[ã] at j; rw[Þ rfl λ q d=>by rw[(Ý.mp d).2],ð,ø,ὧ]; congr 3
  exact Finset.filter_congr λ q _=>⟨λ h=>⟨Â,h⟩,λ h=>h.2⟩
 rw[e]; exact ı (ῆ _ _) λ _ _ _=>c _
lemma ai1 {σ:ℝ} (hσ:1<σ) (Z:ℕ):∑ n∈Icc 1 Z,(n.divisors.card:ℝ)^2*(n:ℝ)^(-σ) ≤ (1+1/(σ-1))^4:=by
 set A:=Icc 1 Z; set B:=(A ×ˢ A) ×ˢ (A ×ˢ A); set f:ℕ → ℝ:=λ x=>(x:ℝ)^(-σ)
 have g:∀ n,0 ≤ f n:=λ _=>by positivity
 have v:∀ n∈A,n.divisors.card^2 ≤ (B.filter λ q=>q.1.1*q.1.2*(q.2.1*q.2.2)=n).card:=λ n k=>by
  rw[ã] at k; rw[sq,← ϔ]
  refine ň (λ p=>((Š p.1 p.2,p.1/Š p.1 p.2),(p.2/Š p.1 p.2,n/ἰ p.1 p.2))) (λ p G=>?_) λ p _ q _ s=>?_
  · simp only[Finset.coe_product,Set.mem_prod,Ă,ἱ] at G
    rcases G with ⟨⟨hu,-⟩,⟨hv,-⟩⟩
    have u:=Ἦ hu  Â ; have l:=Ἦ hv  Â ; have h:=Nat.gcd_pos_of_pos_left p.2 u
    have j:=ή p.1 p.2; have o:=ὴ p.1 p.2; have F:=Nat.lcm_dvd hu hv; have w:=Nat.lcm_pos u l
    have r:=ř  Â  hu; have y:=ř  Â  hv; have z:=ř  Â  F
    simp only[ἡ,ý,ã,Ĭ,B,A]
    refine ⟨⟨⟨⟨h,(ř u j).trans (r.trans k.2)⟩,(Ἧ h).mpr (ř u j),(Ϙ _ _).trans (r.trans k.2)⟩,⟨(Ἧ h).mpr (ř l o),(Ϙ _ _).trans (y.trans k.2)⟩,(Ἧ w).mpr z,(Ϙ _ _).trans k.2⟩,?_⟩
    rw[(Ä:Š p.1 p.2*(p.1/Š p.1 p.2)*(p.2/Š p.1 p.2*(n/ἰ p.1 p.2))=(Š p.1 p.2*(p.1/Š p.1 p.2))*(p.2/Š p.1 p.2)*(n/ἰ p.1 p.2)),Κ j,← Nat.mul_div_assoc _ o,← ἰ,Κ F]
  · simp only[Ν] at s; rcases s with ⟨⟨hg,D⟩,E,-⟩
    exact ἶ (by rw[← Κ (ή p.1 p.2),← Κ (ή q.1 q.2),D,hg]) (by rw[← Κ (ὴ p.1 p.2),← Κ (ὴ q.1 q.2),E,hg])
 have D:∑ n∈A,(n.divisors.card:ℝ)^2*f n ≤ ∑ n∈A,((B.filter λ q=>q.1.1*q.1.2*(q.2.1*q.2.2)=n).card:ℝ)*f n:=
  â λ n k=>ß (by exact_mod_cast v n k) (g n)
 have E:=𝕨 B (λ q=>q.1.1*q.1.2*(q.2.1*q.2.2)) Z (λ q t=>by simp only[B,A,ý,ã] at t; exact Ř (Ř t.1.1.1 t.1.2.1) (Ř t.2.1.1 t.2.2.1)) f g
 have H:∑ q∈B,f (q.1.1*q.1.2*(q.2.1*q.2.2))=(∑ x∈A,f x)^4:=by
  have e:∀ a b c d:ℕ,f (a*b*(c*d))=f a*f b*(f c*f d):=λ a b c d=>by dsimp[f]; push_cast; rw[ģ  À   À ,ģ  À   À ,ģ  À   À ]
  simp_rw[e]; rw[Ŗ]; dsimp only; rw[← ŭ,Ŗ]; dsimp only; rw[← ŭ]; ring
 exact D.trans (E.trans (H.le.trans (à (ē λ x _=>g x) (𝕰 hσ Z) 4)))
lemma an9 {σ:ℝ} (hσ:1<σ) (Z:ℕ):∑ n∈Icc 1 Z,(n.divisors.card:ℝ)*(n:ℝ)^(-σ) ≤ (1+1/(σ-1))^2:=by
 set A:=Icc 1 Z; set B:=A ×ˢ A; set f:ℕ → ℝ:=λ x=>(x:ℝ)^(-σ)
 have c:∀ n,0 ≤ f n:=λ _=>by positivity
 have k:∑ n∈A,(n.divisors.card:ℝ)*f n ≤ ∑ n∈A,((B.filter λ q=>q.1*q.2=n).card:ℝ)*f n:=â λ n j=>ß (by
  rw[ã] at j
  exact_mod_cast ň (λ x=>(x,n/x)) (λ x d=>by
   simp only[Ă,ἱ] at d; have l:=Ἦ d.1  Â ; have e:=ř  Â  d.1
   simp only[ἡ,ý,ã,Ĭ,B,A]; exact ⟨⟨⟨Â,by omega⟩,(Ἧ l).mpr e,(Ϙ _ _).trans j.2⟩,Κ d.1⟩)
   λ x _ y _ h=>by simp only[Ν] at h; exact h.1) (c n)
 have o:=𝕨 B (λ q=>q.1*q.2) Z (λ q g=>by simp only[B,A,ý,ã] at g; exact Ř g.1.1 g.2.1) f c
 have p:∑ q∈B,f (q.1*q.2)=(∑ x∈A,f x)^2:=by
  simp_rw[show ∀ a b:ℕ,f (a*b)=f a*f b from λ a b=>by dsimp[f]; push_cast; exact ģ  À   À ]
  rw[Ŗ,sq,ŭ]
 exact k.trans (o.trans (p.le.trans (à (ē λ x _=>c x) (𝕰 hσ Z) 2)))
def 𝓵 (X n:ℕ):ℝ:=(∑ d∈(Icc 1 X).filter (·∣n),((μ d:ℤ):ℝ))-if n=1 then 1 else 0
def 𝓶 (X:ℕ) (s:ℂ):ℂ:=∑ d∈Icc 1 X,((μ d:ℤ):ℂ)/(d:ℂ)^s
lemma 𝔧 {X n:ℕ} (b:1 ≤ n) (a:n ≤ X):𝓵 X n=0:=by
 unfold 𝓵
 rw[show (Icc 1 X).filter (·∣n)=n.divisors by ext d; simp only[Ý,ã,ἱ]; exact ⟨λ h=>⟨h.2,Â⟩,λ h=>⟨⟨Ἦ h.1  Â ,(ř  Â  h.1).trans a⟩,h.1⟩⟩]
 have h:=ā (λ f:ArithmeticFunction ℤ=>f n) moebius_mul_coe_zeta
 simp only[coe_mul_zeta_apply,one_apply] at h
 have:((∑ d∈n.divisors,μ d:ℤ):ℝ)=((if n=1 then 1 else 0:ℤ):ℝ):=by rw[h]
 push_cast at this; rw[this]; ring
lemma 𝔤 {X n:ℕ} (b:1 ≤ X) (a:1 ≤ n):|𝓵 X n| ≤ n.divisors.card:=by
 by_cases h1:n=1; · rw[𝔧 a  Â ]; simp
 unfold 𝓵; rw[if_neg h1,ļ]
 refine (Finset.abs_sum_le_sum_abs _ _).trans ((â (g:=λ _=>(1:ℝ)) λ d _=>by exact_mod_cast abs_moebius_le_one).trans ?_)
 rw[ð,ø,ó]; exact_mod_cast Ģ λ d c=>by simp only[Ý,ã,ἱ] at c ⊢; exact ⟨c.2,Â⟩
lemma 𝕥 {s:ℂ} (c:1<s.re) (X:ℕ):ⅈ s*𝓶 X s-1=∑' n:ℕ,(𝓵 X n:ℂ)/(n:ℂ)^s:=by
 have g:𝒮 (λ m:ℕ=>1/(m:ℂ)^s):=ᾦ.mpr c
 rw[zeta_eq_tsum_one_div_nat_cpow c,𝓶,í]
 have l:∀ d∈Icc 1 X,(∑' m:ℕ,1/(m:ℂ)^s)*(((μ d:ℤ):ℂ)/(d:ℂ)^s)=∑' n:ℕ,(if d∣n then ((μ d:ℤ):ℂ)/(n:ℂ)^s else 0):=λ d l=>by
  rw[ã] at l; have o:(d:ℂ)≠0:=by exact_mod_cast (Â:d≠0)
  rw[← tsum_mul_right,← (show ἧ (λ m:ℕ=>d*m) from λ a b h=>by simpa[(Â:d≠0)] using h).tsum_eq (f:=λ n:ℕ=>if d∣n then ((μ d:ℤ):ℂ)/(n:ℂ)^s else 0)]
  · exact 𝓇 λ m=>by simp only[dvd_mul_right,if_true]; push_cast; rw[Complex.natCast_mul_natCast_cpow]; field_simp
  · intro n e; simp only[ℰ,ne_eq,ite_eq_right_iff,Classical.not_imp] at e; obtain ⟨k,rfl⟩:=e.1; exact ⟨k,rfl⟩
 have j:∀ d∈Icc 1 X,𝒮 (λ n:ℕ=>if d∣n then ((μ d:ℤ):ℂ)/(n:ℂ)^s else 0):=λ d _=>
  ῥ g.norm λ n=>by
   split_ifs
   · rw[Ἂ,ä]; exact (ß (by rw[ὐ]; exact_mod_cast abs_moebius_le_one) (á _)).trans_eq (Ġ _)
   · simp
 rw[Þ rfl l,← Summable.tsum_finsetSum j,show (1:ℂ)=∑' n:ℕ,(if n=1 then (1:ℂ) else 0)/(n:ℂ)^s by rw[tsum_eq_single 1 λ n e=>by simp[e]]; simp,← (summable_sum j).tsum_sub (hasSum_single 1 λ n e=>by simp[e]).summable]
 exact 𝓇 λ n=>by unfold 𝓵; push_cast; rw[sub_div,ŋ,Β]; congr 1; split_ifs <;> simp
end bt.ZD
namespace bt.ZD
open Complex Finset Metric MeasureTheory MeromorphicOn
open scoped Real
def 𝓚 (X:ℕ) (s:ℂ):ℂ:=ⅈ s*𝓶 X s-1
def 𝓖 (X:ℕ) (s:ℂ):ℂ:=1-𝓚 X s^2
lemma 𝕷 (X:ℕ):𝒦 ℂ (𝓶 X):=λ s=>ᾴ λ d b=>by
 have a:(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by rw[ã] at b; omega)
 exact (ὁ _).div (ĥ.const_cpow (Or.inl a)) (by rw[Ϭ a]; exact Complex.exp_ne_zero _)
lemma 𝔮 (X:ℕ) {U:Set ℂ} (a:(1:ℂ)∉U):𝒩 (𝓚 X) U:=λ z b=>(((Ἶ λ h=>a (h ▸ b)).continuousAt.mul (𝕷 X z).continuousAt).sub continuousAt_const).continuousWithinAt
lemma 𝕕 {X:ℕ} (l:2 ≤ X) {c:ℂ} {r R:ℝ} (d:0<r) (e:r<R) (f:(1:ℂ)∉𝒴 c R) (j:3 ≤ c.re):
  (∑ᶠ ρ∈{ρ:ℂ | ⅈ ρ=0∧ρ∈𝒴 c r},(𝒞 ⅈ ρ:ℝ))*Ù (R/r) ≤
   ϛ (λ z=>Ù (1+‖𝓚 X z‖^2)) c R+2/(X:ℝ)^2:=by
 have t:0<R:=d.trans e
 have Z:(2:ℝ) ≤ X:=É l
 have W:∀ {U:Set ℂ},(1:ℂ)∉U → 𝒬 ℂ (𝓖 X) U:=λ κ=>
  (ᾶ (λ s ν=>Ἔ ((ὁ _).sub ((((Ἶ ν).mul (𝕷 X s)).sub_const 1).pow 2))) Ἴ).mono λ z T h=>κ (h ▸ T)
 have O:‖𝓚 X c‖ ≤ 1/(X:ℝ):=by
  have α:c≠0:=λ h=>by rw[h] at j; simp at j;exact Á
  unfold 𝓚; rw[𝕥  Á  X]
  set g:ℕ → ℝ:=λ n=>if X<n then 1/(n:ℝ)^2 else 0
  have B:∀ n:ℕ,‖(𝓵 X n:ℂ)/(n:ℂ)^c‖ ≤ g n:=λ n=>by
   dsimp[g]; split_ifs with h
   · have M:1 ≤ n:=by omega
     have β:(0:ℝ)<n:=É M
     rw[Ħ,𝓌 M,ĉ,î,ñ  À   À ]
     have D:(n:ℝ)^3 ≤ (n:ℝ)^c.re:=by rw[show (n:ℝ)^3=(n:ℝ)^(3:ℝ) by norm_cast]; exact ò (by exact_mod_cast M) j
     have P:|𝓵 X n| ≤ n:=(𝔤  Â  M).trans (by exact_mod_cast Nat.card_divisors_le_self n)
     nlinarith[D,ß P (ą β 2).le,(Ä:(n:ℝ)*n^2=n^3)]
   · rcases ş n with rfl | L
     · simp[ὔ α]
     · rw[𝔧 L  Â ]; simp
  have w:𝒮 g:=ŏ (λ n=>by dsimp[g]; split_ifs <;> positivity) (λ n=>by dsimp[g]; split_ifs; exact 𝒹; positivity) (Real.summable_one_div_nat_pow.mpr (Ã: 1<2))
  have v:𝒮 (λ n:ℕ=>‖(𝓵 X n:ℂ)/(n:ℂ)^c‖):=ŏ (λ _=>á _) B w
  exact (ϧ v).trans ((v.tsum_le_tsum B w).trans (w.tsum_le_of_sum_le λ F=>by rw[← Β]; exact 𝕲 _ X  Â  λ k ξ=>(Ý.mp ξ).2))
 have σ:‖𝓚 X c‖^2 ≤ 1/(X:ℝ)^2:=by rw[ń,← inv_pow,← ń]; exact à (á _) O 2
 have γ:1/(X:ℝ)^2 ≤ 1/4:=by rw[ñ  À   Ã ];exact Å
 have E:1-‖𝓚 X c‖^2 ≤ ‖𝓖 X c‖:=by unfold 𝓖; have:=Ὸ (1:ℂ) (𝓚 X c^2); rw[𝒽,Ź] at this;exact Á
 have y:𝓖 X c≠0:=λ h=>by rw[h,Χ] at E;exact Á
 have δ:0 ≤ Ù (R/r):=Ě (by rw[ë d]; linarith)
 have N:𝒬 ℂ (𝓖 X) (𝒴 c R):=W f
 have G:𝒬 ℂ (𝓖 X) (𝒴 c r):=N.mono (closedBall_subset_closedBall e.le)
 have ε:∑ᶠ ρ∈{ρ:ℂ | ⅈ ρ=0∧ρ∈𝒴 c r},(𝒞 ⅈ ρ:ℝ) ≤ ∑ᶠ u,(Ŀ (𝓖 X) (𝒴 c r) u:ℝ):=by
  have Y:{ρ:ℂ | ⅈ ρ=0∧ρ∈𝒴 c r}.Finite:=((𝓆 c r).inter_riemannZetaZeros_finite).subset λ _ ⟨h0,s8⟩=>⟨s8,h0⟩
  have Q:(Έ (λ u=>(Ŀ (𝓖 X) (𝒴 c r) u:ℝ))).Finite:=((Ŀ (𝓖 X) (𝒴 c r)).finiteSupport (𝓆 _ _)).subset λ u V=>by simpa using V
  rw[Ŷ _ Y,Ῡ _ (s:=Y.toFinset ∪ Q.toFinset) λ u V=>by simp only[Finset.coe_union,ℹ]; exact Or.inr V]
  refine (â λ ρ s8=>?_).trans (ı ι λ u _ _=>by exact_mod_cast (AnalyticOnNhd.divisor_nonneg G) u)
  rw[Ć] at s8; rcases s8 with ⟨zt,ahm⟩
  have ζ:ρ≠1:=λ h=>f (closedBall_subset_closedBall e.le (h ▸ ahm))
  rw[AnalyticOnNhd.divisor_apply G ahm]
  have H:=analyticOn_riemannZeta ρ ζ; have J:=(𝕷 X).analyticAt ρ
  have S:𝒟 (𝓖 X) ρ=𝒟 ⅈ ρ+𝒟 (λ s=>𝓶 X s*(2-ⅈ s*𝓶 X s)) ρ:=by
   rw[show 𝓖 X=ⅈ*(λ s=>𝓶 X s*(2-ⅈ s*𝓶 X s)) from funext λ s=>by unfold 𝓖 𝓚; simp only[Pi.mul_apply]; ring]
   exact ᾔ H (J.mul (analyticAt_const.sub (H.mul J)))
  have o:𝒟 (𝓖 X) ρ≠⊤:=N.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected (mem_closedBall_self t.le) (closedBall_subset_closedBall e.le ahm) (by rw[(N c (mem_closedBall_self t.le)).analyticOrderAt_eq_zero.mpr y]; simp)
  unfold 𝒞; rw[S] at o ⊢
  generalize 𝒟 ⅈ ρ=a at o ⊢; generalize 𝒟 (λ s=>𝓶 X s*(2-ⅈ s*𝓶 X s)) ρ=b at o ⊢
  induction a using Ὕ with
  | top => simp at o
  | coe m => induction b using Ὕ with
    | top => simp at o
    | coe k => rw[← ENat.natCast_add,ENat.toNat_natCast]; simp only[ENat.map_natCast,WithTop.untop₀_coe]; push_cast; linarith[(À:(0:ℝ) ≤ k)]
 have τ:(∑ᶠ u,(Ŀ (𝓖 X) (𝒴 c r) u:ℝ))*Ù (R/r) ≤ ϛ (λ z=>Ù ‖𝓖 X z‖) c R-Ù ‖𝓖 X c‖:=by
  have p:0 < |r|:=by rw[é d]; exact d
  have K:|r| < |R|:=by rw[é d,é t]; exact e
  have q:𝒬 ℂ (𝓖 X) (𝒴 c |R|):=by rw[é t]; exact N
  have η:=q.circleAverage_log_norm t.ne' y
  rw[finsum_mul]
  have θ:∑ᶠ u,(Ŀ (𝓖 X) (𝒴 c r) u:ℝ)*Ù (R/r) ≤ ∑ᶠ u,((Ŀ (𝓖 X) (𝒴 c |R|)) u)*Ù (R*‖c-u‖⁻¹):=by
   rw[← é d]
   refine finsum_le_finsum' ((Ŀ (𝓖 X) (𝒴 c |r|)).finiteSupport (𝓆 ..) |>.subset λ _ _=>by simp_all)
    ((Ŀ (𝓖 X) (𝒴 c |R|)).finiteSupport (𝓆 ..) |>.subset λ _ _=>by simp_all) λ u=>?_
   by_cases h1':u∈𝒴 c |R|
   · by_cases h2:u∈𝒴 c |r|
     · simp only[(q.mono (closedBall_subset_closedBall K.le)),h2,AnalyticOnNhd.divisor_apply,q,h1']
       by_cases! h3:u=c; · rw[h3,(q c  Ê ).analyticOrderAt_eq_zero.mpr y]; simp
       simp +singlePass only[← Real.log_abs]; gcongr 2; · simp
       · have:‖c-u‖≠0:=by simpa[Ἆ] using h3.symm
         simpa[field,abs_div,p.trans K,dist_eq_norm'] using h2
     · simp only[h2,not_false_eq_true,Function.locallyFinsuppWithin.apply_eq_zero_of_notMem,Int.cast_zero,𝒿]
       refine ô (mod_cast (AnalyticOnNhd.divisor_nonneg q) u) ?_
       apply Real.log_abs _ ▸ Ě; simp only[ῐ,dist_eq_norm',not_le] at h1' h2
       have:‖c-u‖≠0:=(p.trans h2).ne'; simpa[field]
   · have:u∉𝒴 c |r|:=by simp_all;exact Á
     simp[h1',this]
  exact Á
 have A:(1:ℂ)∉𝒵 c |R|:=by rw[é t]; exact λ h=>f (sphere_subset_closedBall h)
 have φ:ϛ (λ z=>Ù ‖𝓖 X z‖) c R ≤ ϛ (λ z=>Ù (1+‖𝓚 X z‖^2)) c R:=
  𝓋 (MeromorphicOn.circleIntegrable_log_norm λ z T=>(W A z T).meromorphicAt)
   ((Ἓ (Ἳ.add ((𝔮 X (by rw[é t] at A; exact A)).norm.pow 2)) λ z _=>by dsimp; positivity).circleIntegrable t.le) λ z _=>by
    by_cases h0:𝓖 X z=0; · rw[h0,Χ,Real.log_zero]; exact Ě (by nlinarith[á (𝓚 X z)])
    · exact õ (Ρ.mpr h0) (by unfold 𝓖; exact (ĺ _ _).trans (by rw[𝒽,Ź]))
 have ι:-Ù ‖𝓖 X c‖ ≤ 2/(X:ℝ)^2:=by
  set x:=‖𝓚 X c‖^2
  have L:0<1-x:=Á
  have χ:-(2*x) ≤ 1-(1-x)⁻¹:=by rw[show 1-(1-x)⁻¹=-x/(1-x) by field_simp; ring,ë L]; nlinarith[ì ‖𝓚 X c‖]
  linarith[õ L E,Ţ L,(Ä:2/(X:ℝ)^2=2*(1/(X:ℝ)^2))]
 linarith[ß ε δ]
lemma 𝕧 (c:ℂ) (R θ:ℝ):(circleMap c R θ).im=c.im+R*ú θ:=by simp[circleMap,Complex.exp_ofReal_mul_I_im]
lemma akj (c:ℂ) (R θ:ℝ):(circleMap c R θ).re=c.re+R*ċ θ:=by simp[circleMap,Complex.exp_ofReal_mul_I_re]
lemma afl {X:ℕ} (j:2 ≤ X) {σ η r R a1 a2 Q:ℝ} (hη:0<η) (d:0<r) (g:r<R) (a:a1 ≤ a2) (b:∀ tn∈Ĥ a1 a2,R+2 ≤ |tn|)
  (f:∀ tn∈Ĥ a1 a2,∀ ρ:ℂ,ⅈ ρ=0 → σ ≤ ρ.re → 0<ρ.re → |ρ.im-tn| ≤ η → ρ∈𝒴 (3+tn*I) r)
  (k:∀ θ:ℝ,∫ tn in a1..a2,Ù (1+‖𝓚 X (circleMap (3+tn*I) R θ)‖^2) ≤ Q):
  (∑ᶠ ρ∈{ρ:ℂ | ⅈ ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η},(𝒞 ⅈ ρ:ℝ))*(2*η)*Ù (R/r) ≤ Q+(a2-a1)*(2/(X:ℝ)^2):=by
 have U:0<R:=d.trans g
 have v:0<Ù (R/r):=Ξ (by rw[Ἅ d]; linarith)
 set Z:={ρ:ℂ | ⅈ ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η}
 have J:Z.Finite:=((𝓆 (0:ℂ) (|a1|+|a2|+2)).inter_riemannZetaZeros_finite).subset λ ρ ⟨h0,_,tu,adr,ahn⟩=>⟨by
  rw[ῐ,ᾐ]
  have K:ρ.re<1:=by by_contra h'; exact ł (𝓁.mp h') h0
  have:=ύ ρ; rw[é tu] at this
  have w:|ρ.im| ≤ |a1|+|a2|:=𝒻.mpr ⟨by linarith[ᾢ a1,Ė a2],by linarith[ό a2,Ė a1]⟩
  linarith,h0⟩
 set F:=J.toFinset
 rw[Ŷ _ J]
 set l:ℂ → ℝ → ℝ:=λ ρ x=>if |ρ.im-x| ≤ η then (1:ℝ) else 0
 set Φ:ℝ → ℝ → ℝ:=λ tn θ=>Ù (1+‖𝓚 X (circleMap (3+tn*I) R θ)‖^2)
 set A:ℝ → ℝ:=λ tn=>ϛ (λ z=>Ù (1+‖𝓚 X z‖^2)) (3+tn*I) R
 have y:∀ tn∈Ĥ a1 a2,(1:ℂ)∉𝒴 (3+tn*I) R:=λ tn t h=>by rw[ῐ,Ĕ] at h; have:=Ę (1-(3+tn*I)); simp at this; linarith[b tn t]
 have M:∀ tn∈Ĥ a1 a2,∑ ρ∈F,(𝒞 ⅈ ρ:ℝ)*l ρ tn ≤ (A tn+2/(X:ℝ)^2)/Ù (R/r):=λ tn t=>by
  rw[ë v]
  refine (ß ?_ v.le).trans (𝕕 j d g (y tn t) (c:=3+tn*I)  Ê )
  have B:{ρ:ℂ | ⅈ ρ=0∧ρ∈𝒴 (3+tn*I) r}.Finite:=((𝓆 _ _).inter_riemannZetaZeros_finite).subset λ _ ⟨h0,s8⟩=>⟨s8,h0⟩
  rw[Ŷ _ B,show ∑ ρ∈F,(𝒞 ⅈ ρ:ℝ)*l ρ tn=∑ ρ∈F.filter (λ ρ=>|ρ.im-tn| ≤ η),(𝒞 ⅈ ρ:ℝ) by rw[Β]; exact Þ rfl λ ρ _=>by dsimp[l]; split_ifs <;> simp]
  exact ı (λ ρ s8=>by simp only[Ý,F,Ć,Z,Ĭ] at s8; exact (Ć _).mpr ⟨s8.1.1,f tn t ρ s8.1.1 s8.1.2.1 s8.1.2.2.1 s8.2⟩) λ _ _ _=>by positivity
 have n:∀ ρ:ℂ,𝒰 (l ρ) volume a1 a2:=λ ρ=>
  (ᾆ (c:=(1:ℝ))).mono_fun' (Measurable.ite (measurableSet_le  Í  ᾖ) ᾖ ᾖ).aestronglyMeasurable (Ċ λ x=>by dsimp[l]; split_ifs <;> simp)
 have D:𝒩 (Ὤ Φ) (Ĥ a1 a2 ×ˢ Ĥ 0 (2*π)):=by
  have N:ΰ (λ p:ℝ × ℝ=>circleMap (3+p.1*I) R p.2) (Ĥ a1 a2 ×ˢ Ĥ 0 (2*π)) ({1}ᶜ:Set ℂ):=λ p T h=>by
   have:=ā Complex.im h; rw[𝕧] at this; simp at this
   have O:=b p.1 (Set.mem_prod.mp T).1
   rcases abs_cases p.1 with ⟨K,_⟩ | ⟨K,_⟩ <;> nlinarith[ῢ p.2,Real.sin_le_one p.2]
  exact Ἓ (Ἳ.add (((𝔮 X  Ê ).comp (show 𝒪 λ p:ℝ × ℝ=>circleMap (3+p.1*I) R p.2 by unfold circleMap; fun_prop).continuousOn N).norm.pow 2)) λ _ _=>by positivity
 have o:𝒯 (Ὤ Φ) ((volume.restrict (Ŧ a1 a2)).prod (volume.restrict (Ŧ 0 (2*π)))):=by
  rw[Measure.prod_restrict,← Measure.volume_eq_prod]
  exact (D.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono ᾃ ᾃ)
 have q:∀ tn,A tn=(2*π)⁻¹*∫ θ in Ŧ 0 (2*π),Φ tn θ:=λ tn=>by dsimp[A,Φ]; rw[Real.circleAverage_def,ĭ,ϡ  À ]
 have s:𝒰 A volume a1 a2:=by
  rw[intervalIntegrable_iff_integrableOn_Ioc_of_le a]; exact (o.integral_prod_left.const_mul (2*π)⁻¹).congr (Ċ λ tn=>by dsimp[Ὤ]; rw[q])
 have P:∫ tn in a1..a2,A tn ≤ Q:=by
  rw[ϡ a]; simp_rw[q]; rw[ℳ,MeasureTheory.integral_integral_swap o]
  have w:∫ θ in Ŧ 0 (2*π),∫ tn in Ŧ a1 a2,Φ tn θ ≤ ∫ θ in Ŧ 0 (2*π),Q:=
   MeasureTheory.integral_mono_of_nonneg (Ċ λ θ=>MeasureTheory.setIntegral_nonneg measurableSet_Ioc λ x _=>Ě (by nlinarith[á (𝓚 X (circleMap (3+x*I) R θ))])) (integrable_const Q) (Ċ λ θ=>by have:=k θ; rwa[ϡ a] at this)
  rw[Ή,Real.volume_real_Ioc_of_le  À ,ļ,ĭ] at w
  exact (Û w  À ).trans_eq (by field_simp)
 have E:∑ ρ∈F,(𝒞 ⅈ ρ:ℝ)*(2*η) ≤ ∫ tn in a1..a2,∑ ρ∈F,(𝒞 ⅈ ρ:ℝ)*l ρ tn:=by
  rw[intervalIntegral.integral_finsetSum λ ρ _=>(n ρ).const_mul _]
  refine â λ ρ s8=>?_
  rw[ῧ]; apply Û _  À ; simp only[F,Ć,Z,Ĭ] at s8
  have e:(λ x:ℝ=>l ρ x)=ᾂ (Ĥ (ρ.im-η) (ρ.im+η)) (λ _=>(1:ℝ)):=funext λ x=>by simp only[l,ᾂ,Set.mem_Icc]; congr 1; apply propext; rw[𝒻]; constructor <;> intro h <;> constructor <;> linarith[h.1,h.2]
  rw[e,ϡ a,MeasureTheory.integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,Ή,ĭ,ó]
  have L:=measure_mono (μ:=volume) (show Ŧ (ρ.im-η) (ρ.im+η) ⊆ Ĥ (ρ.im-η) (ρ.im+η) ∩ Ŧ a1 a2 from λ x u=>⟨⟨u.1.le,u.2⟩,⟨by linarith[u.1,s8.2.2.2.1],by linarith[u.2,s8.2.2.2.2]⟩⟩)
  rw[Real.volume_Ioc] at L
  have G:volume (Ĥ (ρ.im-η) (ρ.im+η) ∩ Ŧ a1 a2)≠⊤:=ne_top_of_le_ne_top (by rw[Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono Set.inter_subset_left)
  have:=(ENNReal.ofReal_le_iff_le_toReal G).mp L; rw[Measure.real];exact Á
 have H:∫ tn in a1..a2,∑ ρ∈F,(𝒞 ⅈ ρ:ℝ)*l ρ tn ≤ ((∫ tn in a1..a2,A tn)+(a2-a1)*(2/(X:ℝ)^2))/Ù (R/r):=
  (ἇ a ((IntervalIntegrable.sum F λ ρ _=>(n ρ).const_mul (𝒞 ⅈ ρ:ℝ)).congr λ x _=>by simp[Ὣ]) ((s.add ᾆ).div_const _) M).trans_eq (by rw[ℽ,ℾ s ᾆ,intervalIntegral.integral_const,ĭ])
 rw[ſ]; have S:=E.trans H; rw[ë v] at S;exact Á
end bt.ZD

namespace bt.ZD
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
def 𝓮 (X:ℕ) (Y:ℝ) (s:ℂ):ℂ:=(ⅉ s*𝓶 X s-(s-1))/(s+1)*ü (s^2/(Y:ℂ)^2)
lemma 𝔛 {X:ℕ} {Y:ℝ} {s:ℂ} (a:s≠1):𝓮 X Y s=(s-1)/(s+1)*𝓚 X s*ü (s^2/(Y:ℂ)^2):=by unfold 𝓮 𝓚; rw[bt.abg.𝔑 a]; ring
lemma 𝖂 (X:ℕ) (Y:ℝ) {s:ℂ} (a:-1<s.re):𝒥 ℂ (𝓮 X Y) s:=
 ((((ŷ s).mul (𝕷 X s)).sub (ĥ.sub_const 1)).div (ĥ.add_const 1) λ h=>by have:=ā İ h; simp at this; linarith).mul ((ĥ.pow 2).div_const _).cexp
lemma 𝕶 (Y:ℝ) (s:ℂ):‖ü (s^2/(Y:ℂ)^2)‖=Ú ((s.re^2-s.im^2)/Y^2):=by
 rw[ᾱ]; congr 1; rw[show s^2/(Y:ℂ)^2=s^2*((1/Y^2:ℝ):ℂ) by push_cast; ring,Complex.mul_re,ὕ,Complex.ofReal_im,𝒾,ļ]; simp[sq]; ring
lemma 𝕹 {s:ℂ} (a:0 ≤ s.re):‖s-1‖ ≤ ‖s+1‖:=(ŧ (n:=2) (á _) (á _)  Ã ).mp (by rw[← ἒ,← ἒ,ἑ,ἑ]; simp; nlinarith)
lemma 𝔠 {X:ℕ} {s:ℂ} (a:0 ≤ s.re):‖𝓶 X s‖ ≤ X:=(Ą _ _).trans ((â (g:=λ _=>(1:ℝ)) λ d b=>by
 rw[ã] at b; rw[Ħ,𝓌  Â ,ὐ,č (by linarith[Ł (by exact_mod_cast b.1 : (1:ℝ) ≤ d) a])]
 linarith[show |((ż d:ℤ):ℝ)| ≤ 1 by exact_mod_cast Ὂ,Ł (by exact_mod_cast b.1 : (1:ℝ) ≤ d) a]).trans  Ê )
lemma y2 (X:ℕ) {Y:ℝ} (a:1 ≤ Y):∃ K:ℝ,0 ≤ K∧∀ s:ℂ,1/4 ≤ s.re → s.re ≤ 2 → ‖𝓮 X Y s‖^2 ≤ K*Ú (-(s.im^2/Y^2)):=by
 have l:0<Y:=Á
 obtain ⟨j,k⟩:=(isCompact_Icc.reProdIm isCompact_Icc : IsCompact ((Ĥ (1/4:ℝ) 2) ×ℂ (Ĥ (-1:ℝ) 1))).exists_bound_of_continuousOn λ z 𝓖=>(𝖂 X Y (by linarith[(ᾲ.mp 𝓖).1.1])).continuousAt.continuousWithinAt
 set B:ℝ:=(40*X+1)*Ú (4/Y^2)
 refine ⟨max (j^2*Ú 1) (B^2*(2*Y^4+1)*2),le_max_of_le_left  À ,λ s D E=>?_⟩
 rcases ğ (|s.im|) 1 with d | d
 · have e:=k s (ᾲ.mpr ⟨⟨D,E⟩,𝒻.mp d⟩)
   have n:s.im^2 ≤ 1:=by rw[← 𝓀]; nlinarith[Ė s.im]
   have o:Ú (-1) ≤ Ú (-(s.im^2/Y^2)):=ÿ.mpr (by linarith[show s.im^2/Y^2 ≤ 1 by rw[č  À ]; nlinarith])
   exact (à (á _) e 2).trans ((show j^2=j^2*Ú 1*Ú (-1) by rw[Ļ,← þ]; simp).le.trans ((Û o  À ).trans (ß (ï _ _) (ê _).le)))
 · have p:s≠1:=λ h=>by rw[h] at d; simp at d;exact Á
   set t:=s.im
   have q:0<‖s+1‖:=Ρ.mpr λ h=>by have:=ā İ h; simp at this;exact Á
   have e:‖𝓮 X Y s‖ ≤ (40*X*t^2+1)*Ú ((s.re^2-t^2)/Y^2):=by
    unfold 𝓮; rw[ä,𝕶,Ħ]; apply ß _ (ê _).le; rw[ç q,bt.abg.𝔑 p]
    have f:‖(s-1)*ⅈ s*𝓶 X s-(s-1)‖ ≤ (40*X*t^2+1)*‖s-1‖:=by
     have 𝓖:=𝔍  Á   Á  d.le
     have r:=𝔠 (X:=X) (Á: 0 ≤ s.re)
     have b:=ĺ ((s-1)*ⅈ s*𝓶 X s) (s-1); rw[ä,ä] at b
     have c:=å (Û 𝓖 (á (s-1))) r (á _)  À 
     nlinarith[b,c,á (s-1)]
    exact f.trans (Û (𝕹  Á )  À )
   have u:1 ≤ t^2:=by rw[← 𝓀];exact Å
   have v:Ú ((s.re^2-t^2)/Y^2) ≤ Ú (4/Y^2)*Ú (-(t^2/Y^2)):=by rw[← þ]; exact ÿ.mpr (by rw[(Ä:4/Y^2+-(t^2/Y^2)=(4-t^2)/Y^2)]; exact ĸ  Å   À )
   have w:‖𝓮 X Y s‖ ≤ B*(t^2*Ú (-(t^2/Y^2))):=e.trans ((å (by nlinarith[è (α:=ℝ) X] : 40*X*t^2+1 ≤ (40*X+1)*t^2) v (ê _).le  À ).trans_eq (by dsimp[B]; ring))
   set x:=t^2/Y^2
   have F:t^4*Ú (-x) ≤ 2*Y^4:=by
    have g:x^2 ≤ 2*Ú x:=by have:=Real.quadratic_le_exp_of_nonneg (show 0 ≤ x by dsimp[x]; positivity); nlinarith[show 0 ≤ x by dsimp[x]; positivity]
    have y:x^2*Ú (-x) ≤ 2:=(ß g (ê _).le).trans_eq (by rw[Ļ,ĝ (Ú x),← þ]; simp)
    rw[show t^4=Y^4*x^2 by dsimp[x]; field_simp]; nlinarith[ũ l.le 4]
   have A:(t^2*Ú (-x))^2 ≤ (2*Y^4+1)*2*Ú (-x):=by rw[(Ä:(t^2*Ú (-x))^2=(t^4*Ú (-x))*Ú (-x))]; nlinarith[ê (-x),ũ l.le 4]
   exact (à (á _) w 2).trans ((Ä:(B*(t^2*Ú (-x)))^2=B^2*(t^2*Ú (-x))^2).le.trans ((Û A  À ).trans ((Ä: B^2*((2*Y^4+1)*2*Ú (-x))=B^2*(2*Y^4+1)*2*Ú (-x)).le.trans (ß (Č _ _) (ê _).le))))
lemma z0 {Y:ℝ} (a:0<Y) (c:ℝ) (b:1 ≤ c):∫ t:ℝ,Ú (-(c/Y^2)*t^2) ≤ 2*Y:=by
 rw[integral_gaussian]
 exact (ĵ (by rw[ᾑ,ç  À ]; nlinarith[ἂ,ì Y] : π/(c/Y^2) ≤ (2*Y)^2)).trans_eq (ķ  Á )
lemma 𝔱 (X:ℕ) {Y:ℝ} (a:1 ≤ Y) {σ:ℝ} (c:1/4 ≤ σ) (d:σ ≤ 2):𝒯 (λ t:ℝ=>‖𝓮 X Y ((σ:ℂ)+t*I)‖^2):=by
 obtain ⟨K,g,e⟩:=y2 X a
 have f:0<Y:=Á
 refine Integrable.mono' ((Ἵ (b:=1/Y^2)  À ).const_mul K) (ᾳ (((Ύ.mpr λ t=>(𝖂 X Y  Ì ).continuousAt.comp (show 𝒪 λ t:ℝ=>(σ:ℂ)+t*I by fun_prop).continuousAt).norm).pow 2)) (Ċ λ t=>?_)
 rw[î,ö  À ]
 have h:=e ((σ:ℂ)+t*I)  Ì   Ì 
 rw[show ((σ:ℂ)+t*I).im=t by simp] at h
 exact h.trans_eq (by congr 2; ring)
lemma ah3:∃ K:ℝ,0 ≤ K∧∀ (X:ℕ) (Y:ℝ),1 ≤ X → 6 ≤ Y → 𝓛 (𝓮 X Y) (1/2) ≤ K*((2*Y)^((9:ℝ)/20)*(3*Y*(1+Ù X)+18*X)+Y):=by
 have r:∃ K:ℝ,1 ≤ K∧∀ t:ℝ,‖ⅈ ((1/2:ℂ)+t*I)‖ ≤ K*(|t|+3)^((9:ℝ)/40):=by
  obtain ⟨Z,α⟩:=isCompact_Icc.exists_bound_of_continuousOn (f:=λ t:ℝ=>ⅈ ((1/2:ℂ)+t*I)) (s:=Ĥ (-1024) 1024) λ t _=>
   ((Ἶ λ h=>by have:=ā İ h; simp at this).continuousAt.comp (show 𝒪 λ t:ℝ=>(1/2:ℂ)+t*I by fun_prop).continuousAt).continuousWithinAt
  have k:∀ t:ℝ,1024 ≤ t → ‖ⅈ ((1/2:ℂ)+t*I)‖ ≤ 8000*(|t|+3)^((9:ℝ)/40):=λ t j=>by
   have q:0<t:=Á
   have N:Ù t ≤ 40*t^((1:ℝ)/40):=by have:=Ῑ q.le (Ã:(0:ℝ)<1/40); linarith[(Ä:t^((1:ℝ)/40)/(1/40)=40*t^((1:ℝ)/40))]
   have O:t^((5:ℕ)⁻¹:ℝ)*t^((1:ℝ)/40)=t^((9:ℝ)/40):=by rw[← ù q];exact Ã
   have P:t^((9:ℝ)/40) ≤ (|t|+3)^((9:ℝ)/40):=Ķ q.le (by rw[é q]; linarith)  Ã 
   exact (agn j).trans (((Û N  À ).trans_eq (by rw[← O]; ring)).trans (Û P  Ã ))
  refine ⟨max 8000 (max Z 1),Ê,λ t=>?_⟩
  have u:(1:ℝ) ≤ (|t|+3)^((9:ℝ)/40):=Ł (by linarith[Ė t])  Ã 
  rcases ğ t (-1024) with j | j
  · rw[show (1/2:ℂ)+t*I=Ø ((1/2:ℂ)+((-t:ℝ):ℂ)*I) by apply ϐ <;> simp,riemannZeta_conj,į]
    have:=k (-t)  Á ; rw[ϊ] at this; exact this.trans (ß (ï _ _)  À )
  rcases ğ t 1024 with ht' | ht'
  · exact (α t ⟨j.le,ht'⟩).trans ((le_max_of_le_right (ï _ _)).trans ((ó _).symm.le.trans (Û u  À )))
  · exact (k t ht'.le).trans (ß (ï _ _)  À )
 obtain ⟨c,β,M⟩:=r
 refine ⟨8*Ü π*c^2+4,À,λ X Y ζ γ=>?_⟩
 have v:0<Y:=Á
 set w:ℝ → ℝ:=λ t=>Ú (-(1/Y^2)*t^2)
 set a:ℝ → ℂ:=λ t=>∑ n∈Icc 1 X,((((ż n:ℤ):ℝ)*(1/Ü n):ℝ):ℂ)*𝓴 t n
 have l:∀ t:ℝ,𝓶 X ((1/2:ℂ)+t*I)=a t:=λ t=>Þ rfl λ n e=>by
  rw[ã] at e; rw[Ἂ,𝕩 e.1,show 𝓕 (-𝓓 (t/(2*π)) n)=𝓴 t n by unfold 𝓕 𝓓 𝓴; congr 1; push_cast; field_simp];exact È
 have y:∀ t:ℝ,(|t|+3)^((9:ℝ)/20)*Ú (-(t^2/Y^2)) ≤ (2*Y)^((9:ℝ)/20):=λ t=>by
  have z:Ú (-(t^2/Y^2)) ≤ 1:=ἁ.mpr (by linarith[(À:0 ≤ t^2/Y^2)])
  rcases ğ (|t|) Y with j | j
  · exact (å (Ķ  À   Á   Ã ) z (ê _).le  À ).trans_eq (ó _)
  · set x:=|t|/Y
    have Q:1<x:=by dsimp[x]; rw[Ἅ v];exact Á
    have A:(|t|+3)^((9:ℝ)/20) ≤ (2*Y)^((9:ℝ)/20)*x:=(Ķ  À  (by rw[show 2*Y*x=2*|t| by dsimp[x]; field_simp]; linarith)  Ã ).trans ((ģ  À   Á ).le.trans ((Û (ò Q.le (Ã: (9:ℝ)/20 ≤ 1))  À ).trans_eq (by rw[ō])))
    have B:x*Ú (-(x^2)) ≤ 1:=by rw[ϝ,← Ũ,č (ê _)]; nlinarith[ŀ (x^2)]
    rw[show t^2/Y^2=x^2 by dsimp[x]; rw[Ľ,𝓀]]
    exact ((ß A (ê _).le).trans_eq  Ä ).trans ((Û B  À ).trans_eq (ó _))
 have R:∀ t:ℝ,‖𝓮 X Y ((1/2:ℝ)+t*I)‖^2 ≤ 2*(2*c^2*(2*Y)^((9:ℝ)/20)*(‖a t‖^2*w t))+2*(2*Ú (-(2/Y^2)*t^2)):=λ t=>by
  set s:ℂ:=((1/2:ℝ):ℂ)+t*I
  have S:s≠1:=λ h=>by have:=ā İ h; simp[s] at this
  rw[𝔛 S,ä,ä,𝕶,Ħ]; simp only[s,add_re,ofReal_re,mul_re,I_re,𝒾,ofReal_im,I_im,ļ,Τ,add_im,mul_im,ó,Į]
  have D:‖s-1‖/‖s+1‖ ≤ 1:=by rw[č (Ρ.mpr λ h=>by have:=ā İ h; simp[s] at this; norm_num at this)]; exact 𝕹 (by simp[s])
  have δ:‖𝓚 X s‖^2 ≤ 2*(‖ⅈ s‖^2*‖a t‖^2)+2:=by
   unfold 𝓚; rw[show 𝓶 X s=a t by rw[← l t]; dsimp[s]; congr 1; push_cast; ring]
   have:=ĺ (ⅈ s*a t) 1; rw[ä,𝒽] at this; nlinarith[á (ⅈ s*a t-1),á (ⅈ s),á (a t),ì (‖ⅈ s‖*‖a t‖-1)]
  have E:‖ⅈ s‖^2 ≤ c^2*(|t|+3)^((9:ℝ)/20):=by
   have:=à (á _) (show ‖ⅈ s‖ ≤ c*(|t|+3)^((9:ℝ)/40) by simpa[s] using M t) 2
   rw[Ĉ,← ă ((|t|+3)^((9:ℝ)/40)),← đ  À ] at this; norm_num at this ⊢; exact this
  have T:Ú (((1/2)^2-t^2)/Y^2)^2 ≤ 2*Ú (-(2/Y^2)*t^2):=by
   rw[← Ī,show ((2:ℕ):ℝ)*(((1/2)^2-t^2)/Y^2)=1/(2*Y^2)+(-(2/Y^2)*t^2) by push_cast; field_simp; ring,þ]
   exact ß ((ÿ.mpr (by linarith[ś,show 1/(2*Y^2) ≤ 1/72 by rw[ñ  À   Ã ]; nlinarith])).trans_eq (Ŏ  Ã )) (ê _).le
  have F:Ú (-(2/Y^2)*t^2)=Ú (-(t^2/Y^2))*w t:=by dsimp[w]; rw[← þ]; congr 1; ring
  have u:(‖s-1‖/‖s+1‖*‖𝓚 X s‖*Ú (((1/2)^2-t^2)/Y^2))^2 ≤ ‖𝓚 X s‖^2*Ú (((1/2)^2-t^2)/Y^2)^2:=
   (à  À  (ß (ß D (á _)) (ê _).le) 2).trans_eq  Ä 
  have A:‖𝓚 X s‖^2*Ú (((1/2)^2-t^2)/Y^2)^2 ≤ (2*(c^2*(|t|+3)^((9:ℝ)/20)*‖a t‖^2)+2)*(2*Ú (-(2/Y^2)*t^2)):=
   å (by linarith[ß E (ì ‖a t‖)]) T  À   À 
  have B:2*(2*c^2*(((|t|+3)^((9:ℝ)/20)*Ú (-(t^2/Y^2)))*(‖a t‖^2*w t)))+2*(2*Ú (-(2/Y^2)*t^2)) ≤ 2*(2*c^2*(2*Y)^((9:ℝ)/20)*(‖a t‖^2*w t))+2*(2*Ú (-(2/Y^2)*t^2)):=by
   linarith[Û (ß (y t) (À: (0:ℝ) ≤ ‖a t‖^2*w t)) (À: (0:ℝ) ≤ 2*(2*c^2))]
  exact u.trans (A.trans ((show (2*(c^2*(|t|+3)^((9:ℝ)/20)*‖a t‖^2)+2)*(2*Ú (-(2/Y^2)*t^2))=2*(2*c^2*(((|t|+3)^((9:ℝ)/20)*Ú (-(t^2/Y^2)))*(‖a t‖^2*w t)))+2*(2*Ú (-(2/Y^2)*t^2)) by rw[F]; ring).le.trans B))
 have G:𝒯 (λ t=>‖a t‖^2*w t):=Integrable.mono' ((Ἵ (b:=1/Y^2)  À ).const_mul ((X:ℝ)^2)) (ᾳ (by dsimp[a,w,𝓴]; fun_prop)) (Ċ λ t=>by
  rw[î,ö  À ]; exact ß (à (á _) (by rw[← l t]; exact 𝔠  Ê ) 2)  À )
 have H:∫ t,‖a t‖^2*w t ≤ Ü π*(3*Y*(1+Ù X)+18*X):=(𝕮 (Icc 1 X) (λ _ e=>(ã.mp e).1) (λ n=>((((ż n:ℤ):ℝ)*(1/Ü n):ℝ):ℂ)) γ).trans (Û (by
  refine (â (g:=λ n:ℕ=>3*Y*(1/(n:ℝ))+18) λ n e=>?_).trans (le_of_eq_of_le (by rw[ŉ,← í,ð,ű,ø]) ?_)
  · rw[ã] at e
    have U:(0:ℝ)<n:=É e.1
    rw[ĉ,î,𝓀,Ĉ,Ľ,Ϫ,Ϟ U.le]
    have J:(((ż n:ℤ):ℝ))^2 ≤ 1:=by
     have h':|((ż n:ℤ):ℝ)| ≤ 1:=É (Ὂ (n:=n))
     nlinarith[Ė ((ż n:ℤ):ℝ),𝓀 ((ż n:ℤ):ℝ)]
    exact (ß (ß J  À )  À ).trans_eq (by field_simp)
  · have ε:∑ n∈Icc 1 X,1/(n:ℝ) ≤ 1+Ù X:=by
     rw[show ∑ n∈Icc 1 X,1/(n:ℝ)=((harmonic X:ℚ):ℝ) by rw[harmonic,← Ŭ,ϒ]; push_cast; exact Þ  Ê  λ i _=>by ring]
     exact_mod_cast ῳ X
    simp only[έ]; nlinarith) (Ĵ _))
 set C:=2*c^2*(2*Y)^((9:ℝ)/20)
 have o:𝒯 (λ t=>2*(C*(‖a t‖^2*w t))):=(G.const_mul C).const_mul 2
 have p:𝒯 (λ t:ℝ=>2*(2*Ú (-(2/Y^2)*t^2))):=((Ἵ  À ).const_mul 2).const_mul 2
 have d:∫ t:ℝ,‖𝓮 X Y ((1/2:ℝ)+t*I)‖^2 ≤ ∫ t:ℝ,(2*(C*(‖a t‖^2*w t))+2*(2*Ú (-(2/Y^2)*t^2))):=
  𝓎 (by simpa using 𝔱 X  Á  (σ:=1/2)  Ã   Ã ) (o.add p) R
 rw[𝓏 o p] at d; simp only[ℳ] at d
 rw[show 𝓛 (𝓮 X Y) (1/2)=∫ t:ℝ,‖𝓮 X Y ((1/2:ℝ)+t*I)‖^2 by unfold 𝓛; push_cast; rfl]
 have L:2*(C*∫ t,‖a t‖^2*w t)+2*(2*∫ t:ℝ,Ú (-(2/Y^2)*t^2)) ≤ (4*Ü π*c^2)*((2*Y)^((9:ℝ)/20)*(3*Y*(1+Ù X)+18*X))+8*Y:=
  (Ĝ (Û (Û H  À )  Ã ) (Û (Û (z0 v 2  Ã )  Ã )  Ã )).trans_eq (by dsimp[C]; ring)
 have V:1 ≤ Ü π:=by rw[show (1:ℝ)=Ü 1 by simp]; exact ĵ (Ï ἀ)
 have W:0 ≤ (2*Y)^((9:ℝ)/20)*(3*Y*(1+Ù X)+18*X):=by have:=ῠ X;exact À
 exact d.trans (L.trans (by nlinarith[ß (Å:4*Ü π*c^2 ≤ 8*Ü π*c^2+4) W,ß (Å:8 ≤ 8*Ü π*c^2+4) v.le]))
lemma 𝕚 {X:ℕ} (b:1 ≤ X) {Y:ℝ} (e:6 ≤ Y) {u:ℝ} (d:1<u):
  𝒯 (λ t:ℝ=>‖𝓚 X ((u:ℂ)+t*I)‖^2*Ú (-(1/Y^2)*t^2))∧
  ∫ t:ℝ,‖𝓚 X ((u:ℂ)+t*I)‖^2*Ú (-(1/Y^2)*t^2) ≤ 2*Ü π*(18+3*Y/X)*(1+1/(2*u-2))^4+2:=by
 have M:0<Y:=Á
 have z:(0:ℝ)<X:=É b
 set w:ℝ → ℝ:=λ t=>Ú (-(1/Y^2)*t^2)
 have l:𝒯 w:=Ἵ  À 
 set D:ℕ → ℝ:=λ n=>(n.divisors.card:ℝ)*(n:ℝ)^(-u)
 have q:∀ n,0 ≤ D n:=λ _=>by dsimp[D];exact À
 have g:𝒮 D:=summable_of_sum_range_le q (c:=(1+1/(u-1))^2) λ Z=>by
  rw[ῇ]; rcases ş Z with rfl | tj
  · simp[D];exact À
  rw[Ᾱ tj,show D 0=0 by simp[D],Į]
  exact (ı (λ n f=>by simp only[Ş,ã] at f ⊢; omega) λ _ _ _=>q _).trans (an9 d Z)
 set a:ℕ → ℝ → ℂ:=λ n t=>(𝓵 X n:ℂ)/(n:ℂ)^((u:ℂ)+t*I)
 have K:∀ t:ℝ,𝓚 X ((u:ℂ)+t*I)=∑' n,a n t:=λ t=>𝕥 (by simp; exact d) X
 have j:∀ n t,‖a n t‖ ≤ D n:=λ n t=>by
  rcases ş n with rfl | tj
  · simp[a,D,ὔ (show ((u:ℂ)+t*I)≠0 from λ h=>by have:=ā İ h; simp at this; linarith)]
  · dsimp[a,D]; rw[Ħ,𝓌 tj,ĉ,î,show ((u:ℂ)+t*I).re=u by simp,Ο  À ,← Ũ]; exact ß (𝔤 b tj)  À 
 have A:∀ t:ℝ,‖𝓚 X ((u:ℂ)+t*I)‖ ≤ ∑' n,D n:=λ t=>by
  rw[K]; have L:=ŏ (λ _=>á _) (λ n=>j n t) g; exact (ϧ L).trans (ῤ (λ n=>j n t) L g)
 have N:𝒪 (λ t:ℝ=>𝓚 X ((u:ℂ)+t*I)):=Ύ.mpr λ t=>
  ((𝔮 X (U:=({1}ᶜ:Set ℂ))  Ê ).continuousAt (Ἴ.mem_nhds λ h=>by have:=ā İ h; simp at this; linarith)).comp (show 𝒪 λ t:ℝ=>(u:ℂ)+t*I by fun_prop).continuousAt
 have o:𝒯 (λ t:ℝ=>‖𝓚 X ((u:ℂ)+t*I)‖^2*w t):=Integrable.mono' (l.const_mul ((∑' n,D n)^2))
  ((N.norm.pow 2).mul (by dsimp[w]; fun_prop)).aestronglyMeasurable (Ċ λ t=>by rw[î,ö (by dsimp[w]; positivity)]; exact ß (à (á _) (A t) 2) (by dsimp[w]; positivity))
 refine ⟨o,?_⟩
 set ε:ℝ:=1/(2*Y)
 obtain ⟨Z,α⟩:=((tendsto_sum_nat_add D).eventually (Iic_mem_nhds (À:0<ε))).exists
 set P:ℝ → ℂ:=λ t=>∑ n∈Ico 1 Z,((𝓵 X n*(n:ℝ)^(-u):ℝ):ℂ)*𝓴 t n
 have B:∀ t:ℝ,P t=∑ n∈ħ Z,a n t:=λ t=>by
  rw[ῇ]; rcases ş Z with rfl | tj
  · simp[P]
  rw[Ᾱ tj,show a 0 t=0 by simp[a,ὔ (show ((u:ℂ)+t*I)≠0 from λ h=>by have:=ā İ h; simp at this; linarith)],Į]
  refine Þ rfl λ n f=>?_
  have E:1 ≤ n:=(Ş.mp f).1
  have p:(0:ℝ)<n:=É E
  have r:(n:ℂ)≠0:=É p.ne'
  have F:1/(n:ℂ)^((u:ℂ)+t*I)=(((n:ℝ)^(-u):ℝ):ℂ)*𝓴 t n:=by
   rw[ž _ _ r,show (n:ℂ)^(u:ℂ)=(((n:ℝ)^u:ℝ):ℂ) by rw[ἔ p.le]; push_cast; rfl,show (n:ℂ)^((t:ℂ)*I)=ü (((t*Ù n:ℝ):ℂ)*I) by rw[Ϭ r,show (n:ℂ)=((n:ℝ):ℂ) by simp,← ϭ p.le]; congr 1; push_cast; ring,Ο p.le]
   unfold 𝓴; rw[neg_mul,Complex.exp_neg]; push_cast; field_simp[show ((((n:ℝ)^u:ℝ)):ℂ)≠0 by exact_mod_cast (Ų p u).ne']
  dsimp[a]; rw[Ἂ,F];exact È
 have O:∀ t:ℝ,‖𝓚 X ((u:ℂ)+t*I)-P t‖ ≤ ε:=λ t=>by
  have G:=(ŏ (λ _=>á _) (λ n=>j n t) g).of_norm
  rw[K,B,← G.sum_add_tsum_nat_add Z,ᾅ]
  have s:=ŏ (λ _=>á _) (λ k=>j (k+Z) t) ((Ϧ Z).mpr g)
  exact (ϧ s).trans ((s.tsum_le_tsum (λ k=>j (k+Z) t) ((Ϧ Z).mpr g)).trans α)
 have H:∑ n∈Ico 1 Z,‖((𝓵 X n*(n:ℝ)^(-u):ℝ):ℂ)‖^2*(3*Y+18*n) ≤ (18+3*Y/X)*(1+1/(2*u-2))^4:=by
  have Q:∀ n∈Ico 1 Z,‖((𝓵 X n*(n:ℝ)^(-u):ℝ):ℂ)‖^2*(3*Y+18*n) ≤ (18+3*Y/X)*((n.divisors.card:ℝ)^2*(n:ℝ)^(-(2*u-1))):=λ n f=>by
   rw[Ş] at f
   have p:(0:ℝ)<n:=É f.1
   rw[ĉ,î,𝓀,Ĉ]
   by_cases hnX:n ≤ X
   · rw[𝔧 f.1 hnX]; simp;exact À
   push Not at hnX
   have J:𝓵 X n^2 ≤ (n.divisors.card:ℝ)^2:=by rw[← 𝓀]; exact à (Ė _) (𝔤 b f.1) 2
   have v:((n:ℝ)^(-u))^2=(n:ℝ)^(-(2*u-1))*(n:ℝ)⁻¹:=by rw[← ă,← đ p.le,← ᾀ,← ù p]; congr 1;exact È
   have x:(n:ℝ)⁻¹*(3*Y+18*n) ≤ 18+3*Y/X:=by rw[show (n:ℝ)⁻¹*(3*Y+18*n)=3*Y/n+18 by field_simp]; linarith[Ĺ (À:0 ≤ 3*Y) z (show (X:ℝ) ≤ n by exact_mod_cast hnX.le)]
   exact ((by rw[v]; ring : 𝓵 X n^2*((n:ℝ)^(-u))^2*(3*Y+18*n)=𝓵 X n^2*(n:ℝ)^(-(2*u-1))*((n:ℝ)⁻¹*(3*Y+18*n))).le.trans (å (ß J  À ) x  À   À )).trans_eq  Ä 
  refine (â Q).trans (by rw[← í]; exact Û ((ı (t:=Icc 1 Z) (λ n f=>by simp only[Ş,ã] at f ⊢; omega) λ _ _ _=>À).trans (by simpa[(Ä:2*u-1-1=2*u-2)] using ai1 (σ:=2*u-1)  Á  Z))  À )
 have y:𝒯 (λ t=>‖P t‖^2*w t):=Integrable.mono' (l.const_mul ((∑ n∈Ico 1 Z,‖((𝓵 X n*(n:ℝ)^(-u):ℝ):ℂ)‖)^2))
  (((show 𝒪 P by dsimp[P,𝓴]; fun_prop).norm.pow 2).mul (by dsimp[w]; fun_prop)).aestronglyMeasurable (Ċ λ t=>by
   rw[î,ö (by dsimp[w]; positivity)]
   exact ß (à (á _) ((Ą _ _).trans (â λ n _=>by rw[ä,show ‖𝓴 t n‖=1 by unfold 𝓴; rw[← ofReal_neg]; exact Ὅ _,ó])) 2) (by dsimp[w]; positivity))
 have R:∫ t:ℝ,‖𝓚 X ((u:ℂ)+t*I)‖^2*w t ≤ ∫ t:ℝ,(2*(‖P t‖^2*w t)+2*ε^2*w t):=𝓎 o ((y.const_mul 2).add (l.const_mul (2*ε^2))) λ t=>by
  have β:‖𝓚 X ((u:ℂ)+t*I)‖ ≤ ‖P t‖+ε:=by linarith[norm_le_insert' (𝓚 X ((u:ℂ)+t*I)) (P t),O t]
  have S:0 ≤ w t:=by dsimp[w];exact À
  have γ:‖𝓚 X ((u:ℂ)+t*I)‖^2 ≤ 2*‖P t‖^2+2*ε^2:=by nlinarith[á (𝓚 X ((u:ℂ)+t*I)),á (P t),ì (‖P t‖-ε)]
  exact Å
 rw[𝓏 (y.const_mul 2) (l.const_mul (2*ε^2)),ℳ,ℳ] at R
 have T:∫ t,‖P t‖^2*w t ≤ Ü π*((18+3*Y/X)*(1+1/(2*u-2))^4):=(𝕮 (Ico 1 Z) (λ _ f=>(Ş.mp f).1) (λ n=>((𝓵 X n*(n:ℝ)^(-u):ℝ):ℂ)) e).trans (Û H (Ĵ _))
 have V:∫ t:ℝ,w t ≤ 2*Y:=by simpa[w] using z0 M 1 𝒹
 have W:2*ε^2*(2*Y) ≤ 1:=by dsimp[ε]; field_simp;exact Å
 nlinarith[(À:0 ≤ 2*ε^2)]
lemma 𝕿 {T:ℝ} (a:1<T):T^(1/Ù T)=Ú 1:=by rw[Ś  Á ]; congr 1; have:Ù T≠0:=(Ξ a).ne'; field_simp
lemma 𝔰 {T:ℝ} (a:Ú 8 ≤ T):2980 ≤ T∧8 ≤ Ù T:=
 ⟨((Ã: (2980:ℝ) ≤ 2.7182818283^8).trans ((à  Ã  Ἰ.le 8).trans_eq (by rw[← Ī]; norm_num))).trans a,by rw[← Ϝ 8]; exact õ (ê 8) a⟩
set_option maxHeartbeats 2000000 in
lemma akp:∃ C0:ℝ,0<C0∧∀ T:ℝ,Ú 8 ≤ T → ∀ u t1 t2:ℝ,1/2 ≤ u → u ≤ 6 → t1 ≤ t2 → (6 ≤ t1∨t2 ≤ -6) → -(T+4) ≤ t1 → t2 ≤ T+4 →
  ∫ t in t1..t2,‖𝓚 ⌈T⌉₊ ((u:ℂ)+t*I)‖^2 ≤ C0*Ù T^4*max 1 (T^((29:ℝ)/10*(1-u))):=by
 obtain ⟨K1,η,θ⟩:=ah3
 set M:ℝ:=110*K1+197
 refine ⟨15*Ú 3*M+300,À,λ T hT u t1 t2 x8 hu2 c y8 κ k=>?_⟩
 obtain ⟨hT1,hL8⟩:=𝔰 hT
 set L:=Ù T
 set X:ℕ:=⌈T⌉₊
 set Y:ℝ:=T+10
 have w:0<T:=Á
 have ξ:(T:ℝ) ≤ X:=ĳ T
 have F:1 ≤ X:=by exact_mod_cast (Á:(1:ℝ) ≤ X)
 have f:6 ≤ Y:=by dsimp[Y];exact Á
 have xd:0<Y:=Á
 have ν:0<L:=Á
 have g:∀ t∈ϟ t1 t2,6 ≤ |t|∧|t| ≤ T+4:=λ t e=>by
  rw[ť c] at e
  rcases y8 with h | h
  · rw[é (Ï e.1)]; exact ⟨by linarith[e.1],by linarith[e.2]⟩
  · rw[Ő (Ï e.2)]; exact ⟨by linarith[e.2],by linarith[e.1]⟩
 have x:𝒰 (λ t:ℝ=>‖𝓚 X ((u:ℂ)+t*I)‖^2) volume t1 t2:=
  (((𝔮 X (U:=({1}ᶜ:Set ℂ))  Ê ).comp (show 𝒪 λ t:ℝ=>(u:ℂ)+t*I by fun_prop).continuousOn λ t e h=>by
    have:=ā Complex.im h; simp at this
    have:=(g t e).1; rw[‹t=0›] at this; simp at this; linarith).norm.pow 2).intervalIntegrable
 have ρ:3*Y/X ≤ 6:=by rw[ç  Á ]; dsimp[Y];exact Á
 have τ:Ü π ≤ 2:=by rw[show (2:ℝ)=Ü 4 by rw[(Ã:(4:ℝ)=2^2),ķ  Ã ]]; exact ĵ (Ï ἂ)
 rcases ğ (1+1/L) u with r | r
 · obtain ⟨d,v⟩:=𝕚 (u:=u) F f (by linarith[(À:0<1/L)])
   have j:∫ t in t1..t2,‖𝓚 X ((u:ℂ)+t*I)‖^2 ≤ 3*∫ t:ℝ,‖𝓚 X ((u:ℂ)+t*I)‖^2*Ú (-(1/Y^2)*t^2):=
    (ἇ c x (d.const_mul 3).intervalIntegrable λ t e=>by
     have h:=g t (by rw[ť c]; exact e)
     have k:t^2 ≤ Y^2:=by rw[← 𝓀]; exact à (Ė _) (by dsimp[Y]; linarith[h.2]) 2
     have hw:Ú (-1) ≤ Ú (-(1/Y^2)*t^2):=ÿ.mpr (by rw[(Ä:-(1/Y^2)*t^2=-(t^2/Y^2))]; linarith[show t^2/Y^2 ≤ 1 by rw[č  À ]; exact k])
     have he:1 ≤ 3*Ú (-1):=by rw[ϝ,← Ũ,ë (ê 1)]; linarith[Ϲ]
     nlinarith[ì ‖𝓚 X ((u:ℂ)+t*I)‖]).trans (by rw[ϡ c,← ℳ]; exact setIntegral_le_integral (d.const_mul 3) (Ċ λ _=>À))
   have G:0<2*u-2:=by linarith[(À:0<1/L)]
   have hq:1/(2*u-2) ≤ L/2:=by
    rw[ç G]
    have H:2/L ≤ 2*u-2:=by
     have l:1/L ≤ u-1:=Á
     rw[ç ν] at l ⊢;exact Å
    exact (show (1:ℝ)=L/2*(2/L) by field_simp).le.trans (Û H  À )
   have y:(1+1/(2*u-2))^4 ≤ L^4:=à  À   Á  4
   have J:2*Ü π*(18+3*Y/X)*(1+1/(2*u-2))^4+2 ≤ 98*L^4:=by
    have l:1 ≤ L^4:=ĕ  Á 
    have:2*Ü π*(18+3*Y/X) ≤ 2*2*24:=by nlinarith[Ĵ π,(À:0 ≤ 3*Y/X)]
    nlinarith[Ĵ π,(À:0 ≤ 3*Y/X),show 0 ≤ (1+1/(2*u-2))^4 by positivity]
   have φ:0 ≤ 15*Ú 3*M:=À
   nlinarith[j,v,J,ï 1 (T^((29:ℝ)/10*(1-u))),(À:(0:ℝ) ≤ L^4),Û (ï 1 (T^((29:ℝ)/10*(1-u)))) (À:0 ≤ L^4)]
 · set b:=1+1/L
   have K:1<b:=by dsimp[b]; linarith[(À:0<1/L)]
   have χ:b ≤ 9/8:=by dsimp[b]; linarith[show 1/L ≤ 1/8 by rw[ñ ν  Ã ]; linarith]
   obtain ⟨K0,_,ι⟩:=y2 X (Á: (1:ℝ) ≤ Y)
   have N:=ahw (𝓮 X Y) (a:=1/2) (b:=b) (δ:=1/8) (M:=Ü K0)  Á   Ã  (λ s hs=>(𝖂 X Y (Ï hs.1)).differentiableWithinAt)
    (λ s B D=>Ἱ ((ι s  Á   Á ).trans (by nlinarith[ἁ.mpr (by linarith[(À:0 ≤ s.im^2/Y^2)] : -(s.im^2/Y^2) ≤ 0)])))
    (by simpa using 𝔱 X (Á: (1:ℝ) ≤ Y) (σ:=1/2)  Ã   Ã ) (𝔱 X (Á: (1:ℝ) ≤ Y)  Á   Á ) x8 r.le (T+4)
   have ψ:𝓛 (𝓮 X Y) (1/2) ≤ M*T^((29:ℝ)/20)*L^4:=by
    have ω:(X:ℝ)<T+1:=Ō w.le
    have a0s:Ù X ≤ 2*L:=((õ  Á  (Å: (X:ℝ) ≤ T^2)).trans_eq (by rw[Ā]; push_cast; ring))
    have hP:(2*Y)^((9:ℝ)/20) ≤ 2*T^((9:ℝ)/20):=(Ķ  À  (by dsimp[Y]; linarith : 2*Y ≤ 4*T)  Ã ).trans ((ģ  Ã  w.le).le.trans (ß ((ò  Ã  (Ã: (9:ℝ)/20 ≤ 1/2)).trans_eq (by rw[(Ã:(4:ℝ)=2^(2:ℝ)),← đ  Ã ]; norm_num))  À ))
    have hTT:T^((9:ℝ)/20)*T=T^((29:ℝ)/20):=by rw[← Real.rpow_add_one w.ne'];exact Ã
    have O:(2*Y)^((9:ℝ)/20)*(3*Y*(1+Ù X)+18*X)+Y ≤ 110*T^((29:ℝ)/20)*L^4:=by
     have hS:3*Y*(1+Ù X)+18*X ≤ 54*T*L:=by dsimp[Y]; nlinarith[ῠ X]
     have B:=Ĝ (å hP hS  À   À ) (show Y ≤ 2*T by dsimp[Y]; linarith)
     have a4z:T ≤ T^((29:ℝ)/20):=(ō T).symm.le.trans (ò  Á   Ã )
     have P:L ≤ L^4:=by nlinarith[ĕ (Á:(1:ℝ) ≤ L) (n:=3)]
     have D:110*T^((29:ℝ)/20)*L ≤ 110*T^((29:ℝ)/20)*L^4:=Û P  À 
     nlinarith[(Ä:2*T^((9:ℝ)/20)*(54*T*L)=108*(T^((9:ℝ)/20)*T)*L)]
    exact (θ X Y F f).trans ((Û O η).trans (by dsimp[M]; nlinarith[(À:0 ≤ T^((29:ℝ)/20)*L^4)]))
   have Q:𝓛 (𝓮 X Y) b ≤ M*L^4:=by
    obtain ⟨d,v⟩:=𝕚 F f K
    have R:𝓛 (𝓮 X Y) b ≤ 2*(2*Ü π*(18+3*Y/X)*(1+1/(2*b-2))^4+2):=by
     unfold 𝓛; refine (𝓎 (𝔱 X  Á   Á   Á ) (d.const_mul 2) λ t=>?_).trans (by rw[ℳ]; exact Û v  Ã )
     set s:ℂ:=(b:ℂ)+t*I
     have S:s≠1:=λ h=>by have:=ā İ h; simp[s] at this;exact Á
     rw[𝔛 S,ä,ä,𝕶,Ħ]; simp only[s,add_re,ofReal_re,mul_re,I_re,𝒾,ofReal_im,I_im,ļ,Τ,add_im,mul_im,ó,Į]
     have o:‖s-1‖/‖s+1‖ ≤ 1:=by rw[č (Ρ.mpr λ h=>by have:=ā İ h; simp[s] at this; linarith)]; exact 𝕹 (by simp[s]; linarith)
     have V:Ú ((b^2-t^2)/Y^2)^2 ≤ 2*Ú (-(1/Y^2)*t^2):=by
      rw[← Ī,show ((2:ℕ):ℝ)*((b^2-t^2)/Y^2)=2*b^2/Y^2+(-(1/Y^2)*t^2+-(t^2/Y^2)) by push_cast; field_simp; ring,þ,þ]
      have B:Ú (2*b^2/Y^2) ≤ 2:=(ÿ.mpr (by linarith[ś,show 2*b^2/Y^2 ≤ 8/36 by rw[ñ  À   Ã ]; nlinarith])).trans_eq (Ŏ  Ã )
      have D:Ú (-(t^2/Y^2)) ≤ 1:=ἁ.mpr (by linarith[(À:0 ≤ t^2/Y^2)])
      exact (å B (by nlinarith[ê (-(1/Y^2)*t^2)] : Ú (-(1/Y^2)*t^2)*Ú (-(t^2/Y^2)) ≤ Ú (-(1/Y^2)*t^2))  À   Ã ).trans_eq  Ä 
     exact ((à  À  (ß (ß o (á _)) (ê _).le) 2).trans_eq  Ä ).trans ((Û V (ì _)).trans_eq  Ä )
    refine R.trans ?_; rw[show 1/(2*b-2)=L/2 by dsimp[b]; field_simp; ring]
    have y:(1+L/2)^4 ≤ L^4:=à  À   Á  4
    have l:1 ≤ L^4:=ĕ  Á 
    have W:2*Ü π*(18+3*Y/X) ≤ 2*2*24:=å  Á   Á   À   Ã 
    have hAQ:=å W y  À   Ã ; dsimp[M];exact Å
   have Z:𝓛 (𝓮 X Y) (1/2)^((b-u)/(b-1/2))*𝓛 (𝓮 X Y) b^((u-1/2)/(b-1/2)) ≤ Ú 3*M*L^4*T^((29:ℝ)/10*(1-u)):=by
    set θ1:=(b-u)/(b-1/2)
    set θ2:=(u-1/2)/(b-1/2)
    have E:0<b-1/2:=Á
    have α:0 ≤ θ1:=ė  Á  E.le
    have β:0 ≤ θ2:=ė  Á  E.le
    have z:θ1+θ2=1:=by dsimp[θ1,θ2]; rw[← add_div,(Ä:b-u+(u-1/2)=b-1/2),div_self E.ne']
    have p:0<M*L^4:=À
    have W:𝓛 (𝓮 X Y) (1/2)^θ1 ≤ (M*L^4)^θ1*(T^((29:ℝ)/20))^θ1:=by rw[← ģ p.le  À ]; exact Ķ (𝓐 λ _=>ì _) (by linarith[(Ä:M*T^((29:ℝ)/20)*L^4=M*L^4*T^((29:ℝ)/20))]) α
    have hB:𝓛 (𝓮 X Y) b^θ2 ≤ (M*L^4)^θ2:=Ķ (𝓐 λ _=>ì _) Q β
    have γ:θ1 ≤ 2*(1-u)+2/L:=by
     dsimp[θ1]; rw[ç E]
     have:=ô (show 0 ≤ 1-u+1/L by dsimp[b] at r; linarith) (À:0 ≤ 2/L)
     rw[show (2*(1-u)+2/L)*(b-1/2)=(1-u+1/L)+(1-u+1/L)*(2/L) by dsimp[b]; ring,show b-u=1-u+1/L by dsimp[b]; ring];exact Á
    have ε:(T^((29:ℝ)/20))^θ1 ≤ Ú 3*T^((29:ℝ)/10*(1-u)):=by
     rw[← đ w.le]; refine (ò  Á  (show (29:ℝ)/20*θ1 ≤ (29:ℝ)/10*(1-u)+(29/10)*(1/L) by linarith[Û γ (Ã: (0:ℝ) ≤ 29/20),(Ä:(29:ℝ)/20*(2*(1-u)+2/L)=29/10*(1-u)+29/10*(1/L))])).trans ?_
     rw[ù w,show T^((29:ℝ)/10*(1/L))=(T^(1/L))^((29:ℝ)/10) by rw[← đ w.le]; ring_nf]; dsimp[L]; rw[𝕿  Á ,Real.exp_one_rpow]
     exact (Û (ÿ.mpr (Ã: (29:ℝ)/10 ≤ 3)) (À: 0 ≤ T^((29:ℝ)/10*(1-u)))).trans_eq  Ä 
    exact (å W hB (ě (𝓐 λ _=>ì _) _)  À ).trans ((show (M*L^4)^θ1*(T^((29:ℝ)/20))^θ1*(M*L^4)^θ2=M*L^4*(T^((29:ℝ)/20))^θ1 by rw[show (M*L^4)^θ1*(T^((29:ℝ)/20))^θ1*(M*L^4)^θ2=(M*L^4)^(θ1+θ2)*(T^((29:ℝ)/20))^θ1 by rw[ù p]; ring,z,ō]).le.trans ((Û ε p.le).trans_eq  Ä ))
   have A:=𝔱 X (Á: (1:ℝ) ≤ Y) (Á: 1/4 ≤ u) (Á: u ≤ 2)
   have j:∫ t in t1..t2,‖𝓚 X ((u:ℂ)+t*I)‖^2 ≤ 15*∫ t in Ĥ (-(T+4)) (T+4),‖𝓮 X Y ((u:ℂ)+t*I)‖^2:=
    (ἇ c x (A.const_mul 15).intervalIntegrable λ t e=>by
     have h:=g t (by rw[ť c]; exact e)
     set s:ℂ:=(u:ℂ)+t*I
     have S:s≠1:=λ h'=>by have:=ā Complex.im h'; simp[s] at this; rw[‹t=0›] at h; simp at h;exact Á
     rw[𝔛 S,ä,ä,𝕶,Ħ]
     have um:6 ≤ ‖s-1‖:=by have:=Ę (s-1); simp[s] at this; linarith[h.1]
     have ζ:0<‖s+1‖:=Ń  Á  ((𝕹 (by simp[s]; linarith)).trans' um)
     have o:3/4 ≤ ‖s-1‖/‖s+1‖:=by rw[ë ζ]; have D:‖s+1‖ ≤ ‖s-1‖+2:=(Ä:s+1=(s-1)+2) ▸ (Ē (s-1) 2).trans_eq  Ê ;exact Á
     have hs2:s.im^2 ≤ Y^2:=by simp[s]; rw[← 𝓀]; exact à (Ė _) (by dsimp[Y]; linarith[h.2]) 2
     have V:Ú (-1) ≤ Ú ((s.re^2-s.im^2)/Y^2):=ÿ.mpr (by rw[ë  À ]; nlinarith[ì s.re])
     set q:=‖s-1‖/‖s+1‖*Ú ((s.re^2-s.im^2)/Y^2)
     have hq2:1 ≤ 15*q^2:=by
      have B:=à  À  (å o V (ê _).le  À ) 2
      have D:1 ≤ 15*(3/4*Ú (-1))^2:=by rw[ϝ,← ń,show 15*(3/4*(1/Ú 1))^2=135/16/Ú 1^2 by field_simp; ring,ë  À ]; nlinarith[Ϲ,ê 1]
      exact Á
     nlinarith[ì ‖𝓚 X s‖,show (‖s-1‖/‖s+1‖*‖𝓚 X s‖*Ú ((s.re^2-s.im^2)/Y^2))^2=q^2*‖𝓚 X s‖^2 by dsimp[q]; ring]).trans
      (by rw[ῧ,ϡ c]; exact Û (setIntegral_mono_set A.integrableOn (Ċ λ _=>ì _) (ᾃ.trans (Set.Icc_subset_Icc κ k)).eventuallyLE)  Ã )
   have h3:=j.trans ((Û N  Ã ).trans (Û Z  Ã ))
   have:0 ≤ (300:ℝ)*L^4*max 1 (T^((29:ℝ)/10*(1-u))):=À
   nlinarith[Û (Č 1 (T^((29:ℝ)/10*(1-u)))) (À:0 ≤ Ú 3*M*L^4)]
lemma 𝖁 {S S':Set ℂ} (a:S'.Finite) (h:S ⊆ S'):∑ᶠ ρ∈S,(𝒞 ⅈ ρ:ℝ) ≤ ∑ᶠ ρ∈S',(𝒞 ⅈ ρ:ℝ):=by
 rw[Ŷ _ (a.subset h),Ŷ _ a]; exact ı (λ x b=>(Ć _).mpr (h ((Ć _).mp b))) λ _ _ _=>by positivity
lemma 𝕸 (σ a1 a2:ℝ):{ρ:ℂ | ⅈ ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1 ≤ ρ.im∧ρ.im ≤ a2}.Finite:=
 ((𝓆 (0:ℂ) (|a1|+|a2|+2)).inter_riemannZetaZeros_finite).subset λ ρ ⟨h0,_,tu,adr,ahn⟩=>⟨by
  rw[ῐ,ᾐ]
  have:ρ.re<1:=by by_contra h'; exact ł (𝓁.mp h') h0
  have:=ύ ρ; rw[é tu] at this
  have:|ρ.im| ≤ |a1|+|a2|:=𝒻.mpr ⟨by linarith[ᾢ a1,Ė a2],by linarith[ό a2,Ė a1]⟩
  linarith,h0⟩
lemma 𝔐 (σ T:ℝ):{ρ:ℂ | ⅈ ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T}.Finite:=
 (𝕸 σ (-T) T).subset λ ρ ⟨h0,h1,h2,h3⟩=>⟨h0,h1,h2,by linarith[ᾢ ρ.im],by linarith[ό ρ.im]⟩
lemma 𝔭 {F:ℿ ℂ} {S':Set ℂ} (a:S'.Finite) (h:∀ ρ∈F,ρ∈S'):∑ ρ∈F,(𝒞 ⅈ ρ:ℝ) ≤ ∑ᶠ ρ∈S',(𝒞 ⅈ ρ:ℝ):=by
 rw[Ŷ _ a]; exact ı (λ x b=>(Ć _).mpr (h x b)) λ _ _ _=>by positivity
def 𝓙 (s:ℂ):ℂ:=s*(s-1)*𝒜 s+1
lemma 𝓥 {s:ℂ} (b:s≠0) (a:s≠1):𝓙 s=s*(s-1)*ⅎ s:=by
 have:1-s≠0:=ć.mpr (Ϛ a)
 have:s-1≠0:=ć.mpr a; unfold 𝓙; rw[completedRiemannZeta_eq];exact Ç
lemma 𝓫 {z:ℂ} (a:0<z.re) (b:z.re<1):𝒟 ⅈ z=𝒟 𝓙 z:=by
 have c:z≠0:=λ h=>by rw[h] at a; simp at a
 have d:z≠1:=λ h=>by rw[h] at b; simp at b
 let g:ℂ → ℂ:=λ s=>(s*(s-1))⁻¹*(Gammaℝ s)⁻¹
 have e:ⅈ =ᶠ[nhds z] g*𝓙:=by
  filter_upwards[(isOpen_ne.inter isOpen_ne).mem_nhds ⟨c,d⟩] with s hs
  simp only[Pi.mul_apply,g,𝓊 hs.1,𝓥 hs.1 hs.2]
  have f:s*(s-1)≠0:=ϋ hs.1 (ć.mpr hs.2)
  rw[ĝ ((s*(s-1))⁻¹),Ļ,← Ļ ((s*(s-1))⁻¹),inv_mul_cancel₀ f,Ġ,Ũ,ĝ]
 have k:AnalyticAt ℂ g z:=((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).inv (ϋ c (ć.mpr d))).mul (differentiable_Gammaℝ_inv.analyticAt z)
 have j:g z≠0:=ϋ (inv_ne_zero (ϋ c (ć.mpr d))) (inv_ne_zero (𝓈 a))
 rw[analyticOrderAt_congr e,ᾔ k ((show 𝒦 ℂ 𝓙 by unfold 𝓙; have:=differentiable_completedZeta₀; fun_prop).analyticAt z),ϥ.mpr (Or.inr j),Į]
lemma 𝕓:∃ Ct:ℝ,0<Ct∧∀ T:ℝ,Ú 8 ≤ T → ∑ᶠ ρ∈{ρ:ℂ | ⅈ ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},(𝒞 ⅈ ρ:ℝ) ≤ Ct*T*Ù T:=by
 have o:𝒦 ℂ 𝓙:=by unfold 𝓙; have:=differentiable_completedZeta₀;exact Í
 have d:∀ {ρ:ℂ},0<ρ.re → ρ.re<1 → 𝒞 ⅈ (1-ρ)=𝒞 ⅈ ρ:=λ {ρ} h0 A=>by
  have q:∀ s,𝓙 (1-s)=𝓙 s:=λ s=>by
   by_cases h0':s=0
   · subst h0'; simp[𝓙]
   by_cases h1':s=1
   · subst h1'; simp[𝓙]
   rw[𝓥 (ć.mpr (Ϛ h1')) (λ h=>h0' (by linear_combination -h)),𝓥 h0' h1',𝓉]; ring
  have e:𝒟 𝓙 ρ≠⊤:=AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U:=Set.univ) (λ z _=>o.analyticAt z) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ ρ) (by rw[ϥ.mpr (Or.inr (by simp[𝓙]))]; simp)
  obtain ⟨n,ξ⟩:∃ n:ℕ,𝒟 𝓙 ρ=n:=⟨𝒞 𝓙 ρ,(ὰ e).symm⟩
  obtain ⟨σ,δ,ε,G⟩:=(o.analyticAt ρ).analyticOrderAt_eq_natCast.mp ξ
  have hev':𝓙 =ᶠ[nhds (1-ρ)] λ s=>(s-(1-ρ))^n•((-1:ℂ)^n*σ (1-s)):=by
   filter_upwards[(show 𝒶 (λ s:ℂ=>1-s) (nhds (1-ρ)) (nhds ρ) by simpa[sub_sub_cancel] using (show ContinuousAt (λ s:ℂ=>1-s) (1-ρ) by fun_prop).tendsto).eventually G] with s hs
   rw[← q s,hs]; simp only[ĭ]; rw[(Ä:1-s-ρ=-(s-(1-ρ))),neg_eq_neg_one_mul,Ĉ]; ring
  have hord':𝒟 𝓙 (1-ρ)=n:=(o.analyticAt (1-ρ)).analyticOrderAt_eq_natCast.mpr ⟨_,analyticAt_const.mul ((by simpa[sub_sub_cancel] using δ : AnalyticAt ℂ σ (1-(1-ρ))).comp (analyticAt_const.sub analyticAt_id)),by simp[ε],hev'⟩
  have j:𝒟 ⅈ (1-ρ)=𝒟 ⅈ ρ:=by rw[𝓫  Ì   Ì ,𝓫 h0 A,hord',ξ]
  simp only[𝒞,j]
 set H:=∑ᶠ ρ∈{ρ:ℂ | ⅈ ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ 5},(𝒞 ⅈ ρ:ℝ)
 have J:0 ≤ H:=ź λ _=>ź λ _=>by positivity
 refine ⟨H+400,À,λ T hT=>?_⟩
 obtain ⟨ζ,E⟩:=𝔰 hT
 set L:=Ù T
 have τ:0<T:=Á
 set S:={ρ:ℂ | ⅈ ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T}
 have u:S.Finite:=𝔐 0 T
 set F:=u.toFinset
 rw[Ŷ _ u,← Ů F (λ ρ=>|ρ.im|<5)]
 have K:∑ ρ∈F.filter (λ ρ=>|ρ.im|<5),(𝒞 ⅈ ρ:ℝ) ≤ H:=
  𝔭 (𝔐 0 5) λ ρ s8=>by simp only[Ý,F,Ć,S,Ĭ] at s8; exact ⟨s8.1.1,s8.1.2.1,s8.1.2.2.1,s8.2.le⟩
 set F':=F.filter (λ ρ=>¬ |ρ.im|<5)
 have l:∑ ρ∈F',(𝒞 ⅈ ρ:ℝ) ≤ 2*∑ ρ∈F'.filter (λ ρ=>1/2 ≤ ρ.re),(𝒞 ⅈ ρ:ℝ):=by
  rw[← Ů F' (λ ρ=>1/2 ≤ ρ.re)]
  have φ:∑ ρ∈F'.filter (λ ρ=>¬ 1/2 ≤ ρ.re),(𝒞 ⅈ ρ:ℝ) ≤ ∑ ρ∈F'.filter (λ ρ=>1/2 ≤ ρ.re),(𝒞 ⅈ ρ:ℝ):=by
   have v:∀ ρ∈F'.filter (λ ρ=>¬ 1/2 ≤ ρ.re),1-ρ∈F'.filter (λ ρ=>1/2 ≤ ρ.re):=λ ρ hρ=>by
    simp only[Ý,F',F,Ć,S,Ĭ] at hρ ⊢
    have ι:ρ.re<1:=by by_contra h; exact ł (𝓁.mp h) hρ.1.1.1
    have w:ρ≠0:=λ h=>by rw[h] at hρ; simp at hρ
    have x:1-ρ≠0:=λ h=>by have:=ā İ h; simp at this;exact Á
    have hΛ:ⅎ ρ=0:=by have:=hρ.1.1.1; rw[𝓊 w,div_eq_zero_iff] at this; exact this.resolve_right (𝓈 hρ.1.1.2.2.1)
    exact ⟨⟨⟨by rw[𝓊 x,𝓉,hΛ,𝓅],by simp; linarith,by simp; linarith,by simpa using hρ.1.1.2.2.2⟩,by simpa using hρ.1.2⟩,by simp; linarith⟩
   rw[Þ (g:=λ ρ=>(𝒞 ⅈ (1-ρ):ℝ)) rfl λ ρ hρ=>by simp only[Ý,F',F,Ć,S,Ĭ] at hρ; exact_mod_cast (d hρ.1.1.2.2.1 (by by_contra h; exact ł (𝓁.mp h) hρ.1.1.1)).symm,← ϳ (f:=λ ρ=>(𝒞 ⅈ ρ:ℝ)) (g:=λ ρ:ℂ=>1-ρ) λ a _ b _ h=>by linear_combination -h]
   exact ı (Finset.image_subset_iff.mpr v) λ _ _ _=>by positivity
  exact Á
 set p:=F'.filter (λ ρ=>1/2 ≤ ρ.re)
 set N:=⌈T⌉₊
 have M:(N:ℝ)<T+1:=Ō τ.le
 have χ:T ≤ (N:ℝ):=ĳ T
 have ψ:∀ ρ∈p,⌊ρ.im⌋∈ℭ (-(N:ℤ)-1) (N:ℤ):=λ ρ s8=>by
  simp only[p,F',F,Ý,Ć,S,Ĭ] at s8; have hb:=𝒻.mp s8.1.1.2.2.2
  exact ã.mpr ⟨by have:=Int.floor_mono (show ((-(N:ℤ)-1:ℤ):ℝ) ≤ ρ.im by push_cast; linarith); rw[Int.floor_intCast] at this; omega,by exact_mod_cast (by linarith[Ἤ ρ.im] : (⌊ρ.im⌋:ℝ) ≤ N)⟩
 have y:∑ ρ∈p,(𝒞 ⅈ ρ:ℝ) ≤ (2*(N:ℝ)+2)*(60*L):=by
  rw[← Ŋ ψ]
  refine (â (g:=λ _=>60*L) λ k θ=>?_).trans_eq (by rw[ð,Ζ,ø,show (((N:ℤ)+1-(-(N:ℤ)-1)).toNat:ℝ)=2*N+2 by rw[show ((N:ℤ)+1-(-(N:ℤ)-1))=((2*N+2:ℕ):ℤ) by push_cast; ring,Ἢ]; push_cast; ring])
  by_cases te:(p.filter (λ ρ=>⌊ρ.im⌋=k)).Nonempty
  swap
  · rw[Finset.not_nonempty_iff_eq_empty.mp te,ϖ];exact À
  obtain ⟨ρ0,η⟩:=te; simp only[p,F',F,Ý,Ć,S,Ĭ] at η
  set t:ℝ:=(k:ℝ)+1/2
  have ω:=Ἤ ρ0.im
  have O:=Ὦ ρ0.im; rw[η.2] at ω O
  have ht4:4 ≤ |t|:=by dsimp[t]; have P:=η.1.1.2; push Not at P; rcases ğ 0 ρ0.im with tj|ae9 <;> [rw[ö tj] at P;rw[Ő ae9] at P] <;> [rw[é  Á ];rw[Ő  Á ]] <;> linarith
  have Q:|t| ≤ T+2:=by
   rw[ã] at θ
   have A:((-(N:ℤ)-1:ℤ):ℝ) ≤ k:=É θ.1
   have h2:(k:ℝ) ≤ N:=É θ.2
   push_cast at A; dsimp[t]; exact 𝒻.mpr ⟨Á,by linarith⟩
  set c:ℂ:=(3:ℂ)+t*I
  have B:(1:ℂ)∉𝒴 c (14/5):=λ h=>by rw[ῐ,Ĕ] at h; have:=Ę (1-c); simp[c] at this;exact Á
  have hA:=𝕕 (X:=2) 𝒹 (c:=c) (r:=13/5) (R:=14/5)  Ã   Ã  B (by simp[c])
  have hca:ϛ (λ z=>Ù (1+‖𝓚 2 z‖^2)) c (14/5) ≤ Ù (2000*t^2):=
   (𝓋 ((Ἓ (Ἳ.add ((𝔮 2 λ h=>B (sphere_subset_closedBall h)).norm.pow 2)) λ z _=>by dsimp; positivity).circleIntegrable  Ã ) (circleIntegrable_const _ _ _) λ z 𝓖=>by
    rw[é  Ã ,𝓍,Ĕ] at 𝓖
    have V:=𝔓 𝓖.le
    have W:‖(z-c).im‖ ≤ 14/5:=(Ę (z-c)).trans 𝓖.le; simp[c] at V W
    have D:1 ≤ |z.im|:=by have:=Ϣ t z.im; rw[Ἷ] at this;exact Á
    have Y:|z.im| ≤ |t|+14/5:=by have:=Ϣ z.im t;exact Á
    have Z:‖𝓚 2 z‖ ≤ 40*|t|+1:=by
     unfold 𝓚; have:=ĺ (ⅈ z*𝓶 2 z) 1; rw[ä,𝒽] at this
     have hM:=𝔠 (X:=2) (Á: 0 ≤ z.re); norm_num at hM; nlinarith[𝓨  Á   Á  D,á (ⅈ z),á (𝓶 2 z)]
    dsimp; exact õ  À  (by nlinarith[à (á _) Z 2,(𝓀 t).symm])).trans_eq (Real.circleAverage_const _ _ _)
  have κ:1/18 ≤ Ù ((14/5:ℝ)/(13/5)):=by have:=Ţ (Ã:(0:ℝ)<(14/5)/(13/5)); norm_num at this;exact Á
  have hzc:∑ᶠ ρ∈{ρ:ℂ | ⅈ ρ=0∧ρ∈𝒴 c (13/5)},(𝒞 ⅈ ρ:ℝ) ≤ 18*Ù (2000*t^2)+10:=by
   have hnn:0 ≤ ∑ᶠ ρ∈{ρ:ℂ | ⅈ ρ=0∧ρ∈𝒴 c (13/5)},(𝒞 ⅈ ρ:ℝ):=ź λ _=>ź λ _=>by positivity
   rw[(Ã:(2:ℝ)/((2:ℕ):ℝ)^2=1/2)] at hA
   have:0 ≤ Ù (2000*t^2):=Ě (by nlinarith[(𝓀 t).symm])
   exact Å
  have ν:=𝔭 (F:=p.filter λ ρ=>⌊ρ.im⌋=k) (S':={ρ:ℂ | ⅈ ρ=0∧ρ∈𝒴 c (13/5)}) (((𝓆 c (13/5)).inter_riemannZetaZeros_finite).subset λ _ ⟨h0,s8⟩=>⟨s8,h0⟩) λ ρ s8=>by
   simp only[p,F',F,Ý,Ć,S,Ĭ] at s8; refine ⟨s8.1.1.1.1,?_⟩; rw[ῐ,Ĕ]
   have w0:ρ.re<1:=by by_contra h'; exact ł (𝓁.mp h') s8.1.1.1.1
   have α:=Ἤ ρ.im
   have β:=Ὦ ρ.im; rw[s8.2] at α β
   exact (ŧ (n:=2) (á _)  Ã   Ã ).mp (by rw[← ἒ,ἑ]; simp[c,t]; nlinarith[s8.1.2])
  have h2:Ù (2000*t^2) ≤ 3*L:=by
   have ht2:t^2 ≤ (T+2)^2:=by rw[← 𝓀]; exact à (Ė _) Q 2
   have A:2000*t^2 ≤ T^3:=by nlinarith[ô (Á:0 ≤ T) (Á:0 ≤ T-2980)]
   rw[show 3*L=Ù (T^3) by rw[Ā]; push_cast; ring]
   have γ:0<t^2:=by rw[← 𝓀];exact À
   exact õ  À  A
  linarith[show 8 ≤ L from E]
 dsimp only[L] at y; nlinarith[K,l,y,M,ζ,E,J,(Å:1 ≤ T*Ù T)]
set_option maxHeartbeats 2000000 in
lemma 𝔁:∃ C:ℝ,0 ≤ C∧∀ σ T:ℝ,2 ≤ T → (∑ᶠ ρ∈{ρ:ℂ | ⅈ ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},(𝒞 ⅈ ρ:ℝ)) ≤ C*T^((29/10:ℝ)*(1-σ))*Ù T^(6:ℝ):=by
 obtain ⟨ζ,x9,hC⟩:=akp
 obtain ⟨B,ι,κ⟩:=𝕓
 set o:ℝ:=9/2*(ζ*Ú 3+2)
 have w:∀ T:ℝ,Ú 8 ≤ T → ∀ σ:ℝ,1/2+2/Ù T ≤ σ → σ ≤ 1 → ∀ a1 a2:ℝ,a1+2 ≤ a2 → ((9 ≤ a1∧a2 ≤ T+1)∨(-(T+1) ≤ a1∧a2 ≤ -9)) →
   ∑ᶠ ρ∈{ρ:ℂ | ⅈ ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+1 ≤ ρ.im∧ρ.im ≤ a2-1},(𝒞 ⅈ ρ:ℝ) ≤ o*Ù T^6*T^((29:ℝ)/10*(1-σ)):=λ T hT σ abi an7 a1 a2 ha y8=>by
  obtain ⟨ν,ξ⟩:=𝔰 hT
  set L:=Ù T
  have ug:0<L:=Á
  set δ:=1/L
  have x:0<δ:=À
  have bej:δ ≤ 1/8:=by dsimp[δ]; rw[ñ ug  Ã ];exact Á
  rw[show 2/L=2*δ by dsimp[δ]; ring] at abi
  set f:=σ-δ
  set R:=3-f
  set η:=Ü ((3-σ)*δ)
  set r:=Ü ((3-σ)^2+η^2)
  have D:η^2=(3-σ)*δ:=Ϟ  Å 
  have ank:η ≤ 1:=by rw[show (1:ℝ)=Ü 1 by simp]; exact ĵ  Å 
  have E:δ ≤ η:=Ἱ  Å 
  have y:r^2=(3-σ)^2+η^2:=Ϟ  À 
  have s:0<r:=Ť.mpr  Å 
  have j:0<R:=by dsimp[R,f];exact Á
  have hR3:R ≤ 3:=by dsimp[R,f];exact Á
  have bel:R^2-r^2=(3-σ)*δ+δ^2:=by rw[y,D]; dsimp[R,f]; ring
  have ze:r<R:=(pow_lt_pow_iff_left₀ s.le j.le (Ã: 2≠0)).mp  Å 
  have τ:δ/9 ≤ Ù (R/r):=by
   have b:=Ţ (À:0<R/r); rw[show 1-(R/r)⁻¹=(R-r)/R by field_simp] at b
   have h4:δ/R ≤ R-r:=by rw[ç j]; have:=Û (Á:R+r ≤ 2*R) (Á:0 ≤ R-r); nlinarith[(Ä:(R-r)*(R+r)=R^2-r^2)]
   have h5:δ/9 ≤ (R-r)/R:=by rw[ñ  Ã  j]; nlinarith[show δ/R*R=δ by field_simp]
   exact Á
  set X:ℕ:=⌈T⌉₊
  have G:(T:ℝ) ≤ X:=ĳ T
  have H:2 ≤ X:=by exact_mod_cast (Á:(2:ℝ) ≤ X)
  have hQ:∀ θ:ℝ,∫ d in a1..a2,Ù (1+‖𝓚 X (circleMap (3+d*I) R θ)‖^2) ≤ ζ*L^4*max 1 (T^((29:ℝ)/10*(1-f))):=λ θ=>by
   set u:=3+R*ċ θ
   set c:=R*ú θ
   have J:|c| ≤ R:=by dsimp[c]; rw[Ŝ,é j]; exact mul_le_of_le_one_right j.le (𝒻.mpr ⟨ῢ θ,Real.sin_le_one θ⟩)
   have bcw:=𝒻.mp J
   have bei:=Real.neg_one_le_cos θ
   have bcu:=Real.cos_le_one θ
   have hR5:R ≤ 5/2:=by dsimp[R,f];exact Á
   have x8:f ≤ u:=by dsimp[u,R];exact Å
   have K:u ≤ 6:=by dsimp[u,R,f];exact Å
   have M:∀ d:ℝ,circleMap (3+d*I) R θ=(u:ℂ)+((d+c:ℝ):ℂ)*I:=λ d=>by
    apply ϐ
    · rw[akj]; simp[u,Complex.cos_ofReal_re]
    · rw[𝕧]; simp[c,Complex.sin_ofReal_re]
   have O:∀ d∈ϟ a1 a2,6 ≤ |d+c|:=λ d g=>by
    rw[ť  Á ] at g
    rcases y8 with ⟨b,a⟩ | ⟨b,a⟩
    · rw[é (Ï g.1)]; linarith[g.1]
    · rw[Ő (Ï g.2)]; linarith[g.2]
   have φ:𝒩 (λ d:ℝ=>‖𝓚 X ((u:ℂ)+((d+c:ℝ):ℂ)*I)‖^2) (ϟ a1 a2):=
    (((𝔮 X (U:=({1}ᶜ:Set ℂ))  Ê ).comp (show 𝒪 λ d:ℝ=>(u:ℂ)+((d+c:ℝ):ℂ)*I by fun_prop).continuousOn λ d g h=>by have e:=ā Complex.im h; simp at e; have χ:=O d g; rw[e] at χ; simp at χ; linarith).norm).pow 2
   simp_rw[M]
   refine (ἇ  Á  (Ἓ (Ἳ.add φ) λ d _=>by dsimp; positivity).intervalIntegrable φ.intervalIntegrable λ d _=>by dsimp; linarith[ĩ (À:(0:ℝ)<1+‖𝓚 X ((u:ℂ)+((d+c:ℝ):ℂ)*I)‖^2)]).trans ?_
   rw[intervalIntegral.integral_comp_add_right (λ t:ℝ=>‖𝓚 X ((u:ℂ)+(t:ℂ)*I)‖^2) c]
   refine (hC T hT u (a1+c) (a2+c) (by dsimp[f] at x8; linarith) K  Á  (y8.elim (λ ⟨b,_⟩=>Or.inl  Á ) λ ⟨_,a⟩=>Or.inr  Á ) (by rcases y8 with ⟨b,a⟩ | ⟨b,a⟩ <;> linarith) (by rcases y8 with ⟨b,a⟩ | ⟨b,a⟩ <;> linarith)).trans ?_
   exact Û (max_le_max 𝒹 (ò  Á   Á ))  À 
  have hci:=afl (X:=X) (σ:=σ) (η:=η) (r:=r) (R:=R) (a1:=a1) (a2:=a2) H (Ń x E) s ze  Á 
   (λ d g=>y8.elim (λ ⟨b,_⟩=>by rw[é (Ï g.1)]; linarith[g.1]) λ ⟨_,a⟩=>by rw[Ő (Ï g.2)]; linarith[g.2])
   (λ d _ ρ e bcz tu um=>by
    rw[ῐ,Ĕ]; have w0:ρ.re<1:=by by_contra h'; exact ł (𝓁.mp h') e
    have a:(ρ.im-d)^2 ≤ η^2:=by rw[← 𝓀]; exact à (Ė _) um 2
    exact (ŧ (n:=2) (á _) s.le  Ã ).mp (by rw[← ἒ,ἑ,y]; simp; nlinarith)) hQ
  have u6:=𝖁 (𝕸 σ (a1+η) (a2-η)) (show {ρ:ℂ | ⅈ ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+1 ≤ ρ.im∧ρ.im ≤ a2-1} ⊆ _ from λ ρ ⟨e,b,a,p,h4⟩=>⟨e,b,a,Á,by linarith⟩)
  set N:=∑ᶠ ρ∈{ρ:ℂ | ⅈ ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+1 ≤ ρ.im∧ρ.im ≤ a2-1},(𝒞 ⅈ ρ:ℝ)
  have Q:0 ≤ N:=ź λ _=>ź λ _=>by positivity
  have av7:(a2-a1)*(2/(X:ℝ)^2) ≤ 1:=
   (å (by rcases y8 with ⟨b,a⟩ | ⟨b,a⟩ <;> linarith : a2-a1 ≤ 2*T+2) (Ĺ  Ã   À  (à  Á  G 2))  À   Á ).trans (by rw[ᾡ,č  À ]; nlinarith)
  have ψ:0<T:=Á
  have V:T^((29:ℝ)/10*(1-f))=Ú ((29:ℝ)/10)*T^((29:ℝ)/10*(1-σ)):=by
   rw[show (29:ℝ)/10*(1-f)=(29:ℝ)/10*(1-σ)+(29:ℝ)/10*(1/L) by dsimp[f,δ]; ring,ù ψ,show T^((29:ℝ)/10*(1/L))=(T^(1/L))^((29:ℝ)/10) by rw[← đ ψ.le]; ring_nf]; dsimp[L]; rw[𝕿  Á ,Real.exp_one_rpow]; ring
  set P:=T^((29:ℝ)/10*(1-σ))
  have W:max 1 (T^((29:ℝ)/10*(1-f))) ≤ Ú 3*P:=by rw[V]; exact max_le (by nlinarith[Ł (Á: (1:ℝ) ≤ T) (Á: 0 ≤ (29:ℝ)/10*(1-σ)),ᾁ (Ã: (0:ℝ) ≤ 29/10),ÿ.mpr (Ã: (29:ℝ)/10 ≤ 3)]) (ß (ÿ.mpr  Ã )  À )
  have hL4:1 ≤ L^4:=ĕ  Á 
  have b:2*δ^2/9 ≤ 2*η*Ù (R/r):=by have:=å (Á:2*δ ≤ 2*η) τ  À   Á ; linarith[(Ä:2*δ*(δ/9)=2*δ^2/9)]
  have q:=Û (show N*(2*δ^2/9) ≤ (ζ*Ú 3+2)*(L^4*P) by
   have h1':=Û b Q
   have h2':=ß u6 (ô (À:0 ≤ 2*η) (show 0 ≤ Ù (R/r) by linarith[τ,x]))
   have h3':=Û W (ô x9.le  À )
   have:1 ≤ L^4*P:=by nlinarith[Ł (Á: (1:ℝ) ≤ T) (Á: 0 ≤ (29:ℝ)/10*(1-σ))]
   nlinarith) (À:(0:ℝ) ≤ 9/2*L^2)
  rw[(Ä:9/2*L^2*(N*(2*δ^2/9))=N*(δ^2*L^2)),show δ^2*L^2=1 by dsimp[δ]; field_simp,ó] at q
  exact q.trans_eq (by dsimp[o]; ring)
 set ω:={ρ:ℂ | ⅈ ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ Ú 8}
 set l:=∑ᶠ ρ∈ω,(𝒞 ⅈ ρ:ℝ)
 have Y:0 ≤ l:=ź λ _=>ź λ _=>by positivity
 have Z:0 ≤ o:=À
 refine ⟨10*l+Ú 6*B+2*o,À,λ σ T hT=>?_⟩
 set C:=10*l+Ú 6*B+2*o
 set S:={ρ:ℂ | ⅈ ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T}
 have z:S.Finite:=𝔐 σ T
 rw[show Ù T^(6:ℝ)=Ù T^(6:ℕ) by rw[(Ã:(6:ℝ)=((6:ℕ):ℝ)),ă]]
 by_cases abi:1 ≤ σ
 · rw[show S=∅ by ext ρ; simp only[S,Ĭ,Set.mem_empty_iff_false,iff_false]; rintro ⟨e,b,-,-⟩; exact ł  Á  e,finsum_mem_empty];exact À
 push Not at abi
 have α:1 ≤ T^((29:ℝ)/10*(1-σ)):=Ł  Á   Á 
 rcases Ἇ T (Ú 8) with hTs | hTb
 · have b:=𝖁 (𝔐 0 (Ú 8)) (show S ⊆ ω from λ _ ⟨e,_,a,p⟩=>⟨e,a.le,a,Á⟩)
   have hl2:(1:ℝ)/10 ≤ Ù T^6:=(Ã: (1:ℝ)/10 ≤ (0.69:ℝ)^6).trans (à  Ã  (by linarith[ś,õ (Ã: (0:ℝ)<2) hT]) 6)
   have v:10*l ≤ C:=by dsimp[C]; nlinarith[ê 6]
   exact b.trans ((Ä: l=10*l*(1/10)).le.trans ((å v (Å: 1/10 ≤ T^((29:ℝ)/10*(1-σ))*Ù T^6)  Ã   À ).trans_eq  Ä ))
 obtain ⟨ν,ξ⟩:=𝔰 hTb
 set L:=Ù T
 have β:1 ≤ L^6:=ĕ  Á 
 rcases Ἇ σ (1/2+2/L) with a47 | ayd
 · have b:=𝖁 (𝔐 0 T) (show S ⊆ {ρ:ℂ | ⅈ ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T} from λ _ ⟨e,_,a,p⟩=>⟨e,a.le,a,p⟩)
   have p:T ≤ Ú 6*T^((29:ℝ)/10*(1-σ)):=by
    have h1L:1/L ≤ 1/8:=by rw[ñ  Á   Ã ];exact Á
    have h1':(1:ℝ)-6/L ≤ (29:ℝ)/10*(1-σ):=by nlinarith[(À:(0:ℝ)<1/L),(Ä:(6:ℝ)/L=6*(1/L)),show (2:ℝ)/L=2*(1/L) by ring]
    have h2':T^((1:ℝ)-6/L)=T*Ú (-6):=by rw[ἅ  Á ,ō,(Ä:(6:ℝ)/L=(1/L)*6),đ  Á ,𝕿  Á ,Real.exp_one_rpow,Ũ,ϝ]
    have h3':=ò (Á: (1:ℝ) ≤ T) h1'; rw[h2'] at h3'
    exact (show T=Ú 6*(T*Ú (-6)) by rw[ĝ T,← Ļ,← þ]; simp).le.trans (Û h3' (ê 6).le)
   have γ:L ≤ L^6:=by nlinarith[ĕ (Á:(1:ℝ) ≤ L) (n:=5)]
   exact (b.trans (κ T hTb)).trans (((å (Û p ι.le) γ  Á   À ).trans_eq (Ä: B*(Ú 6*T^((29:ℝ)/10*(1-σ)))*L^6=(Ú 6*B)*(T^((29:ℝ)/10*(1-σ))*L^6))).trans ((ß (show Ú 6*B ≤ C by dsimp[C]; linarith)  À ).trans_eq  Ä ))
 · set F:=z.toFinset
   rw[Ŷ _ z,← Ů F (λ ρ=>|ρ.im|<10),← Ů (F.filter (λ ρ=>¬ |ρ.im|<10)) (λ ρ=>0<ρ.im)]
   have ε:∑ ρ∈F.filter (λ ρ=>|ρ.im|<10),(𝒞 ⅈ ρ:ℝ) ≤ l:=
    𝔭 (𝔐 0 (Ú 8)) λ ρ s8=>by rw[Ý] at s8; have A:ρ∈S:=(Ć _).mp s8.1; obtain ⟨e,_,a,_⟩:=A; exact ⟨e,a.le,a,by linarith[s8.2,(𝔰 (le_refl (Ú 8))).1]⟩
   have hp:=((𝔭 (F:=(F.filter (λ ρ=>¬ |ρ.im|<10)).filter (λ ρ=>0<ρ.im)) (𝕸 σ (9+1) (T+1-1)) λ ρ s8=>by rw[Ý,Ý] at s8; have A:ρ∈S:=(Ć _).mp s8.1.1; obtain ⟨e,b,a,p⟩:=A; have k:=s8.1.2; push Not at k; rw[é s8.2] at k p; exact ⟨e,b,a,Á,by linarith⟩).trans (w T hTb σ ayd abi.le 9 (T+1)  Á  (Or.inl ⟨𝒹,𝒹⟩)))
   have hn:=((𝔭 (F:=(F.filter (λ ρ=>¬ |ρ.im|<10)).filter (λ ρ=>¬ 0<ρ.im)) (𝕸 σ (-(T+1)+1) (-9-1)) λ ρ s8=>by rw[Ý,Ý] at s8; have A:ρ∈S:=(Ć _).mp s8.1.1; obtain ⟨e,b,a,p⟩:=A; have k:=s8.1.2; push Not at k; rw[𝓂 (𝓁.mp s8.2)] at k p; exact ⟨e,b,a,Á,by linarith⟩).trans (w T hTb σ ayd abi.le (-(T+1)) (-9)  Á  (Or.inr ⟨𝒹,𝒹⟩)))
   have v:l+2*o ≤ C:=by dsimp[C]; nlinarith[ê 6]
   exact (Ĝ ε (Ĝ hp hn)).trans ((by nlinarith[Y,Z,β,α,(Å:1 ≤ L^6*T^((29:ℝ)/10*(1-σ)))] : l+(o*L^6*T^((29:ℝ)/10*(1-σ))+o*L^6*T^((29:ℝ)/10*(1-σ))) ≤ (l+2*o)*(L^6*T^((29:ℝ)/10*(1-σ)))).trans ((ß v  À ).trans_eq  Ä ))
end bt.ZD
end

section
namespace bt.ar8
open Complex Finset bt.ZD
open scoped Real
def ES (A D:ℕ):Prop:=
 ∃ c:ℝ,0<c∧∃ K:ℝ,∃ w2:ℕ,∃ vd:ℝ,∀ t:ℝ,vd ≤ t →
  ∀ N N':ℕ,w2 ≤ N → (N:ℝ)<t → N' ≤ 2*N →
   ‖∑ n∈ⅆ N N',(n:ℂ)^(-((t:ℂ)*I))‖ ≤ Ú (K/(Ù N/Ù t)^D)*(N:ℝ)^(1-c*(Ù N/Ù t)^A)
lemma 𝕤 {n:ℕ} (a:1 ≤ n) (t:ℝ):(n:ℂ)^(-((t:ℂ)*I))=𝓕 (-𝓓 (t/(2*π)) n):=by
 have b:(0:ℝ)<n:=É a
 rw[Ϭ (show (n:ℂ)≠0 by exact_mod_cast b.ne'),show (n:ℂ)=((n:ℝ):ℂ) by simp,← ϭ b.le]
 unfold 𝓕 𝓓; congr 1; push_cast; field_simp
lemma aft {A D:ℕ} (d:1 ≤ A) (h:ES A D):bt.abw.ZFR:=bt.abg.apt <| by
 obtain ⟨c,H,K',α,vd,hES⟩:=h
 set K:=max K' 0
 have hK:0 ≤ K:=Č _ _
 set M:=max (max 1 (2/c)) (2*K/c)
 have J:1 ≤ M:=(ï _ _).trans (ï _ _)
 have ζ:2 ≤ c*M:=by have:=Û ((Č _ _).trans (ï _ _) : 2/c ≤ M) H.le; rwa[ὃ _ H.ne'] at this
 have η:2*K ≤ c*M:=by have:=Û (Č _ _ : 2*K/c ≤ M) H.le; rwa[ὃ _ H.ne'] at this
 set o:=max (max 45 (α:ℝ)) (Ú M)
 have L:0 ≤ o:=Ğ  Ã  ((ï 45 (α:ℝ)).trans (ï _ _))
 set E:ℕ:=A+D+1
 refine ⟨1-1/(E:ℝ),by linarith[(À:(0:ℝ)<1/E)],2,max (max vd 1024) (Ú (max ((4:ℝ)^E) (4*o+5))),λ s hs tu arh=>?_⟩
 set t:=|s.im|
 have θ:vd ≤ t:=((ï _ _).trans (ï _ _)).trans hs
 have ht:1024 ≤ t:=((Č _ _).trans (ï _ _)).trans hs
 have l:0<t:=Á
 have O:max ((4:ℝ)^E) (4*o+5) ≤ Ù t:=by rw[ϸ l]; exact (Č _ _).trans hs
 have P:0<Ù t:=Ξ  Á 
 set ρ:=Ù t^((E:ℝ)⁻¹)
 have Q:ρ^E=Ù t:=ϻ P.le (by dsimp[E]; omega)
 have v:4 ≤ ρ:=(ŧ (n:=E)  Ã  (ě P.le _) (Nat.succ_ne_zero _)).mp (by rw[Q]; exact (ï _ _).trans O)
 rw[show Ù t^(-(1-1/(E:ℝ)))=ρ/Ù t by rw[(Ä:-(1-1/(E:ℝ))=(E:ℝ)⁻¹-1),ἅ P,ō]] at tu
 set σ:=s.re
 have ι:‖ⅈ s‖=‖ⅈ ((σ:ℂ)+t*I)‖:=by
  rcases ğ 0 s.im with ε | ε
  · rw[show t=s.im from ö ε,Complex.re_add_im]
  · rw[show (σ:ℂ)+t*I=Ø s by apply ϐ <;> simp[σ,t,Ő ε],riemannZeta_conj,į]
 rw[ι,Real.rpow_two]
 have hθ:ρ/Ù t ≤ 1/4:=by
  have γ:ρ ≤ ρ^(A+D):=le_self_pow₀  Á   Â 
  rw[ç P,← Q,œ];exact Å
 set N:ℕ:=⌈t^2⌉₊
 have κ:t^2 ≤ N:=ĳ _
 have hN2:(N:ℝ)<t^2+1:=Ō  À 
 have F:0<N:=by exact_mod_cast (Å:(0:ℝ)<N)
 have R:(0:ℝ)<N:=É F
 have S:(1:ℝ) ≤ N:=É F
 set z:ℂ:=(σ:ℂ)+t*I
 have ν:z∈𝔄:=⟨by simp[z]; linarith,by simp[z]; linarith⟩
 have ξ:∀ {p q:ℕ} {Kb:ℝ},1 ≤ p → p ≤ q → (∀ m,p ≤ m → m ≤ q → ‖∑ n∈Icc p m,𝓕 (-𝓓 (t/(2*π)) n)‖ ≤ Kb) →
   ‖∑ n∈Icc p q,1/(n:ℂ)^z‖ ≤ (p:ℝ)^(-σ)*Kb:=λ {p q Kb} u f hW=>by
  rw[Þ (g:=λ n:ℕ=>(((n:ℝ)^(-σ):ℝ):ℂ)*𝓕 (-𝓓 (t/(2*π)) n)) rfl λ n y=>by
   have t6:(0:ℝ)<n:=by exact_mod_cast (show 1 ≤ n by rw[ã] at y; omega)
   rw[show z=(σ:ℂ)+t*I from rfl,ń,← Complex.cpow_neg,neg_add,ž _ _ (by exact_mod_cast t6.ne'),ἔ t6.le,← 𝕤 (by rw[ã] at y; omega)]
   push_cast; rfl]
  exact 𝕟 (λ n=>(n:ℝ)^(-σ)) _ f (λ _ _ _=>À)
   (λ n y _=>ţ (by exact_mod_cast (Â:0<n)) (by push_cast; linarith)  Á ) hW
 have T:∀ p q:ℕ,1 ≤ p → p ≤ q → q<2*p → q ≤ N → ‖∑ n∈Icc p q,1/(n:ℂ)^z‖ ≤ o:=λ p q u f hq hqN=>by
  have U:(0:ℝ)<p:=É u
  have r:(1:ℝ) ≤ p:=É u
  have φ:(p:ℝ)^(-σ) ≤ (p:ℝ)^(ρ/Ù t-1):=ò r  Á 
  have V:‖∑ n∈Icc p q,1/(n:ℂ)^z‖ ≤ (p:ℝ)^(ρ/Ù t):=
   (ξ u f (Kb:=p) λ m _ β=>(𝔲 _ _).trans (by rw[ű]; exact_mod_cast (Â:m+1-p ≤ p))).trans
    ((ß φ  À ).trans_eq (by rw[Real.rpow_sub_one U.ne']; field_simp))
  rcases ğ t p with abh | wz
  · set τ:=t^((5:ℕ)⁻¹:ℝ)
    have w:τ^5=t:=ϻ l.le  Ã 
    have χ:0<τ:=Ų l _
    have ψ:4 ≤ τ:=(ŧ (n:=5)  Ã  χ.le  Ã ).mp (by rw[w]; norm_num; linarith)
    refine (ξ u f (Kb:=Ü (2000*p*τ^2)) λ m B β=>by
      rw[show ∑ n∈Icc p m,𝓕 (-𝓓 (t/(2*π)) n)=Ø (∑ n∈Icc p m,𝓕 (𝓓 (t/(2*π)) n)) by rw[Œ]; exact Þ rfl λ n _=>𝔉 _,į]
      apply Ἱ
      have ω:=𝔪 ψ u B  Â  (by rw[(Ä:τ^10=(τ^5)^2),w]; nlinarith[show (p:ℝ) ≤ N by exact_mod_cast f.trans hqN])
      rwa[w] at ω).trans ((ß φ (Ĵ _)).trans ?_)
    rw[ἃ  À ,ἃ  Ã ,ķ χ.le]
    have e1:(p:ℝ)^(ρ/Ù t-1)*Ü p=(p:ℝ)^(ρ/Ù t-1/2):=by rw[ų,← ù U]; congr 1; ring
    have h23:(p:ℝ)^(ρ/Ù t-1/2) ≤ t^(-(1/5:ℝ)):=(ţ l abh  Á ).trans (ò  Á   Á )
    have δ:τ*t^(-(1/5:ℝ))=1:=by dsimp[τ]; rw[← ù l];exact Ã
    have h45:Ü 2000 ≤ 45:=(ĵ (Ã: (2000:ℝ) ≤ 45^2)).trans_eq (ķ  Ã )
    refine ((Ä: (p:ℝ)^(ρ/Ù t-1)*(Ü 2000*Ü p*τ)=Ü 2000*(τ*((p:ℝ)^(ρ/Ù t-1)*Ü p))).le.trans ?_).trans ((ï 45 _).trans (ï _ _))
    rw[e1]; exact (å h45 (Û h23 χ.le)  À   Ã ).trans_eq (by rw[δ,ó])
  rcases Ἇ p α with hsm | a1g
  · exact V.trans (((ò r  Á ).trans_eq (ō _)).trans ((show (p:ℝ) ≤ α by exact_mod_cast hsm.le).trans ((Č _ _).trans (ï _ _))))
  set e:=Ù p/Ù t
  rcases Ἇ (ρ*e) M with v7 | hge
  · exact V.trans (by rw[Ś U]; exact (ÿ.mpr (by rw[show Ù p*(ρ/Ù t)=ρ*e by dsimp[e]; ring]; exact v7.le)).trans (Č _ _))
  have a5n:∀ m,p ≤ m → m ≤ q → ‖∑ n∈Icc p m,𝓕 (-𝓓 (t/(2*π)) n)‖ ≤ 1+Ú (K/e^D)*(p:ℝ)^(1-c*e^A):=λ m B β=>by
   rw[← Finset.Ioc_insert_left B,ὡ  Ê ]
   refine (Ē _ _).trans (Ĝ (ő (𝔎 _)) ?_)
   rw[Þ rfl λ n y=>(𝕤 (by simp at y; omega) t).symm]
   exact (hES t θ p m a1g wz  Â ).trans (ß (ÿ.mpr (ĸ (ï _ _) (ũ (ė (Ě r) P.le) D)))  À )
  refine (ξ u f a5n).trans ((ß φ  À ).trans ?_)
  have xm:K/e^D+(ρ/Ù t-c*e^A)*Ù p ≤ 0:=by
   set x:=ρ*e
   have hlam:0<e:=by by_contra h; push Not at h; nlinarith only[h,J,hge,v]
   have hE0:ρ^E≠0:=À
   have e1:ρ/ρ^E*(e*ρ^E)=x:=by dsimp[x]; field_simp
   have e2:c*e^A*(e*ρ^E)=c*x^A*(x*ρ^D):=by dsimp[x,E]; ring
   have e3:K/e^D=K*ρ^D/x^D:=by dsimp[x]; rw[Ĉ]; field_simp[(À:e^D≠0),show ρ^D≠0 by positivity]
   rw[show Ù p=e*ρ^E by dsimp[e]; rw[Q]; field_simp,← Q,sub_mul,e1,e2,e3]
   have γ:K*ρ^D/x^D ≤ K*ρ^D:=div_le_self  À  (ĕ (Õ J hge))
   have δ:c*M ≤ c*x^A:=(Û hge H.le).trans (Û (le_self_pow₀ (Õ J hge)  Â ) H.le)
   have W:0 ≤ x*ρ^D:=À
   have f1:=ô (show 0 ≤ c*x^A-2 by linarith only[δ,ζ]) W
   have f2:=ô (show 0 ≤ c*x^A-2*K by linarith only[δ,η]) W
   have f3:=ô hK (show 0 ≤ x*ρ^D-ρ^D by nlinarith only[J,hge,ĕ (show (1:ℝ) ≤ ρ by linarith only[v]) (n:=D)])
   have f4:x ≤ x*ρ^D:=le_mul_of_one_le_right (Õ J hge) (ĕ (Ó v))
   nlinarith only[γ,f1,f2,f3,f4]
  have e3:(p:ℝ)^(ρ/Ù t-1)*(p:ℝ)^(1-c*e^A)=Ú ((ρ/Ù t-c*e^A)*Ù p):=by rw[← ù U,Ś U]; congr 1; ring
  have hle:(p:ℝ)^(ρ/Ù t-1)+Ú (K/e^D+(ρ/Ù t-c*e^A)*Ù p) ≤ 2:=by
   have:Ú (K/e^D+(ρ/Ù t-c*e^A)*Ù p) ≤ 1:=(ÿ.mpr xm).trans_eq Real.exp_zero
   linarith only[this,ώ r (show ρ/Ù t-1 ≤ 0 by linarith only[hθ])]
  exact ((by rw[ἐ,ó,mul_left_comm,e3,þ] : (p:ℝ)^(ρ/Ù t-1)*(1+Ú (K/e^D)*(p:ℝ)^(1-c*e^A))=(p:ℝ)^(ρ/Ù t-1)+Ú (K/e^D+(ρ/Ù t-c*e^A)*Ù p)).le.trans hle).trans (by linarith only[((ï 45 (α:ℝ)).trans (ï _ _) : (45:ℝ) ≤ o)])
 have u5:‖∑ k∈ħ N,1/((k:ℂ)+1)^z‖ ≤ o*(æ 2 N+1):=by
  rw[show ∑ k∈ħ N,1/((k:ℂ)+1)^z=∑ n∈Icc 1 N,1/(n:ℂ)^z by rw[← Ŭ,ϒ,(Â:N+1-1=N)]; exact Þ rfl λ k _=>by push_cast; ring_nf]
  rw[← Ŋ (g:=λ n=>æ 2 n) (t:=ħ (æ 2 N+1)) λ n y=>Ď.mpr (Ϸ (Μ (ã.mp y).2))]
  refine (Ą _ _).trans ((â (g:=λ _=>o) λ j _=>?_).trans_eq (by rw[ð,ľ,ø]; push_cast; ring))
  set G:=(Icc 1 N).filter (λ n=>æ 2 n=j)
  rcases G.eq_empty_or_nonempty with he | te
  · rw[he,ϖ,Χ]; exact L
  rw[𝕺 G te λ a ha b ω m ham hmb=>by simp only[G,Ý,ã] at ha ω ⊢; exact ⟨⟨Â,by omega⟩,by have:=Μ (b:=2) ham; have:=Μ (b:=2) hmb; omega⟩]
  have u:=𝕴 N j (G.min' te) (G.min'_mem te); have hq:=𝕴 N j (G.max' te) (G.max'_mem te)
  have Y:=G.min'_mem te; have Z:=G.max'_mem te; simp only[G,Ý,ã] at Y Z
  exact T _ _ Y.1.1 (G.min'_le _ (G.max'_mem te)) (by rw[Nat.pow_succ] at hq; omega) Z.1.2
 have ap3:(æ 2 N:ℝ)+1 ≤ 4*Ù t:=by
  have a0g:6 ≤ Ù t:=by
   rw[ϸ l]
   have:Ú 6 ≤ 1024:=by rw[(Ã:(6:ℝ)=(6:ℕ)*1),Ī]; exact (à (ê 1).le Ϲ.le 6).trans  Ã 
   exact Á
  have γ:((2:ℝ)^æ 2 N) ≤ 2*t^2:=(show ((2:ℝ)^æ 2 N) ≤ N by exact_mod_cast ϙ 2 F.ne').trans  Å 
  have h2:=õ  À  γ; rw[Ā,û  Ã   À ,Ā] at h2; push_cast at h2
  nlinarith[ś,(À:(0:ℝ) ≤ æ 2 N)]
 have yh:‖(N:ℂ)^(1-z)/(z-1)‖ ≤ 1:=by
  rw[Ħ,𝓌 F,show (1-z).re=1-σ by simp[z]]
  have ε:t ≤ ‖z-1‖:=by have:=Ę (z-1); rwa[show (z-1).im=t by simp[z],é l] at this
  have h12:(N:ℝ)^(1-σ) ≤ t:=(ò S (by norm_num; linarith)).trans ((Ķ R.le (Å: (N:ℝ) ≤ t^3)  Ã ).trans_eq (Real.pow_rpow_inv_natCast l.le  Ã ))
  rw[ç  Á ];exact Á
 have a0f:‖z*∑' k,𝓦 z (k+N)‖ ≤ 4:=by
  refine (𝔥 (by simp[z]; linarith) F).trans ?_
  rw[show z.re=σ by simp[z]]
  have hsn:‖z‖ ≤ 2*t:=(Ē _ _).trans (by rw[ä,Ὄ,ó,ĉ,ĉ,î,î,é l,é (Á: 0<σ)]; linarith)
  have hNi:(N:ℝ)^(-σ) ≤ 1/t:=(ò S (Á:-σ ≤ -(1/2:ℝ))).trans (by rw[Ο R.le,← ų,← ń]; exact Ϥ l (by have:=ĵ κ; rwa[ķ l.le] at this))
  exact ((å hsn (Ὀ  À  hNi (Ã: (0:ℝ)<3/4)  Á ) (ė  À   Á )  À ).trans_eq (show 2*t*(1/t/(3/4))=8/3 by field_simp; ring)).trans  Ã 
 rw[𝔫 ν F]
 have htri:‖∑ k∈ħ N,1/((k:ℂ)+1)^z+(N:ℂ)^(1-z)/(z-1)-z*∑' k,𝓦 z (k+N)‖ ≤ o*(æ 2 N+1)+1+4:=
  ((ĺ _ _).trans (Ĝ (Ē _ _) 𝒹)).trans  Á 
 have Q:4*o+5 ≤ Ù t:=(Č _ _).trans O
 nlinarith[Û ap3 L]
end bt.ar8
end


section
namespace bt.aow
open Finset bt.au4
def 𝓬 (x:ℝ):ℝ:=|x-round x|
lemma 𝕳 (x:ℝ):0 ≤ 𝓬 x:=Ė _
lemma 𝕣 (x:ℝ):𝓬 x ≤ 1/2:=abs_sub_round x
def 𝓞 (H θ:ℝ):ℝ:=
 if 𝓬 θ=0 then 2*H else min (2*H) (1/(2*𝓬 θ))
lemma 𝕙 (H θ:ℝ):𝓞 H θ ≤ 2*H:=by
 unfold 𝓞
 split_ifs
 ·exact 𝒹
 ·exact min_le_left _ _
lemma aqx {H θ:ℝ} (h:0<𝓬 θ):𝓞 H θ ≤ 1/(2*𝓬 θ):=by
 unfold 𝓞
 rw[if_neg h.ne']
 exact min_le_right _ _
lemma 𝔗 {H:ℝ} (a:0 ≤ H) (θ:ℝ):0 ≤ 𝓞 H θ:=by
 unfold 𝓞
 split_ifs
 ·exact Á
 ·exact le_min  Á  (by have:=𝕳 θ; positivity)
lemma ag4 (S:ℿ ℤ) (D:ℝ) (c:∀ g∈S,∀ g'∈S,|((g-g':ℤ):ℝ)| ≤ D):
  S.card ≤ ⌊D⌋₊+1:=by
 rcases S.eq_empty_or_nonempty with rfl | te
 ·simp
 set d:=S.min' te with s
 have o:ΰ (λ g:ℤ=>(g-d).toNat) S (ħ (⌊D⌋₊+1)):=by
  intro g h
  rw[Ă] at h
  rw[Ă,Ď]
  have p:d ≤ g:=S.min'_le g h
  have k:=c g h d (S.min'_mem te)
  have q:((g-d).toNat:ℝ) ≤ D:=by
   have e:(((g-d).toNat:ℕ):ℤ)=g-d:=Ἡ  Â 
   have e':(((g-d).toNat:ℕ):ℝ)=((g-d:ℤ):ℝ):=É e
   rw[e']
   exact Ğ (ό _) k
  have r:=ῖ q
  exact Ϸ r
 have f:Ϡ (λ g:ℤ=>(g-d).toNat) S:=by
  intro a l b n j
  rw[Ă] at l n
  have p:d ≤ a:=S.min'_le a l
  have k:d ≤ b:=S.min'_le b n
  simp only at j
  omega
 have:=ň _ o f
 rwa[ľ] at this
lemma ak6 (x:ℝ):|((round x:ℤ):ℝ)| ≤ |x|+1/2:=by
 have h:=abs_sub_round x
 have:=Ϣ (round x:ℝ) x
 rw[Ἷ] at h
 exact Á
lemma afu (α:ℝ) (hα:α≠0) (H:ℕ) (a b:ℝ) (d:a ≤ b):
  (((ⅇ (-(H:ℤ)) H).filter λ g:ℤ=>a ≤ 𝓬 (α*g)∧𝓬 (α*g)<b).card:ℝ) ≤ 
   4*(H*|α|+3)*((b-a)/|α|+1):=by
 have t:0< |α|:=ᾤ.mpr hα
 set W:=(ⅇ (-(H:ℤ)) H).filter λ g:ℤ=>a ≤ 𝓬 (α*g)∧𝓬 (α*g)<b with A
 set f:ℤ → ℤ × Bool:=λ g=>(round (α*g),decide (0 ≤ α*g-round (α*g))) with B
 set R:ℤ:=⌈(H:ℝ)*|α|⌉+1 with D
 have F:∀ c∈W.image f,(W.filter λ g=>f g=c).card ≤ ⌊(b-a)/|α|⌋₊+1:=by
  intro c _
  apply ag4
  intro g l n k
  rw[Ý,A,Ý] at l k
  have q:f g=f n:=l.2.trans k.2.symm
  simp only[B,Ν,decide_eq_decide] at q
  obtain ⟨x,E⟩:=q
  have h:=l.1.2.1
  have j:=l.1.2.2
  have o:=k.1.2.1
  have p:=k.1.2.2
  simp only[𝓬] at h j o p
  have G:|α*g-α*n| ≤ b-a:=by
   rw[x] at h j
   by_cases s:0 ≤ α*g-round (α*n)
   ·have h0':0 ≤ α*n-round (α*n):=by
     have:=E.mp (by rw[x] at *; exact s)
     exact this
    rw[ö s] at h j
    rw[ö h0'] at o p
    rw[𝒻]; constructor <;> linarith
   ·push Not at s
    have h0':α*n-round (α*n)<0:=by
     by_contra r
     push Not at r
     apply absurd (E.mpr r)
     rw[x]
     exact Á
    rw[Ő s] at h j
    rw[Ő h0'] at o p
    rw[𝒻]; constructor <;> linarith
  have:|α| *|((g-n:ℤ):ℝ)| ≤ b-a:=by
   rw[ ←  Ŝ]; push_cast; rw[mul_sub]; exact G
  rw[ë t]
  exact Á
 have u:W.image f ⊆ (Icc (-R) R) ×ˢ (univ:ℿ Bool):=by
  intro c r
  rw[Đ] at r
  obtain ⟨g,l,rfl⟩:=r
  rw[A,Ý,ϕ] at l
  simp only[B]
  rw[ý,ã]
  refine ⟨?_,ἥ _⟩
  have v:=ak6 (α*g)
  have J:|α*(g:ℝ)| ≤ |α| *H:=by
   rw[Ŝ]
   apply Û _ (Ė _)
   rw[𝒻]
   constructor
   ·have:(-(H:ℤ):ℝ)<g:=by exact_mod_cast l.1.1
    push_cast at this;exact Á
   ·have:(g:ℝ)<(H:ℤ):=by exact_mod_cast l.1.2
    push_cast at this;exact Á
  have y:(H:ℝ)*|α| ≤ ⌈(H:ℝ)*|α|⌉:=Int.le_ceil _
  have z:|((round (α*g):ℤ):ℝ)|<(R:ℝ):=by
   rw[D]; push_cast;exact Á
  have K:|round (α*g)|<R:=É z
  rw[abs_lt] at K
  constructor <;> omega
 have w:((W.image f).card:ℝ) ≤ 2*(2*((H:ℝ)*|α|)+5):=by
  have v:=Ģ u
  rw[ϔ,Ζ,Α,Fintype.card_bool] at v
  have J:((R+1- -R).toNat:ℝ) ≤ 2*((H:ℝ)*|α|)+5:=by
   have y:(0:ℤ) ≤ R+1- -R:=by
    have:(0:ℤ) ≤ ⌈(H:ℝ)*|α|⌉:=Int.ceil_nonneg  À 
    omega
   have e:(((R+1- -R).toNat:ℕ):ℤ)=R+1- -R:=Ἡ y
   have e':(((R+1- -R).toNat:ℕ):ℝ)=((R+1- -R:ℤ):ℝ):=É e
   rw[e',D]
   push_cast
   have:=Int.ceil_lt_add_one ((H:ℝ)*|α|)
   exact Á
  have z:((W.image f).card:ℝ) ≤ ((R+1- -R).toNat:ℝ)*2:=É v
  exact Á
 have L:=ϓ W _ F
 have M:((⌊(b-a)/|α|⌋₊:ℕ):ℝ) ≤ (b-a)/|α|:=
  Ű (ė  Á  t.le)
 calc (W.card:ℝ) ≤ ((⌊(b-a)/|α|⌋₊+1:ℕ):ℝ)*((W.image f).card:ℝ):=by
       exact É L
  _ ≤ ((b-a)/|α|+1)*(2*(2*((H:ℝ)*|α|)+5)):=by
      apply å _ w (è _)  À 
      push_cast;exact Á
  _ ≤ 4*(H*|α|+3)*((b-a)/|α|+1):=by
      have:0 ≤ (b-a)/|α|+1:=by
       have:=ė (Á:0 ≤ b-a) t.le
       exact Á
      exact Å
lemma aqy (α:ℝ) (a:α≠0) (hα:|α| ≤ 1/2) (H:ℕ) (b:1 ≤ H*|α|):
    ∑ g∈ⅇ (-(H:ℤ)) H,𝓞 H (α*g) ≤ 100*(H:ℝ)^2*|α| *(1+Ù (1/|α|)):=by
  have d:0< |α|:=ᾤ.mpr a
  have s:(0:ℝ) ≤ H:=è _
  set G:=ⅇ (-(H:ℤ)) H with F
  set K':=⌊1/(2*|α|)⌋₊ with hK'
  set ι:ℤ → ℕ:=λ g=>⌊𝓬 (α*g)/|α|⌋₊ with hι
  have t:∀ g∈G,ι g∈ħ (K'+1):=by
    intro g _
    rw[Ď,ῒ]
    apply Nat.floor_le_floor
    rw[ñ d  À ]
    have:=𝕣 (α*g)
    exact Å
  rw[ ←  Ŋ t]
  have l:∀ i:ℕ,(((G.filter λ g=>ι g=i).card:ℝ)) ≤ 8*(H*|α|+3):=by
    intro i
    have u:G.filter (λ g=>ι g=i) ⊆ G.filter λ g:ℤ=>
        (i:ℝ)*|α| ≤ 𝓬 (α*g)∧𝓬 (α*g)<((i:ℝ)+1)*|α|:=by
      intro g f
      rw[Ý] at f ⊢
      refine ⟨f.1, ?_⟩
      have c:0 ≤ 𝓬 (α*g)/|α|:=ė (𝕳 _) d.le
      have k:=(Nat.floor_eq_iff c).mp f.2
      rw[ë d,div_lt_iff₀ d] at *
      exact ⟨k.1,k.2⟩
    have h:=afu α a H ((i:ℝ)*|α|) (((i:ℝ)+1)*|α|)  Å 
    have e:(((i:ℝ)+1)*|α|-(i:ℝ)*|α|)/|α|+1=2:=Ç
    rw[e] at h
    calc (((G.filter λ g=>ι g=i).card:ℝ)) ≤ ((G.filter λ g:ℤ=>
          (i:ℝ)*|α| ≤ 𝓬 (α*g)∧𝓬 (α*g)<((i:ℝ)+1)*|α|).card:ℝ):=by
          exact_mod_cast Ģ u
      _ ≤ 4*(H*|α|+3)*2:=h
      _=8*(H*|α|+3):=Ä
  have n:∀ i∈ħ (K'+1),∑ g∈G.filter (λ g=>ι g=i),𝓞 H (α*g) ≤ 
      8*(H*|α|+3)*(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
    intro i _
    have v:∀ g∈G.filter (λ g=>ι g=i),
        𝓞 H (α*g) ≤ (if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
      intro g f
      split_ifs with r
      · exact 𝕙 _ _
      · rw[Ý] at f
        have c:0 ≤ 𝓬 (α*g)/|α|:=ė (𝕳 _) d.le
        have k:=(Nat.floor_eq_iff c).mp f.2
        have D:(1:ℝ) ≤ i:=É (Ἥ.mpr r)
        have w:(i:ℝ)*|α| ≤ 𝓬 (α*g):=by
          have:=k.1; rwa[ë d] at this
        have x:0<𝓬 (α*g):=Ń  À  w
        refine (aqx x).trans ?_
        rw[ñ  À   À ]
        exact Å
    have o:0 ≤ (if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
      split_ifs <;> positivity
    calc ∑ g∈G.filter (λ g=>ι g=i),𝓞 H (α*g)
         ≤  ∑ _g∈G.filter (λ g=>ι g=i),(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=
          â v
      _ = ((G.filter λ g=>ι g=i).card:ℝ)*
            (if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
          rw[ð,ø]
      _ ≤ 8*(H*|α|+3)*(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=
          ß (l i) o
  refine (â n).trans ?_
  rw[ ←  í,ὠ]
  simp only[Nat.succ_ne_zero,if_false,if_true]
  have p:∑ i∈ħ K',1/(2*((i+1:ℕ):ℝ)*|α|)=
      (harmonic K':ℝ)/(2*|α|):=by
    rw[harmonic,Rat.cast_sum,ŋ]
    apply Þ rfl
    intro i _
    push_cast
    field_simp
  rw[p]
  have y:0 ≤ Ù (1/|α|):=Ě (by rw[ë d]; linarith)
  have z:Ù K' ≤ Ù (1/|α|):=by
    rcases ş K' with c | c
    · rw[c,ά,Real.log_zero]; exact y
    · apply õ (by exact_mod_cast c)
      have:=Ű (À:0 ≤ 1/(2*|α|))
      rw[ ←  hK'] at this
      calc (K':ℝ) ≤ 1/(2*|α|):=this
        _ ≤ 1/|α|:=by
          apply Ĺ  Ã  d  Á 
  have E:=ῳ K'
  have j:1/(2*|α|) ≤ (H:ℝ)/2:=by
    rw[ñ  À   Ã ];exact Å
  have q:0 ≤ (harmonic K':ℝ):=by
    rw[harmonic]; push_cast;exact À
  have A:(harmonic K':ℝ)/(2*|α|) ≤ ((H:ℝ)/2)*(1+Ù (1/|α|)):=by
    rw[Ἂ,ĝ]
    apply å j  Á  q  À 
  have B:(H:ℝ)*|α|+3 ≤ 4*((H:ℝ)*|α|):=Á
  calc 8*((H:ℝ)*|α|+3)*((harmonic K':ℝ)/(2*|α|)+2*(H:ℝ))
       ≤  8*(4*((H:ℝ)*|α|))*(((H:ℝ)/2)*(1+Ù (1/|α|))+2*(H:ℝ)):=by
        have c:0 ≤ (harmonic K':ℝ)/(2*|α|)+2*(H:ℝ):=À
        apply å  Á   Á  c  À 
    _=16*(H:ℝ)^2
 * |α| *(1+Ù (1/|α|))+64*(H:ℝ)^2*|α|:=by ring
    _ ≤ 100*(H:ℝ)^2*|α| *(1+Ù (1/|α|)):=by
        have:0 ≤ (H:ℝ)^2*|α|:=À
        exact Å
def 𝓘 (x:ℝ):ℂ:=ü (ŝ*((2*c2*x:ℝ):ℂ))
lemma 𝔂 (x y:ℝ):𝓘 (x+y)=𝓘 x*𝓘 y:=by
 unfold 𝓘
 rw[ ←  Ϗ]
 congr 1
 push_cast
 ring
lemma 𝖑:𝓘 0=1:=by simp[𝓘]
lemma 𝔚 (x:ℝ):‖𝓘 x‖=1:=by
 unfold 𝓘
 rw[ĝ,Ὅ]
lemma 𝔳 (x:ℝ):𝓘 (-x)=Ø (𝓘 x):=by
 unfold 𝓘
 rw[ ←  Ἐ,Ż,n1,ἕ]
 congr 1
 push_cast
 ring
lemma 𝖇 (n:ℤ):𝓘 n=1:=by
 unfold 𝓘
 rw[ἓ]
 exact ⟨n,by push_cast; ring⟩
lemma 𝔵 {ι:Type*} (t:ℿ ι) (f:ι → ℝ):𝓘 (∑ i∈t,f i)=∏ i∈t,𝓘 (f i):=by
 refine Ὠ t ?_ ?_
 ·simp[𝖑]
 ·intro i t a b
  rw[ὡ a,Ὢ a,𝔂,b]
lemma aox (θ:ℝ) (n:ℕ):𝓘 (n*θ)=𝓘 θ^n:=by
 unfold 𝓘
 rw[ ←  ὑ]
 congr 1
 push_cast
 ring
lemma 𝕢 (H:ℕ):(ⅇ (-(H:ℤ)) H).card=2*H-1:=by
 rw[Int.card_Ioo]; omega
lemma aoy (H:ℕ) (f:ℤ → ℂ):
  ∑ g∈ⅇ (-(H:ℤ)) H,f g=∑ j∈ħ (2*H-1),f ((j:ℤ)-(H-1)):=by
 symm
 apply Finset.sum_bij' (λ (j:ℕ) _=>(j:ℤ)-(H-1)) (λ (g:ℤ) _=>(g+(H-1)).toNat)
 ·intro j b; rw[Ď] at b; rw[ϕ]; omega
 ·intro g a; rw[ϕ] at a; rw[Ď]; omega
 ·intro j _; omega
 ·intro g a; rw[ϕ] at a; omega
 ·intro j _; rfl
lemma ak8 (θ:ℝ):4*𝓬 θ ≤ ‖𝓘 θ-1‖:=by
 set x:=θ-round θ with d
 have b:𝓘 θ=𝓘 x:=by
  rw[d,ὅ,𝔂,
   show -((round θ:ℤ):ℝ)=((-round θ:ℤ):ℝ) by push_cast; ring,𝖇,ó]
 have c:‖𝓘 x-1‖=2*|ú (c2*x)|:=by
  unfold 𝓘
  rw[Complex.norm_exp_I_mul_ofReal_sub_one,î,Ŝ,abs_two,(Ä:2*c2*x/2=c2*x)]
 have l:|x| ≤ 1/2:=𝕣 θ
 have g:2*|x| ≤ |ú (c2*x)|:=by
  have h:0 ≤ c2*|x|:=À
  have j:c2*|x| ≤ c2/2:=Ð ī
  have a:=Real.mul_le_sin h j
  have k:2/c2*(c2*|x|)=2*|x|:=by field_simp
  rw[k] at a
  rcases ğ 0 x with f | f
  ·rw[ö f] at a ⊢
   rw[ö  Á ]
   exact a
  ·rw[Ő f] at a ⊢
   have e:ú (c2*x)=-ú (c2*-x):=by
    rw[mul_neg,Real.sin_neg,neg_neg]
   rw[e,ϊ,ö  Á ]
   exact a
 have:𝓬 θ=|x|:=rfl
 rw[b,c,this]
 exact Á
lemma ak9 (H:ℕ) (θ:ℝ):‖∑ g∈ⅇ (-(H:ℤ)) H,𝓘 (θ*g)‖ ≤ 𝓞 H θ:=by
 have a:‖∑ g∈ⅇ (-(H:ℤ)) H,𝓘 (θ*g)‖ ≤ 2*H:=by
  refine (Ą _ _).trans ?_
  simp only[𝔚,ð,ø,ó]
  rw[𝕢]
  have:((2*H-1:ℕ):ℝ) ≤ 2*H:=by
   have:2*H-1 ≤ 2*H:=Nat.sub_le _ _
   exact É this
  exact this
 unfold 𝓞
 split_ifs with f
 ·exact a
 ·refine le_min a ?_
  have hν:0<𝓬 θ:=lt_of_le_of_ne (𝕳 θ) (Ϛ f)
  rw[aoy H]
  have b:∀ j:ℕ,𝓘 (θ*(((j:ℤ)-(H-1):ℤ):ℝ))=
    𝓘 (θ*(-(H:ℝ)+1))*𝓘 θ^j:=by
   intro j
   rw[ ←  aox, ←  𝔂]
   congr 1
   push_cast
   ring
  simp_rw[b]
  rw[ ←  í,ä,𝔚,Ġ]
  have 𝓖:=ak8 θ
  have c:𝓘 θ≠1:=by
   intro h; rw[h,Υ,Χ] at 𝓖;exact Á
  rw[geom_sum_eq c,Ħ]
  have d:‖𝓘 θ^(2*H-1)-1‖ ≤ 2:=by
   refine (ĺ _ _).trans ?_
   rw[Ź,𝔚,Ϫ,𝒽]
   exact Ã
  have e:0<‖𝓘 θ-1‖:=Á
  rw[ñ e  À ]
  exact Å
def 𝓰 {k:ℕ} (θ:ⅅ k → ℝ) (v:ⅅ k → ℤ):ℝ:=∑ j,θ j*(v j:ℝ)
lemma 𝖆 {k:ℕ} {ι:Type*} (θ:ⅅ k → ℝ) (t:ℿ ι) (v:ι → ⅅ k → ℤ):
  𝓰 θ (∑ i∈t,v i)=∑ i∈t,𝓰 θ (v i):=by
 unfold 𝓰
 simp only[Ὣ,Int.cast_sum,í]
 rw[Ĩ]
lemma 𝖅 {k:ℕ} (θ:ⅅ k → ℝ) (a b:ⅅ k → ℤ):𝓰 θ (a-b)=𝓰 θ a-𝓰 θ b:=by
 unfold 𝓰
 simp only[ύ,Int.cast_sub,mul_sub,ϑ]
def W (k:ℕ) (X:ℿ ℤ) (θ:ⅅ k → ℝ):ℂ:=∑ y∈X,𝓘 (𝓰 θ (𝓩 k y))
lemma a1j (k s:ℕ) (X:ℿ ℤ) (θ:ⅅ k → ℝ):
  W k X θ^s=∑ x∈𝓔 s X,𝓘 (𝓰 θ (𝓒 k s x)):=by
 simp_rw[𝕭,𝖆,𝔵]
 rw[W, ←  Fin.prod_const,ϰ]
def 𝓲 (k s:ℕ) (q:(ⅅ s → ℤ) × (ⅅ s → ℤ)):ⅅ k → ℤ:=𝓒 k s q.1-𝓒 k s q.2
lemma 𝕘 (k s:ℕ) (X:ℿ ℤ) (θ:ⅅ k → ℝ):
  ((‖W k X θ‖^(2*s):ℝ):ℂ)=∑ q∈𝓔 s X ×ˢ 𝓔 s X,𝓘 (𝓰 θ (𝓲 k s q)):=by
 have a:((‖W k X θ‖^(2*s):ℝ):ℂ)=W k X θ^s*Ø (W k X θ^s):=by
  rw[Ϯ,Ź]
  push_cast
  ring
 rw[a,a1j,Œ,ŭ,Ŗ]
 apply Þ rfl
 intro x _
 apply Þ rfl
 intro b _
 rw[ ←  𝔳, ←  𝔂,𝓲,𝖅]
 ring_nf
def 𝓼 (k s:ℕ) (X:ℿ ℤ) (h:ⅅ k → ℤ):ℕ:=
 ((𝓔 s X ×ˢ 𝓔 s X).filter λ q=>𝓲 k s q=h).card
lemma 𝔣 {M:Type*} [AddCommMonoid M] [Module ℕ M] (k s:ℕ) (X:ℿ ℤ)
  (f:(ⅅ k → ℤ) → M):
  ∑ q∈𝓔 s X ×ˢ 𝓔 s X,f (𝓲 k s q)=
   ∑ h∈(𝓔 s X ×ˢ 𝓔 s X).image (𝓲 k s),𝓼 k s X h•f h:=by
 rw[ ←  Ŋ (g:=𝓲 k s)
  (t:=(𝓔 s X ×ˢ 𝓔 s X).image (𝓲 k s)) (λ q a=>ŕ _ a)]
 apply Þ rfl
 intro h _
 rw[Þ rfl (g:=λ _=>f h) (λ q a=>by rw[(Ý.mp a).2]),
  ð,𝓼]
lemma 𝔶 (k s:ℕ) (X:ℿ ℤ) (h:ⅅ k → ℤ):𝓼 k s X h ≤ J k s X:=
 x5 k s X h
def 𝓹 {k:ℕ} (α:ⅅ k → ℝ) (h:ⅅ k → ℤ):ⅅ k → ℝ:=λ j=>α j*h j
lemma ala (k s:ℕ) (X:ℿ ℤ) (α:ⅅ k → ℝ):
  ∑ m∈X,‖W k X (λ j=>α j*(m:ℝ)^(j.val+1))‖^(2*s) ≤ 
   ∑ h∈(𝓔 s X ×ˢ 𝓔 s X).image (𝓲 k s),(𝓼 k s X h:ℝ)*‖W k X (𝓹 α h)‖:=by
 have a:∀ (m:ℤ) (h:ⅅ k → ℤ),
   𝓰 (λ j=>α j*(m:ℝ)^(j.val+1)) h=𝓰 (𝓹 α h) (𝓩 k m):=by
  intro m h
  unfold 𝓰 𝓹 𝓩
  apply Þ rfl
  intro j _
  push_cast
  ring
 have c:((∑ m∈X,‖W k X (λ j=>α j*(m:ℝ)^(j.val+1))‖^(2*s):ℝ):ℂ)=
   ∑ h∈(𝓔 s X ×ˢ 𝓔 s X).image (𝓲 k s),(𝓼 k s X h:ℂ)*W k X (𝓹 α h):=by
  push_cast
  simp_rw[ ←  Complex.ofReal_pow,𝕘]
  rw[Ĩ]
  simp_rw[a]
  have:=𝔣 k s X (λ h=>∑ m∈X,𝓘 (𝓰 (𝓹 α h) (𝓩 k m)))
  rw[this]
  apply Þ rfl
  intro h _
  rw[ø,W]
 have b:∑ m∈X,‖W k X (λ j=>α j*(m:ℝ)^(j.val+1))‖^(2*s)=
   ‖∑ h∈(𝓔 s X ×ˢ 𝓔 s X).image (𝓲 k s),(𝓼 k s X h:ℂ)*W k X (𝓹 α h)‖:=by
  rw[ ←  c,ĉ,î,ö  À ]
 rw[b]
 refine (Ą _ _).trans (ő ?_)
 apply Þ rfl
 intro h _
 rw[ä,Ž]
lemma aoz (k s:ℕ) (X:ℿ ℤ) (α:ⅅ k → ℝ) (a:ⅅ k → ℕ)
  (b:∀ q∈𝓔 s X ×ˢ 𝓔 s X,∀ j,|𝓲 k s q j|<a j):
  ∑ h∈Ĳ (λ j=>ⅇ (-(a j:ℤ)) (a j)),‖W k X (𝓹 α h)‖^(2*s) ≤ 
   (J k s X:ℝ)*∏ j,∑ g∈ⅇ (-(a j:ℤ)) (a j),𝓞 (a j) (α j*g):=by
 set c:=Ĳ (λ j=>ⅇ (-(a j:ℤ)) (a j)) with f
 have n:((∑ h∈c,‖W k X (𝓹 α h)‖^(2*s):ℝ):ℂ)=
   ∑ q∈𝓔 s X ×ˢ 𝓔 s X,∏ j,∑ g∈ⅇ (-(a j:ℤ)) (a j),
    𝓘 ((α j*(𝓲 k s q j:ℝ))*g):=by
  push_cast
  simp_rw[ ←  Complex.ofReal_pow,𝕘]
  rw[Ĩ]
  apply Þ rfl
  intro q _
  rw[ϰ]
  apply Þ rfl
  intro h _
  unfold 𝓰 𝓹
  rw[𝔵]
  apply Ᾰ rfl
  intro j _
  congr 1
  ring
 have e:∑ h∈c,‖W k X (𝓹 α h)‖^(2*s) ≤ 
   ∑ q∈𝓔 s X ×ˢ 𝓔 s X,∏ j,𝓞 (a j) (α j*(𝓲 k s q j:ℝ)):=by
  have o:∑ h∈c,‖W k X (𝓹 α h)‖^(2*s)=
    ‖((∑ h∈c,‖W k X (𝓹 α h)‖^(2*s):ℝ):ℂ)‖:=by
   rw[ĉ,î,ö  À ]
  rw[o,n]
  refine (Ą _ _).trans (â λ q _=>?_)
  rw[ᾗ]
  apply ἠ (λ j _=>á _)
  intro j _
  exact ak9 (a j) _
 refine e.trans ?_
 have d:∀ (j:ⅅ k) (g:ℤ),0 ≤ 𝓞 (a j) (α j*g):=
  λ j g=>𝔗 (è _) _
 rw[𝔣 (M:=ℝ) k s X (λ h=>∏ j,𝓞 (a j) (α j*(h j:ℝ)))]
 calc ∑ h∈(𝓔 s X ×ˢ 𝓔 s X).image (𝓲 k s),𝓼 k s X h•∏ j,𝓞 (a j) (α j*(h j:ℝ))
    ≤  ∑ h∈(𝓔 s X ×ˢ 𝓔 s X).image (𝓲 k s),(J k s X:ℝ)*∏ j,𝓞 (a j) (α j*(h j:ℝ)):=by
       apply â
       intro h _
       rw[ø]
       apply ß _ (ἣ λ j _=>d j _)
       exact_mod_cast 𝔶 k s X h
  _ ≤ ∑ h∈c,(J k s X:ℝ)*∏ j,𝓞 (a j) (α j*(h j:ℝ)):=by
      apply ı
      ·intro h l
       rw[Đ] at l
       obtain ⟨q,p,rfl⟩:=l
       rw[f,Ε]
       intro j
       have:=b q p j
       rw[abs_lt] at this
       rw[ϕ]
       exact this
      ·intro h _ _
       exact ô (è _) (ἣ λ j _=>d j _)
  _ = (J k s X:ℝ)*∏ j,∑ g∈ⅇ (-(a j:ℤ)) (a j),𝓞 (a j) (α j*g):=by
      rw[ ←  í,ϰ]
lemma ase {ι:Type*} (t:ℿ ι) (w a:ι → ℝ) (b:∀ i∈t,0 ≤ w i)
  (c:∀ i∈t,0 ≤ a i) (s:ℕ) (d:1 ≤ s):
  (∑ i∈t,w i*a i)^(2*s) ≤ 
   (∑ i∈t,w i)^(2*s-2)*(∑ i∈t,w i^2)*(∑ i∈t,a i^(2*s)):=by
 set f:=∑ i∈t,w i with q
 have g:0 ≤ f:=ē b
 rcases g.eq_or_lt with r | tj
 ·have 𝓖:∀ i∈t,w i=0:=(Finset.sum_eq_zero_iff_of_nonneg b).mp r.symm
  have:∑ i∈t,w i*a i=0:=Finset.sum_eq_zero λ i h=>by rw[𝓖 i h,𝒿]
  rw[this,zero_pow  Â ]
  apply ô (ô (ũ g _) (ē λ i _=>ì _))
  exact ē λ i h=>ũ (c i h) _
 have j:=Real.pow_arith_mean_le_arith_mean_pow t (λ i=>w i/f) a
  (λ i h=>ė (b i h) g) (by rw[ ←  ŋ,div_self tj.ne'])
  c s
 have n:∑ i∈t,w i/f *a i=(∑ i∈t,w i*a i)/f:=by
  rw[ŋ]; apply Þ rfl; intro i _; ring
 have o:∑ i∈t,w i/f *a i^s=(∑ i∈t,w i*a i^s)/f:=by
  rw[ŋ]; apply Þ rfl; intro i _; ring
 rw[n,o,Ľ,ñ (ą tj _) tj] at j
 have p:(∑ i∈t,w i*a i)^s ≤ f^(s-1)*∑ i∈t,w i*a i^s:=by
  have e:f^s=f^(s-1)*f:=by rw[ ←  œ]; congr 1; omega
  rw[e] at j
  nlinarith[ą tj (s-1)]
 have k:0 ≤ ∑ i∈t,w i*a i:=ē λ i h=>ô (b i h) (c i h)
 have l:=Finset.sum_mul_sq_le_sq_mul_sq t w (λ i=>a i^s)
 calc (∑ i∈t,w i*a i)^(2*s)=((∑ i∈t,w i*a i)^s)^2:=by ring
  _ ≤ (f^(s-1)*∑ i∈t,w i*a i^s)^2:=
      à (ũ k _) p 2
  _ = f^(2*s-2)*(∑ i∈t,w i*a i^s)^2:=by
      rw[Ĉ, ←  Ū]; congr 2; omega
  _ ≤ f^(2*s-2)*((∑ i∈t,w i^2)*∑ i∈t,(a i^s)^2):=
      Û l (ũ g _)
  _ = f^(2*s-2)*(∑ i∈t,w i^2)*(∑ i∈t,a i^(2*s)):=by
      rw[Ļ]; congr 2
      apply Þ rfl; intro i _; ring
lemma 𝔴 (k s:ℕ) (X:ℿ ℤ):
  ∑ h∈(𝓔 s X ×ˢ 𝓔 s X).image (𝓲 k s),(𝓼 k s X h:ℝ)=
   ((𝓔 s X ×ˢ 𝓔 s X).card:ℝ):=by
 have:=𝔣 (M:=ℝ) k s X (λ _=>(1:ℝ))
 simp only[ø,ó,ð] at this
 rw[ ←  this]
lemma 𝖟 (k s:ℕ) (c:1 ≤ s) (X:ℿ ℤ) (α:ⅅ k → ℝ) (a:ⅅ k → ℕ)
  (b:∀ q∈𝓔 s X ×ˢ 𝓔 s X,∀ j,|𝓲 k s q j|<a j):
  (∑ m∈X,‖W k X (λ j=>α j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s) ≤ 
   (((𝓔 s X ×ˢ 𝓔 s X).card:ℝ))^(2*s-1)*(J k s X:ℝ)^2*
    ∏ j,∑ g∈ⅇ (-(a j:ℤ)) (a j),𝓞 (a j) (α j*g):=by
 set d:=(𝓔 s X ×ˢ 𝓔 s X).image (𝓲 k s) with p
 set e:=((𝓔 s X ×ˢ 𝓔 s X).card:ℝ) with x
 have t:0 ≤ ∑ m∈X,‖W k X (λ j=>α j*(m:ℝ)^(j.val+1))‖^(2*s):=
  ē λ _ _=>by positivity
 have f:=ala k s X α
 have u:=ase d (λ h=>(𝓼 k s X h:ℝ)) (λ h=>‖W k X (𝓹 α h)‖)
  (λ _ _=>è _) (λ _ _=>á _) s c
 have l:∑ h∈d,(𝓼 k s X h:ℝ)^2 ≤ (J k s X:ℝ)*e:=by
  calc ∑ h∈d,(𝓼 k s X h:ℝ)^2 ≤ ∑ h∈d,(J k s X:ℝ)*(𝓼 k s X h:ℝ):=by
        apply â
        intro h _
        rw[sq]
        apply ß _ (è _)
        exact_mod_cast 𝔶 k s X h
   _=(J k s X:ℝ)*e:=by rw[ ←  í,𝔴]
 have n:∑ h∈d,‖W k X (𝓹 α h)‖^(2*s) ≤ 
   (J k s X:ℝ)*∏ j,∑ g∈ⅇ (-(a j:ℤ)) (a j),𝓞 (a j) (α j*g):=by
  refine Ğ ?_ (aoz k s X α a b)
  apply ı
  ·intro h r
   rw[p,Đ] at r
   obtain ⟨q,y,rfl⟩:=r
   rw[Ε]
   intro j
   have:=b q y j
   rw[abs_lt] at this
   rw[ϕ]
   exact this
  ·intro _ _ _;exact À
 have v:0 ≤ ∏ j,∑ g∈ⅇ (-(a j:ℤ)) (a j),𝓞 (a j) (α j*g):=
  ἣ λ j _=>ē λ g _=>𝔗 (è _) _
 have o:0 ≤ e:=è _
 have w:(0:ℝ) ≤ J k s X:=è _
 calc (∑ m∈X,‖W k X (λ j=>α j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s)
    ≤  (∑ h∈d,(𝓼 k s X h:ℝ)*‖W k X (𝓹 α h)‖)^(2*s):=
       à t f _
  _ ≤ (∑ h∈d,(𝓼 k s X h:ℝ))^(2*s-2)*(∑ h∈d,(𝓼 k s X h:ℝ)^2)*
        (∑ h∈d,‖W k X (𝓹 α h)‖^(2*s)):=u
  _ ≤ e^(2*s-2)*((J k s X:ℝ)*e)*
       ((J k s X:ℝ)*∏ j,∑ g∈ⅇ (-(a j:ℤ)) (a j),𝓞 (a j) (α j*g)):=by
      rw[𝔴]
      apply å (Û l (ũ o _)) n
       (ē λ _ _=>À)  À 
  _ = e^(2*s-1)*(J k s X:ℝ)^2*
       ∏ j,∑ g∈ⅇ (-(a j:ℤ)) (a j),𝓞 (a j) (α j*g):=by
      rw[(Â:2*s-1=(2*s-2)+1),œ]
      ring
def ψ (t x:ℝ):ℝ:=-(t/(2*c2))*Ù x
lemma 𝔦 (t:ℝ) {n:ℕ} (a:1 ≤ n):
  (n:ℂ)^(-((t:ℂ)*ŝ))=𝓘 (ψ t n):=by
 have b:(n:ℂ)≠0:=by exact_mod_cast (Â:n≠0)
 rw[Ϭ b,𝓘,ψ]
 have c:Complex.log (n:ℂ)=((Ù n:ℝ):ℂ):=by
  rw[ ←  Ἑ,ϭ (è n)]
 rw[c]
 congr 1
 have d:(c2:ℂ)≠0:=É Ί
 push_cast
 field_simp
lemma 𝓻 (g:ℕ → ℂ) (N a:ℕ) (h:N ≤ a):
  ∑ n∈ⅆ N a,(g n-g (n+1))=g (N+1)-g (a+1):=by
 induction a,h using Nat.le_induction with
 | base=>simp
 | succ m hm ih=>
  rw[Finset.sum_Ioc_succ_top hm,ih]
  ring
lemma 𝓿 (f:ℕ → ℂ) (b:∀ n,‖f n‖ ≤ 1) (N a y:ℕ):
  ‖∑ n∈ⅆ N a,f n-∑ n∈ⅆ N a,f (n+y)‖ ≤ 2*y:=by
 induction y with
 | zero=>simp
 | succ y ih=>
  have c:‖∑ n∈ⅆ N a,f (n+y)-∑ n∈ⅆ N a,f (n+(y+1))‖ ≤ 2:=by
   rcases ğ N a with h | h
   ·rw[ ←  ϑ]
    have e:∀ n,f (n+y)-f (n+(y+1))=(λ m=>f (m+y)) n-(λ m=>f (m+y)) (n+1):=by
     intro n; simp only; ring_nf
    simp_rw[e]
    rw[𝓻 _ N a h]
    refine (ĺ _ _).trans ?_
    linarith[b (N+1+y),b (a+1+y)]
   ·rw[s0  Â ]
    simp
  calc ‖∑ n∈ⅆ N a,f n-∑ n∈ⅆ N a,f (n+(y+1))‖
     ≤  ‖∑ n∈ⅆ N a,f n-∑ n∈ⅆ N a,f (n+y)‖+
        ‖∑ n∈ⅆ N a,f (n+y)-∑ n∈ⅆ N a,f (n+(y+1))‖:=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
   _ ≤ 2*y+2:=Ĝ ih c
   _=2*((y+1:ℕ):ℝ):=È
def 𝓢 (t:ℝ) (k:ℕ) (n:ℝ):ⅅ k → ℝ:=
 λ j=>-(t/(2*c2))*(-1)^(j.val)/((j.val+1)*n^(j.val+1))
lemma ao0 (t:ℝ) (k:ℕ) {n y:ℝ} (a:0<n) (b:0 ≤ y) (c:2*y ≤ n):
  |ψ t (n+y)-ψ t n-∑ j:ⅅ k,𝓢 t k n j*y^(j.val+1)| ≤ 
   |t|/c2*(y/n)^(k+1):=by
 set x:=-(y/n) with f
 have d:|x|=y/n:=by rw[f,ϊ,ö (ė b a.le)]
 have h:|x| ≤ 1/2:=by rw[d,ç a];exact Á
 have l:|x|<1:=Á
 have o:=Real.abs_log_sub_add_sum_range_le l k
 have p:Ù (n+y)=Ù n+Ù (1-x):=by
  rw[ ←  û a.ne' (by rw[f]; have:=ė b a.le; linarith)]
  congr 1
  rw[f];exact Ç
 have e:∑ j:ⅅ k,𝓢 t k n j*y^(j.val+1)=
   (t/(2*c2))*∑ i∈ħ k,x^(i+1)/(i+1):=by
  rw[í,
    ←  Ὗ (λ i=>t/(2*c2)*(x^(i+1)/(i+1))) k]
  apply Þ rfl
  intro i _
  simp only[𝓢]
  rw[f,neg_pow (y/n),Ľ y n]
  field_simp
  ring
 have g:ψ t (n+y)-ψ t n-∑ j:ⅅ k,𝓢 t k n j*y^(j.val+1)=
   -(t/(2*c2))*((∑ i∈ħ k,x^(i+1)/(i+1))+Ù (1-x)):=by
  rw[e,ψ,ψ,p]
  ring
 rw[g,Ŝ,ϊ,abs_div,é (À:(0:ℝ)<2*c2)]
 have q:=ī
 have r:|x|^(k+1)/(1-|x|) ≤ 2*(y/n)^(k+1):=by
  rw[ç  Á , ←  d]
  have:0 ≤ |x|^(k+1):=À
  exact Å
 calc |t|/(2*c2)*|(∑ i∈ħ k,x^(i+1)/(i+1))+Ù (1-x)|
    ≤  |t|/(2*c2)*(2*(y/n)^(k+1)):=
       Û (o.trans r)  À 
  _=|t|/c2*(y/n)^(k+1):=by field_simp
lemma ag6 (x:ℝ):‖𝓘 x-1‖ ≤ 2*c2*|x|:=by
 unfold 𝓘
 have:=Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*c2*x)
 rw[î,Ŝ,é (À:(0:ℝ)<2*c2)] at this
 exact this
lemma ai6 (t:ℝ) (k M:ℕ) {n:ℝ} (a:0<n) (b:2*(M:ℝ)^2 ≤ n):
  ‖∑ m₁∈Icc (1:ℤ) M,∑ m₂∈Icc (1:ℤ) M,𝓘 (ψ t (n+(m₁:ℝ)*m₂))‖ ≤ 
   ∑ m₁∈Icc (1:ℤ) M,‖W k (Icc 1 M) (λ j=>𝓢 t k n j*(m₁:ℝ)^(j.val+1))‖+
    (M:ℝ)^2*(2*|t| *((M:ℝ)^2/n)^(k+1)):=by
 set X:=Icc (1:ℤ) M with s
 have q:∀ m∈X,(1:ℝ) ≤ m∧(m:ℝ) ≤ M:=by
  intro m l
  rw[s,ã] at l
  exact ⟨by exact_mod_cast l.1,by exact_mod_cast l.2⟩
 have v:∀ m₁∈X,∀ m₂∈X,
   ‖𝓘 (ψ t (n+(m₁:ℝ)*m₂))-𝓘 (ψ t n)*
    𝓘 (𝓰 (λ j=>𝓢 t k n j*(m₁:ℝ)^(j.val+1)) (𝓩 k m₂))‖ ≤ 
    2*|t| *((M:ℝ)^2/n)^(k+1):=by
  intro m₁ o m₂ p
  obtain ⟨E,B⟩:=q m₁ o
  obtain ⟨F,D⟩:=q m₂ p
  set y:=(m₁:ℝ)*m₂ with u
  have c:0 ≤ y:=À
  have d:y ≤ (M:ℝ)^2:=by rw[u,sq]; exact å B D  Á   Á 
  have f:2*y ≤ n:=Á
  have w:=ao0 t k a c f
  have g:𝓰 (λ j=>𝓢 t k n j*(m₁:ℝ)^(j.val+1)) (𝓩 k m₂)=
    ∑ j:ⅅ k,𝓢 t k n j*y^(j.val+1):=by
   unfold 𝓰 𝓩
   apply Þ rfl
   intro j _
   rw[u,Ĉ]
   push_cast
   ring
  rw[g, ←  𝔂]
  set r:=ψ t (n+y)-ψ t n-∑ j:ⅅ k,𝓢 t k n j*y^(j.val+1) with A
  have e:ψ t (n+y)=(ψ t n+∑ j:ⅅ k,𝓢 t k n j*y^(j.val+1))+r:=by
   rw[A]; ring
  rw[e,𝔂, ←  mul_sub_one,ä,𝔚,Ġ]
  refine (ag6 r).trans ?_
  have h:(y/n)^(k+1) ≤ ((M:ℝ)^2/n)^(k+1):=
   à (ė c a.le) (ĸ d a.le) _
  have x:=ī
  calc 2*c2*|r| ≤ 2*c2*(|t|/c2*(y/n)^(k+1)):=
        Û w  À 
   _=2*|t| *(y/n)^(k+1):=by field_simp
   _ ≤ 2*|t| *((M:ℝ)^2/n)^(k+1):=
       Û h  À 
 have z:∑ m₁∈X,∑ m₂∈X,𝓘 (ψ t (n+(m₁:ℝ)*m₂))=
   𝓘 (ψ t n)*∑ m₁∈X,W k X (λ j=>𝓢 t k n j*(m₁:ℝ)^(j.val+1))+
   ∑ m₁∈X,∑ m₂∈X,(𝓘 (ψ t (n+(m₁:ℝ)*m₂))-𝓘 (ψ t n)*
    𝓘 (𝓰 (λ j=>𝓢 t k n j*(m₁:ℝ)^(j.val+1)) (𝓩 k m₂))):=by
  simp only[W,í,ϑ]
  ring
 rw[z]
 refine (Ē _ _).trans (Ĝ ?_ ?_)
 ·rw[ä,𝔚,Ġ]
  exact Ą _ _
 ·refine (Ą _ _).trans ?_
  calc ∑ m₁∈X,‖∑ m₂∈X,(𝓘 (ψ t (n+(m₁:ℝ)*m₂))-𝓘 (ψ t n)*
        𝓘 (𝓰 (λ j=>𝓢 t k n j*(m₁:ℝ)^(j.val+1)) (𝓩 k m₂)))‖
     ≤  ∑ m₁∈X,∑ a1m∈X,2*|t| *((M:ℝ)^2/n)^(k+1):=by
        apply â
        intro m₁ o
        refine (Ą _ _).trans (â λ m₂ p=>v m₁ o m₂ p)
   _ = (M:ℝ)^2*(2*|t| *((M:ℝ)^2/n)^(k+1)):=by
       rw[ð,ð,s,Ζ,ø,ø]
       simp only[add_sub_cancel_right,Ἢ]
       ring
def 𝓣 (n:ℕ):ℝ:=((4*n:ℕ):ℝ)^(8*n^3)
lemma 𝔢 {n:ℕ} (a:1 ≤ n):1 ≤ 𝓣 n:=by
 unfold 𝓣
 apply ĕ
 exact_mod_cast (Â:1 ≤ 4*n)
lemma 𝖐 {n a:ℕ} (b:1 ≤ n) (h:n ≤ a):𝓣 n ≤ 𝓣 a:=by
 unfold 𝓣
 calc ((4*n:ℕ):ℝ)^(8*n^3) ≤ ((4*a:ℕ):ℝ)^(8*n^3):=
       à (è _) (by exact_mod_cast (Â:4*n ≤ 4*a)) _
  _ ≤ ((4*a:ℕ):ℝ)^(8*a^3):=by
      apply Ÿ (by exact_mod_cast (Â:1 ≤ 4*a))
      have:=ŗ h 3
      omega
lemma a5y (k s:ℕ) (a:1 ≤ k):
  ((k^k)^(k+s))^2*(k^k)^(4*(k+s)^2) ≤ (4*(k+s))^(8*(k+s)^3):=by
 have e:((k^k)^(k+s))^2*(k^k)^(4*(k+s)^2)=
   k^(k*(k+s)*2+k*(4*(k+s)^2)):=by
  rw[ ←  Ū, ←  Ū, ←  Ū, ←  ū]; ring_nf
 rw[e]
 calc k^(k*(k+s)*2+k*(4*(k+s)^2))
    ≤  (4*(k+s))^(k*(k+s)*2+k*(4*(k+s)^2)):=
       ŗ  Â  _
  _ ≤ (4*(k+s))^(8*(k+s)^3):=by
      apply Θ  Â 
      have b:k ≤ k+s:=Â
      have c:1 ≤ k+s:=Â
      have d:k*(k+s) ≤ (k+s)^2:=by rw[sq]; exact Ι _ b
      have f:k*(k+s)^2 ≤ (k+s)^3:=by
       rw[(Ä:(k+s)^3=(k+s)*(k+s)^2)]
       exact Ι _ b
      have g:(k+s)^2 ≤ (k+s)^3:=Θ c  Ã 
      exact Å
lemma a5z (k s:ℕ) (b:2 ≤ k) (c:1 ≤ s):
  ((k+s).factorial)^2*k.factorial*4^(2*s+k*(k-1)/2)*4^(4*(k+s)^2) ≤ 
   (4*(k+s))^(8*(k+s)^3):=by
 obtain ⟨n,l⟩:∃ n,n=k+s:=⟨_,rfl⟩
 rw[ ←  l]
 have d:3 ≤ n:=Â
 have f:n.factorial ≤ (4*n)^n:=
  (ὲ n).trans (ŗ  Â  _)
 have e:k.factorial ≤ (4*n)^n:=(Nat.factorial_le  Â ).trans f
 have g:∀ a:ℕ,4^a ≤ (4*n)^a:=λ a=>ŗ  Â  a
 have h:2*s+k*(k-1)/2 ≤ 2*n^2:=by
  have o:k*(k-1)/2 ≤ k*(k-1):=Ϙ _ _
  have p:k*(k-1) ≤ n*n:=Ř  Â   Â 
  have q:s ≤ n:=Â
  have j:2*n ≤ n*n:=Å
  rw[sq]; omega
 calc (n.factorial)^2*k.factorial*4^(2*s+k*(k-1)/2)*4^(4*n^2)
    ≤  ((4*n)^n)^2*(4*n)^n*(4*n)^(2*n^2)*(4*n)^(4*n^2):=
       Ř (Ř (Ř (ŗ f 2) e)
        ((g _).trans (Θ  Â  h))) (g _)
  _ = (4*n)^(n*2+n+2*n^2+4*n^2):=by
      rw[ ←  Ū, ←  ū, ←  ū, ←  ū]
  _ ≤ (4*n)^(8*n^3):=by
      apply Θ  Â 
      have j:3*n ≤ n^2:=Å
      have r:3*n^2 ≤ n^3:=by
       rw[(Ä:n^3=n*n^2)]; exact Ι _ d
      exact Å
lemma a50 (k s:ℕ) (a:2 ≤ k) (b:1 ≤ s):
  4^(k-1)*((k-1)*2)^(k+s)*k.factorial ≤ (4*(k+s))^(8*(k+s)^3):=by
 obtain ⟨n,e⟩:∃ n,n=k+s:=⟨_,rfl⟩
 rw[ ←  e]
 have c:3 ≤ n:=Â
 have d:k.factorial ≤ (4*n)^n:=
  (ὲ k).trans ((ŗ  Â  _).trans
   (Θ  Â   Â ))
 calc 4^(k-1)*((k-1)*2)^n*k.factorial
    ≤  (4*n)^n*(4*n)^n*(4*n)^n:=
       Ř (Ř
        ((ŗ (Â:4 ≤ 4*n) _).trans
         (Θ  Â  (Â:k-1 ≤ n)))
        (ŗ (Â:(k-1)*2 ≤ 4*n) n)) d
  _=(4*n)^(n+n+n):=by rw[ ←  ū, ←  ū]
  _ ≤ (4*n)^(8*n^3):=by
      apply Θ  Â 
      have f:n ≤ n^3:=Nat.le_self_pow  Ã  n
      omega
lemma 𝖞 {k s:ℕ} {Δ C:ℝ} (a:2 ≤ k) (b:1 ≤ s) (c:0 ≤ Δ)
  (hΔ:Δ ≤ (k:ℝ)^2) (d:0 ≤ C):𝓸 k s Δ C ≤ 3*𝓣 (k+s)*(C+1):=by
 have l:(2:ℝ) ≤ k:=É a
 have o:(1:ℝ) ≤ s:=É b
 set n:=k+s with A
 have p:(n:ℝ)=k+s:=by rw[A];exact È
 set Δ':=max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k) with j
 have q:0 ≤ 1-1/(k:ℝ):=by rw[ϩ,č  Á ];exact Á
 have r:1-1/(k:ℝ) ≤ 1:=by linarith[(À:(0:ℝ) ≤ 1/(k:ℝ))]
 have t:0 ≤ Δ':=Ğ (ô q c) (ï _ _)
 have u:Δ' ≤ (k:ℝ)^2:=by
  apply max_le
  ·exact Å
  ·have:0 ≤ ((s:ℝ)+1)/k:=by positivity
   exact Å
 have v:|2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ'| ≤ ((4*n^2:ℕ):ℝ):=by
  push_cast
  rw[𝒻]
  constructor <;> nlinarith
 have e:|2*(s:ℝ)-k*(k+1)/2+Δ| ≤ ((4*n^2:ℕ):ℝ):=by
  push_cast
  rw[𝒻]
  constructor <;> nlinarith
 have f:(1:ℝ) ≤ ((k^k:ℕ):ℝ):=by exact_mod_cast ὶ _ _  Â 
 have g:((k^k:ℕ):ℝ)^|2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ'| ≤ 
   ((k^k:ℕ):ℝ)^(4*n^2):=by
  rw[ ←  ă _ (4*n^2)]
  exact ò f v
 have h:(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ| ≤ (4:ℝ)^(4*n^2):=by
  rw[ ←  ă _ (4*n^2)]
  exact ò  Ã  e
 have w:(((k^k:ℕ):ℝ)^(k+s))^2*((k^k:ℕ):ℝ)^(4*n^2) ≤ 𝓣 n:=by
  unfold 𝓣
  exact_mod_cast a5y k s  Â 
 have x:((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
   (4:ℝ)^(4*n^2) ≤ 𝓣 n:=by
  unfold 𝓣
  exact_mod_cast a5z k s a b
 have y:(4:ℝ)^(k-1)*(((k-1:ℕ):ℝ)*2)^(k+s)*k.factorial ≤ 𝓣 n:=by
  unfold 𝓣
  exact_mod_cast a50 k s a b
 have z:1 ≤ 𝓣 n:=𝔢  Â 
 unfold 𝓸
 rw[ ←  j]
 have B:(((k^k:ℕ):ℝ)^(k+s))^2*((k^k:ℕ):ℝ)^
   |2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ'| ≤ 𝓣 n:=
  Ğ (Û g  À ) w
 have D:((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
   (C*(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|) ≤ 𝓣 n*C:=by
  have:=Û h
   (show (0:ℝ) ≤ ((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)
    by positivity)
  calc ((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
        (C*(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|)
    = C*(((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
        (4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|):=Ä
   _ ≤ C*𝓣 n:=Û (this.trans x) d
   _=𝓣 n*C:=Ä
 exact Å
def 𝓽 (k:ℕ):ℕ → ℝ
 | 0=>k.factorial
 | τ+1=>𝓸 k (k*(τ+1)) (𝓺 k τ) (𝓽 k τ)
lemma alb {k s:ℕ} {Δ C:ℝ} (a:0 ≤ C):0 ≤ 𝓸 k s Δ C:=by
 unfold 𝓸
 apply add_nonneg (add_nonneg  À  (ô  À 
  (ô a  À )))  À 
lemma 𝕗 (k:ℕ) (a:2 ≤ k):∀ τ:ℕ,0 ≤ 𝓽 k τ∧∀ P:ℕ,1 ≤ P → 
  (J k (k*(τ+1)) (Icc 1 (P:ℤ)):ℝ) ≤ 
   𝓽 k τ*(P:ℝ)^(2*((k*(τ+1):ℕ):ℝ)-k*(k+1)/2+𝓺 k τ):=by
 intro τ
 induction τ with
 | zero=>
  refine ⟨by simp only[𝓽]; positivity,λ P _=>?_⟩
  have h:=𝖍 k P
  simp only[𝓽,𝓺,Į,ó]
  have c:2*(k:ℝ)-k*(k+1)/2+(k:ℝ)*(k-1)/2=(k:ℝ):=Ä
  rw[c,ă]
  exact É h
 | succ τ ih=>
  obtain ⟨b,d⟩:=ih
  refine ⟨alb b, ?_⟩
  have h:=apc a  Å  b d
  rw[(Ä:k+k*(τ+1)=k*(τ+1+1))] at h
  exact h
lemma 𝖏 (k:ℕ) (a:2 ≤ k):∀ τ:ℕ,
  𝓽 k τ+1 ≤ (4*𝓣 (k*(τ+2)))^τ*((k.factorial:ℝ)+1):=by
 intro τ
 induction τ with
 | zero=>simp[𝓽]
 | succ τ ih=>
  have e:=𝔬 k a τ
  have g:(2:ℝ) ≤ k:=É a
  have c:𝓺 k τ ≤ (k:ℝ)^2:=Ð e.2
  have f:=(𝕗 k a τ).1
  have h:=𝖞 (s:=k*(τ+1)) a  Å  e.1 c f
  rw[(Ä:k+k*(τ+1)=k*(τ+2))] at h
  have j:1 ≤ 𝓣 (k*(τ+2)):=𝔢  Å 
  have n:𝓣 (k*(τ+2)) ≤ 𝓣 (k*(τ+1+2)):=𝖐  Å   Å 
  have d:𝓽 k (τ+1)+1 ≤ 4*𝓣 (k*(τ+2))*(𝓽 k τ+1):=by
   show 𝓸 k (k*(τ+1)) (𝓺 k τ) (𝓽 k τ)+1 ≤ _
   exact Å
  have b:(4*𝓣 (k*(τ+2)))^τ ≤ (4*𝓣 (k*(τ+1+2)))^τ:=
   à  Á   Á  _
  have l:(0:ℝ) ≤ (k.factorial:ℝ)+1:=À
  calc 𝓽 k (τ+1)+1 ≤ 4*𝓣 (k*(τ+2))*(𝓽 k τ+1):=d
   _ ≤ 4*𝓣 (k*(τ+1+2))*((4*𝓣 (k*(τ+1+2)))^τ*((k.factorial:ℝ)+1)):=by
       apply å  Á  (ih.trans (ß b l))
        (Ï f)  Á 
   _=(4*𝓣 (k*(τ+1+2)))^(τ+1)*((k.factorial:ℝ)+1):=Ä
lemma alc (k:ℕ) (a:2 ≤ k):∃ s:ℕ,∃ C:ℝ,1 ≤ s∧s ≤ 4*k^3∧0 ≤ C∧
  Ù (C+1) ≤ 100000*(k:ℝ)^14∧∀ P:ℕ,1 ≤ P → 
   (J k s (Icc 1 (P:ℤ)):ℝ) ≤ C*(P:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1):=by
 have A:(2:ℝ) ≤ k:=É a
 have w:(1:ℝ) ≤ k:=Á
 set D:=(k:ℝ)*(k-1)/2 with v
 set τ:=ἴ D+2*k^2 with U
 have c:D ≤ ((k^2:ℕ):ℝ):=by push_cast;exact Å
 have B:ἴ D ≤ k^2:=Nat.ceil_le.mpr c
 have d:τ ≤ 3*k^2:=Â
 have E:𝓺 k τ ≤ 1:=by
  have h:=ane k a (2*k^2)
  rw[ ←  v, ←  U] at h
  refine h.trans ?_
  have F:0 ≤ 1-1/(k:ℝ):=by rw[ϩ,č  Á ];exact Á
  have x:1-1/(k:ℝ) ≤ Ú (-(1/(k:ℝ))):=by
   have:=ŀ (-(1/(k:ℝ)));exact Á
  have f:(1-1/(k:ℝ))^(2*k^2) ≤ Ú (-(2*(k:ℝ))):=by
   calc (1-1/(k:ℝ))^(2*k^2) ≤ (Ú (-(1/(k:ℝ))))^(2*k^2):=
         à F x _
    _=Ú (((2*k^2:ℕ):ℝ)*(-(1/(k:ℝ)))):=(Ī _ _).symm
    _ = Ú (-(2*(k:ℝ))):=by
        congr 1; push_cast; field_simp
  have G:D ≤ Ú (2*(k:ℝ)):=by
   have W:=ŀ (k:ℝ)
   have H:Ú (2*(k:ℝ))=Ú k*Ú k:=by
    rw[ ←  þ]; ring_nf
   rw[H,v]
   nlinarith[ê (k:ℝ)]
  have g:0 ≤ D:=by rw[v];exact Å
  calc (1-1/(k:ℝ))^(2*k^2)*D ≤ Ú (-(2*(k:ℝ)))*Ú (2*(k:ℝ)):=
        å f G g (ê _).le
   _=1:=by rw[ ←  þ]; simp
 obtain ⟨y,V⟩:=𝕗 k a τ
 refine ⟨k*(τ+1),𝓽 k τ,Å, ?_,y, ?_,λ P z=>?_⟩
 ·have:k*(τ+1) ≤ k*(3*k^2+1):=ů _  Â 
  exact Å
 ·
  have j:=𝖏 k a τ
  set n:=k*(τ+2) with α
  have K:1 ≤ n:=Å
  have l:(n:ℝ) ≤ 5*(k:ℝ)^3:=by
   have:n ≤ k*(3*k^2+2):=ů _  Â 
   have h':(n:ℝ) ≤ (k:ℝ)*(3*(k:ℝ)^2+2):=É this
   exact Å
  have o:(τ:ℝ) ≤ 3*(k:ℝ)^2:=É d
  have L:=𝔢 K
  have Y:0<(4*𝓣 n)^τ*((k.factorial:ℝ)+1):=À
  have p:Ù (𝓽 k τ+1) ≤ Ù ((4*𝓣 n)^τ*((k.factorial:ℝ)+1)):=
   õ  Á  j
  rw[û  À   À ,Ā] at p
  have q:Ù (4*𝓣 n) ≤ 3+20000*(k:ℝ)^12:=by
   rw[û  Ã   Á ,𝓣,Ā]
   have Z:Ù 4 ≤ 3:=by
    have:=ĩ (Ã:(0:ℝ)<4);exact Á
   have b:Ù ((4*n:ℕ):ℝ) ≤ 4*(n:ℝ):=by
    have:=ĩ (show (0:ℝ)<((4*n:ℕ):ℝ) by
     exact_mod_cast (Â:0<4*n))
    push_cast at this ⊢;exact Á
   have M:(0:ℝ) ≤ n:=è _
   have N:(n:ℝ)^4 ≤ (5*(k:ℝ)^3)^4:=à M l 4
   push_cast
   have:((8*n^3:ℕ):ℝ)*Ù ((4*n:ℕ):ℝ) ≤ 32*(n:ℝ)^4:=by
    push_cast
    have r:Ù (4*(n:ℝ)) ≤ 4*(n:ℝ):=by push_cast at b; exact b
    have:=Û r (À:(0:ℝ) ≤ 8*(n:ℝ)^3)
    exact Å
   push_cast at this
   exact Å
  have O:Ù ((k.factorial:ℝ)+1) ≤ 1+(k:ℝ)^2:=by
   have Q:((k.factorial:ℝ)+1) ≤ 2*(k:ℝ)^k:=by
    have x:(k.factorial:ℝ) ≤ (k:ℝ)^k:=É (ὲ k)
    have f:(1:ℝ) ≤ (k:ℝ)^k:=ĕ w
    exact Á
   have R:=õ  À  Q
   rw[û  Ã   À ,Ā] at R
   have f:Ù 2 ≤ 1:=by
    have:=ĩ (Ã:(0:ℝ)<2);exact Á
   have hk':Ù (k:ℝ) ≤ k:=by
    have:=ĩ (Á:(0:ℝ)<k);exact Á
   have:(k:ℝ)*Ù k ≤ (k:ℝ)*k:=Û hk'  Á 
   exact Å
  have S:(k:ℝ)^2 ≤ (k:ℝ)^14:=Ÿ w  Ã 
  have T:(τ:ℝ)*Ù (4*𝓣 n) ≤ 3*(k:ℝ)^2*(3+20000*(k:ℝ)^12):=by
   have t:0 ≤ Ù (4*𝓣 n):=Ě  Á 
   exact å o q t  À 
  have e:3*(k:ℝ)^2*(3+20000*(k:ℝ)^12)=9*(k:ℝ)^2+60000*(k:ℝ)^14:=by
   ring
  exact Å
 ·have u:(1:ℝ) ≤ P:=by exact_mod_cast z
  refine (V P z).trans (Û ?_ y)
  apply ò u
  exact Á
lemma 𝖝 (x:ℝ):𝓘 x=bt.ZD.𝓕 x:=by
 unfold 𝓘 bt.ZD.𝓕
 rw[ĝ]
lemma ag7 (t:ℝ) {n:ℕ} (a:1 ≤ n):
  (n:ℂ)^(-((t:ℂ)*ŝ))=
   Ø (bt.ZD.𝓕 (bt.ZD.𝓓 (t/(2*c2)) n)):=by
 rw[𝔦 t a, ←  𝖝, ←  𝔳]
 congr 1
 unfold ψ bt.ZD.𝓓
 ring
lemma ald {t:ℝ} (b:1024 ≤ t) {N a:ℕ} (c:1 ≤ N) (d:(N:ℝ)<t)
  (e:a ≤ 2*N):
  ‖∑ n∈ⅆ N a,(n:ℂ)^(-((t:ℂ)*ŝ))‖ ≤ 
   64*Ü N*t^((1:ℝ)/5):=by
 have o:0<t:=Á
 set τ:=t^((1:ℝ)/5) with l
 have f:τ^5=t:=by
  rw[l, ←  ă, ←  đ o.le];exact Ã
 have g:4 ≤ τ:=by
  have:(4:ℝ)=(1024:ℝ)^((1:ℝ)/5):=by
   rw[(Ã:(1024:ℝ)=4^(5:ℝ)), ←  đ  Ã ];exact Ã
  rw[this,l]
  exact Ķ  Ã  b  Ã 
 have h:0 ≤ 64*Ü N*τ:=À
 rcases ğ a N with v | v7
 ·rw[s0  Â ]
  simp only[ϖ,Χ]
  exact h
 have j:ⅆ N a=Icc (N+1) a:=by
  ext n; simp only[ϲ,ã]; omega
 rw[j]
 have k:∑ n∈Icc (N+1) a,(n:ℂ)^(-((t:ℂ)*ŝ))=
   Ø (∑ n∈Icc (N+1) a,bt.ZD.𝓕 (bt.ZD.𝓓 (τ^5/(2*c2)) n)):=by
  rw[Œ]
  apply Þ rfl
  intro n w
  rw[ã] at w
  rw[f,ag7 t  Â ]
 rw[k,į]
 have p:=bt.ZD.𝔪 g (P:=N+1) (m:=a)  Â   Â   Â 
  (by
   have q:τ^10=t^2:=by rw[(Ä:τ^10=(τ^5)^2),f]
   rw[q]; push_cast; nlinarith)
 have r:(1:ℝ) ≤ N:=É c
 have x:(((N+1:ℕ):ℝ)) ≤ 2*N:=by push_cast;exact Á
 have y:‖∑ n∈Icc (N+1) a,bt.ZD.𝓕 (bt.ZD.𝓓 (τ^5/(2*c2)) n)‖^2 ≤ 
   (64*Ü N*τ)^2:=by
  refine p.trans ?_
  have s:Ü N^2=N:=Ϟ  Á 
  have:(64*Ü N*τ)^2=4096*N*τ^2:=by rw[Ĉ,Ĉ,s]; ring
  rw[this]
  have u:0 ≤ τ^2:=À
  exact Å
 by_contra aor
 push Not at aor
 have z:=á (∑ n∈Icc (N+1) a,bt.ZD.𝓕 (bt.ZD.𝓓 (τ^5/(2*c2)) n))
 exact Å
lemma a56 (t:ℝ) (k M N a:ℕ) (b:1 ≤ M) (c:a ≤ 2*N) (d:2*(M:ℝ)^2 ≤ N):
  ‖∑ n∈ⅆ N a,𝓘 (ψ t n)‖ ≤ 
   (∑ n∈ⅆ N a,∑ m₁∈Icc (1:ℤ) M,
    ‖W k (Icc 1 M) (λ j=>𝓢 t k n j*(m₁:ℝ)^(j.val+1))‖)/(M:ℝ)^2+
   N*(2*|t| *((M:ℝ)^2/N)^(k+1))+2*(M:ℝ)^2:=by
 set X:=Icc (1:ℤ) M with A
 set S:=∑ n∈ⅆ N a,𝓘 (ψ t n) with U
 have T:(0:ℝ)<M:=É b
 have p:(0:ℝ)<N:=Å
 have g:X.card=M:=by rw[A,Ζ]; simp
 have q:((ⅆ N a).card:ℝ) ≤ N:=by
  rw[ό]; exact_mod_cast (Â:a-N ≤ N)
 have z:∀ m∈X,1 ≤ m∧m ≤ M:=λ m B=>by rw[A,ã] at B; exact B
 have r:∀ m₁∈X,∀ f∈X,
   ‖S-∑ n∈ⅆ N a,𝓘 (ψ t ((n:ℝ)+(m₁:ℝ)*f))‖ ≤ 2*(M:ℝ)^2:=by
  intro m₁ x f y
  obtain ⟨O,P⟩:=z m₁ x
  obtain ⟨Q,R⟩:=z f y
  have s:0 ≤ m₁*f:=À
  have l:(((m₁*f).toNat:ℕ):ℝ)=(m₁:ℝ)*f:=by
   have:(((m₁*f).toNat:ℕ):ℤ)=m₁*f:=Ἡ s
   exact É this
  have h:=𝓿 (λ n=>𝓘 (ψ t n)) (λ n=>ő (𝔚 _)) N a (m₁*f).toNat
  have e:∀ n:ℕ,𝓘 (ψ t ((n+(m₁*f).toNat:ℕ):ℝ))=
    𝓘 (ψ t ((n:ℝ)+(m₁:ℝ)*f)):=by
   intro n; push_cast; rw[l]
  simp only[e] at h
  refine h.trans ?_
  rw[l]
  have D:(m₁:ℝ) ≤ M:=É P
  have E:(f:ℝ) ≤ M:=É R
  have F:(1:ℝ) ≤ m₁:=É O
  have G:(1:ℝ) ≤ f:=É Q
  have:(m₁:ℝ)*f ≤ (M:ℝ)^2:=by
   rw[sq]; exact å D E  Á   Á 
  exact Á
 have u:((M:ℂ)^2)*S=
   ∑ m₁∈X,∑ f∈X,(S-∑ n∈ⅆ N a,𝓘 (ψ t ((n:ℝ)+(m₁:ℝ)*f)))+
   ∑ n∈ⅆ N a,∑ m₁∈X,∑ f∈X,𝓘 (ψ t ((n:ℝ)+(m₁:ℝ)*f)):=by
  have H:∑ m₁∈X,∑ f∈X,∑ n∈ⅆ N a,𝓘 (ψ t ((n:ℝ)+(m₁:ℝ)*f))=
    ∑ n∈ⅆ N a,∑ m₁∈X,∑ f∈X,𝓘 (ψ t ((n:ℝ)+(m₁:ℝ)*f)):=by
   calc ∑ m₁∈X,∑ f∈X,∑ n∈ⅆ N a,𝓘 (ψ t ((n:ℝ)+(m₁:ℝ)*f))
     = ∑ m₁∈X,∑ n∈ⅆ N a,∑ f∈X,𝓘 (ψ t ((n:ℝ)+(m₁:ℝ)*f)):=
         Þ rfl (λ m₁ _=>Ĩ)
    _=_:=Ĩ
  rw[ ←  H]
  simp only[ϑ,ð,g,ø]
  ring
 have J:∀ n∈ⅆ N a,‖∑ m₁∈X,∑ f∈X,𝓘 (ψ t ((n:ℝ)+(m₁:ℝ)*f))‖ ≤ 
   ∑ m₁∈X,‖W k X (λ j=>𝓢 t k n j*(m₁:ℝ)^(j.val+1))‖+
    (M:ℝ)^2*(2*|t| *((M:ℝ)^2/N)^(k+1)):=by
  intro n o
  rw[ϲ] at o
  have v:(N:ℝ)<n:=É o.1
  have K:(0:ℝ)<n:=Á
  refine (ai6 t k M K  Á ).trans ?_
  apply Ĝ 𝒹
  apply Û _  À 
  apply Û _  À 
  apply à  À 
  exact Ĺ  À  p v.le
 have L:(M:ℝ)^2*‖S‖ ≤ (M:ℝ)^2*(2*(M:ℝ)^2)+
   ((∑ n∈ⅆ N a,∑ m₁∈X,‖W k X (λ j=>𝓢 t k n j*(m₁:ℝ)^(j.val+1))‖)+
    N*((M:ℝ)^2*(2*|t| *((M:ℝ)^2/N)^(k+1)))):=by
  have o:‖((M:ℂ)^2)*S‖=(M:ℝ)^2*‖S‖:=by
   rw[ä,Ź,Ž]
  rw[ ←  o,u]
  refine (Ē _ _).trans (Ĝ ?_ ?_)
  ·refine (Ą _ _).trans ?_
   calc ∑ m₁∈X,‖∑ f∈X,(S-∑ n∈ⅆ N a,𝓘 (ψ t ((n:ℝ)+(m₁:ℝ)*f)))‖
      ≤  ∑ m₁∈X,∑ a1m∈X,2*(M:ℝ)^2:=by
         apply â
         intro m₁ x
         exact (Ą _ _).trans (â λ f y=>r m₁ x f y)
    _ = (M:ℝ)^2*(2*(M:ℝ)^2):=by
        simp only[ð,g,ø]; ring
  ·refine (Ą _ _).trans ?_
   refine (â J).trans ?_
   rw[ŉ,ð,ø]
   apply Ĝ 𝒹
   apply ß q  À 
 have w:(0:ℝ)<(M:ℝ)^2:=À
 have:‖S‖ ≤ 2*(M:ℝ)^2+((∑ n∈ⅆ N a,∑ m₁∈X,
   ‖W k X (λ j=>𝓢 t k n j*(m₁:ℝ)^(j.val+1))‖)/(M:ℝ)^2+
   N*(2*|t| *((M:ℝ)^2/N)^(k+1))):=by
  rw[ ←  mul_le_mul_iff_of_pos_left w]
  calc (M:ℝ)^2*‖S‖ ≤ _:=L
   _ = (M:ℝ)^2*(2*(M:ℝ)^2+((∑ n∈ⅆ N a,∑ m₁∈X,
       ‖W k X (λ j=>𝓢 t k n j*(m₁:ℝ)^(j.val+1))‖)/(M:ℝ)^2+
       N*(2*|t| *((M:ℝ)^2/N)^(k+1)))):=by
       field_simp
 exact Á
lemma 𝖜 (s:ℕ) (e:1 ≤ s) (I:ℿ ℕ) (X:ℿ ℤ) (a:ℕ → ℤ → ℝ)
  (c:∀ n m,0 ≤ a n m) (b:ℝ) (d:∀ n∈I,∑ m∈X,a n m^(2*s) ≤ b):
  (∑ n∈I,∑ m∈X,a n m)^(2*s) ≤ 
   ((I.card:ℝ)*X.card)^(2*s-1)*((I.card:ℝ)*b):=by
 rw[ ←  Finset.sum_product']
 have h:=Ὼ (s:=I ×ˢ X) (f:=λ p=>a p.1 p.2)
  (λ p _=>c _ _) (2*s-1)
 rw[(Â:2*s-1+1=2*s),ϔ] at h
 push_cast at h
 rcases (À:(0:ℝ) ≤ (I.card:ℝ)*X.card).eq_or_lt with j | tj
 ·have k:(I ×ˢ X).card=0:=by
   rw[ϔ];exact É j.symm
  rw[Ὡ.mp k,ϖ,zero_pow  Â ]
  rw[ ←  j,zero_pow  Â ,𝒿]
 rw[ç (ą tj _)] at h
 have g:∑ p∈I ×ˢ X,a p.1 p.2^(2*s) ≤ (I.card:ℝ)*b:=by
  rw[Ŗ]
  calc ∑ n∈I,∑ m∈X,a n m^(2*s) ≤ ∑ _n∈I,b:=â d
   _=(I.card:ℝ)*b:=by rw[ð,ø]
 calc (∑ p∈I ×ˢ X,a p.1 p.2)^(2*s) ≤ 
       (∑ p∈I ×ˢ X,a p.1 p.2^(2*s))*((I.card:ℝ)*X.card)^(2*s-1):=h
  _ ≤ ((I.card:ℝ)*b)*((I.card:ℝ)*X.card)^(2*s-1):=
      ß g  À 
  _=_:=Ä
lemma 𝖄 (k s M:ℕ) (a:1 ≤ s):
  ∀ q∈𝓔 s (Icc (1:ℤ) M) ×ˢ 𝓔 s (Icc (1:ℤ) M),∀ j:ⅅ k,
   |𝓲 k s q j|<((s*M^(j.val+1):ℕ):ℤ):=by
 intro q c j
 rw[ý] at c
 have d:∀ x∈𝓔 s (Icc (1:ℤ) M),(s:ℤ) ≤ 𝓒 k s x j∧
   𝓒 k s x j ≤ (s:ℤ)*(M:ℤ)^(j.val+1):=by
  intro x e
  have b:∀ i,1 ≤ x i∧x i ≤ M:=λ i=>by
   have:=𝓜.mp e i; rw[ã] at this; exact this
  unfold 𝓒
  constructor
  ·calc (s:ℤ)=∑ _i:ⅅ s,(1:ℤ):=by simp
    _ ≤ ∑ i,x i^(j.val+1):=â λ i _=>ĕ (b i).1
  ·calc ∑ i,x i^(j.val+1) ≤ ∑ _i:ⅅ s,(M:ℤ)^(j.val+1):=
         â λ i _=>à (by linarith[(b i).1]) (b i).2 _
    _=(s:ℤ)*(M:ℤ)^(j.val+1):=Ê
 obtain ⟨f,g⟩:=d q.1 c.1
 obtain ⟨h,l⟩:=d q.2 c.2
 have hs':(1:ℤ) ≤ s:=É a
 unfold 𝓲
 rw[ύ,abs_lt]
 push_cast
 constructor <;> linarith
lemma alx (H:ℕ) (α:ℝ):
  ∑ g∈ⅇ (-(H:ℤ)) H,𝓞 H (α*g) ≤ 4*(H:ℝ)^2:=by
 calc ∑ g∈ⅇ (-(H:ℤ)) H,𝓞 H (α*g) ≤ ∑ _g∈ⅇ (-(H:ℤ)) H,2*(H:ℝ):=
       â λ g _=>𝕙 _ _
  _=((2*H-1:ℕ):ℝ)*(2*H):=by rw[ð,𝕢,ø]
  _ ≤ (2*H)*(2*H):=by
      apply ß _  À 
      have:2*H-1 ≤ 2*H:=Nat.sub_le _ _
      exact É this
  _=4*(H:ℝ)^2:=Ä
lemma ale (n:ℕ):∑ i∈ħ n,2*(i+1)=n*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Ŕ,ih]; ring
lemma 𝖛 (k s M:ℕ):
  ∏ j:ⅅ k,4*(((s*M^(j.val+1):ℕ):ℝ))^2=
   (4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)):=by
 have e:∀ j:ⅅ k,4*(((s*M^(j.val+1):ℕ):ℝ))^2=
   (4*(s:ℝ)^2)*(M:ℝ)^(2*(j.val+1)):=by
  intro j;exact È
 simp_rw[e]
 rw[ὥ,ἤ,Ἕ,Α,
  ϗ,Ĉ, ←  Ū]
 congr 2
 rw[Ὗ (λ i=>2*(i+1)) k]
 exact ale k
lemma a1q (k s M:ℕ) (l:1 ≤ s) (n:1 ≤ M) (α:ⅅ k → ℝ) {C e:ℝ} (_:0 ≤ C)
  (o:(J k s (Icc (1:ℤ) M):ℝ) ≤ C*(M:ℝ)^e)
  (c d:ⅅ k) (p:c≠d) {a b:ℝ} (_:0 ≤ a) (_:0 ≤ b)
  (f:∑ g∈ⅇ (-((s*M^(c.val+1):ℕ):ℤ)) ((s*M^(c.val+1):ℕ):ℤ),
    𝓞 ((s*M^(c.val+1):ℕ):ℝ) (α c*g) ≤ 
    4*(((s*M^(c.val+1):ℕ):ℝ))^2*a)
  (h:∑ g∈ⅇ (-((s*M^(d.val+1):ℕ):ℤ)) ((s*M^(d.val+1):ℕ):ℤ),
    𝓞 ((s*M^(d.val+1):ℕ):ℝ) (α d*g) ≤ 
    4*(((s*M^(d.val+1):ℕ):ℝ))^2*b):
  (∑ m∈Icc (1:ℤ) M,‖W k (Icc 1 M) (λ j=>α j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s) ≤ 
   (M:ℝ)^((((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)+2*e)*
    (C^2*((4:ℝ)^k*(s:ℝ)^(2*k))*(a*b)):=by
 set u:ⅅ k → ℕ:=λ j=>s*M^(j.val+1) with F
 have H:=𝖟 k s l (Icc (1:ℤ) M) α u (𝖄 k s M l)
 have x:((𝓔 s (Icc (1:ℤ) M) ×ˢ 𝓔 s (Icc (1:ℤ) M)).card:ℝ)=(M:ℝ)^(2*s):=by
  rw[ϔ]
  have v:=𝔖 s M
  push_cast[v]
  ring
 rw[x] at H
 set G:ⅅ k → ℝ:=λ j=>(if j=c then a else 1)*(if j=d then b else 1) with w
 have y:∀ j:ⅅ k,∑ g∈ⅇ (-(u j:ℤ)) (u j),𝓞 (u j) (α j*g) ≤ 
   4*((u j:ℕ):ℝ)^2*G j:=by
  intro j
  by_cases v:j=c
  ·subst v
   simp only[w,if_neg p,ó]
   exact f
  ·by_cases h2:j=d
   ·subst h2
    simp only[w,if_neg v,Ġ]
    exact h
   ·simp only[w,if_neg v,if_neg h2,ó]
    exact alx _ _
 have z:∏ j,G j=a*b:=by
  rw[w,ὥ,Ὲ,Ὲ]
 have A:∏ j,∑ g∈ⅇ (-(u j:ℤ)) (u j),𝓞 (u j) (α j*g) ≤ 
   ((4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)))*(a*b):=by
  calc ∏ j,∑ g∈ⅇ (-(u j:ℤ)) (u j),𝓞 (u j) (α j*g)
     ≤  ∏ j,(4*((u j:ℕ):ℝ)^2*G j):=by
        apply ἠ
        ·intro j _
         exact ē λ g _=>𝔗 (è _) _
        ·intro j _; exact y j
   _=(∏ j:ⅅ k,4*((u j:ℕ):ℝ)^2)*∏ j,G j:=ὥ
   _ = ((4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)))*(a*b):=by
       rw[z,F,𝖛]
 have K:(0:ℝ)<M:=É n
 have B:(0:ℝ) ≤ J k s (Icc (1:ℤ) M):=è _
 have D:((J k s (Icc (1:ℤ) M):ℝ))^2 ≤ C^2*(M:ℝ)^(2*e):=by
  calc ((J k s (Icc (1:ℤ) M):ℝ))^2 ≤ (C*(M:ℝ)^e)^2:=à B o 2
   _ = C^2*(M:ℝ)^(2*e):=by
       rw[Ĉ, ←  ă ((M:ℝ)^e) 2, ←  đ K.le]
       push_cast; ring_nf
 have E:0 ≤ ∏ j,∑ g∈ⅇ (-(u j:ℤ)) (u j),𝓞 (u j) (α j*g):=
  ἣ λ j _=>ē λ g _=>𝔗 (è _) _
 refine H.trans ?_
 calc ((M:ℝ)^(2*s))^(2*s-1)*((J k s (Icc (1:ℤ) M):ℝ))^2*
       ∏ j,∑ g∈ⅇ (-(u j:ℤ)) (u j),𝓞 (u j) (α j*g)
   ≤ ((M:ℝ)^(2*s))^(2*s-1)*(C^2*(M:ℝ)^(2*e))*
       (((4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)))*(a*b)):=by
       apply å (Û D  À ) A E  À 
  _ = (M:ℝ)^((((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)+2*e)*
        (C^2*((4:ℝ)^k*(s:ℝ)^(2*k))*(a*b)):=by
      rw[ù K,ă,ū,Ū]
      ring
lemma 𝖚 {t:ℝ} (a:0<t) (k:ℕ) {n:ℝ} (b:0<n) (j:ⅅ k):
  |𝓢 t k n j|=t/(2*c2*((j.val:ℝ)+1)*n^(j.val+1)):=by
 unfold 𝓢
 rw[abs_div,Ŝ,ϊ,abs_pow,ϊ,abs_one,Ϫ,ó,
  é (À:(0:ℝ)<t/(2*c2)),
  é (À:(0:ℝ)<((j.val:ℝ)+1)*n^(j.val+1))]
 field_simp
lemma 𝕒 (H:ℕ) {α B HB:ℝ} (a:α≠0) (hα:|α| ≤ 1/2) (b:1 ≤ H*|α|)
  (c:|α| ≤ B) (d:(H:ℝ) ≤ HB):
  ∑ g∈ⅇ (-(H:ℤ)) H,𝓞 H (α*g) ≤ 4*(H:ℝ)^2*(25*B*(1+Ù HB)):=by
 have h:=aqy α a hα H b
 have e:0< |α|:=ᾤ.mpr a
 have f:(0:ℝ)<H:=by
  by_contra h0; push Not at h0
  have:(H:ℝ)=0:=le_antisymm h0 (è _)
  rw[this,𝒿] at b;exact Á
 have j:Ù (1/|α|) ≤ Ù HB:=by
  apply õ  À 
  rw[ç e]
  exact Å
 have k:0 ≤ Ù (1/|α|):=Ě (by rw[ë e]; linarith)
 calc ∑ g∈ⅇ (-(H:ℤ)) H,𝓞 H (α*g)
    ≤  100*(H:ℝ)^2*|α| *(1+Ù (1/|α|)):=h
  _ ≤ 100*(H:ℝ)^2*B*(1+Ù HB):=by
      apply å (Û c  À )  Á 
        Á   Å 
  _=4*(H:ℝ)^2*(25*B*(1+Ù HB)):=Ä
lemma ag9 {x:ℝ} (a:0 ≤ x):Ù x ≤ 2*Ü x:=by
 have h:=Ῑ a (Ã:(0:ℝ)<1/2)
 rw[ ←  ų] at h
 exact Á
lemma aha:(4:ℝ) ≤ Ú 2:=by
 have a:=Ἰ
 have:Ú 2=Ú 1*Ú 1:=by rw[ ←  þ];exact Ã
 exact Å
lemma afv {q:ℝ} (a:1 ≤ q):8*q ≤ Ú (3*q):=by
 have d:Ú (3*q)=Ú q^3:=by
  rw[ ←  Ī];exact Ã
 have b:1+q ≤ Ú q:=by have:=ŀ q;exact Á
 have e:(1+q)^3 ≤ Ú q^3:=à  Á  b 3
 have c:0 ≤ q^2+4*q-1:=Å
 have f:=ô (ϩ.mpr a) c
 have g:(1+q)^3-8*q=(q-1)*(q^2+4*q-1):=Ä
 exact Á
lemma 𝕞 {t L u x:ℝ} {N M s k n:ℕ} (j:ⅅ k) (c:0<t) (d:0<L)
  (v:(0:ℝ)<N) (a:(N:ℝ)=Ú L) (b:t=Ú (u*L))
  (e:x=Ú (49/100*L)) (w:2 ≤ x) (f:x/2 ≤ M) (g:(1:ℝ) ≤ s)
  (h:(N:ℝ)<n) (l:(n:ℝ) ≤ 2*N) (o:20/9 ≤ u)
  (p:u ≤ (j.val:ℝ)+1) (r:(j.val:ℝ)+1 ≤ u+2)
  (y:5*((j.val:ℝ)+1) ≤ 6/1000*L):
  𝓢 t k n j≠0∧|𝓢 t k n j| ≤ 1/2∧
   1 ≤ ((s*M^(j.val+1):ℕ):ℝ)*|𝓢 t k n j|∧
   |𝓢 t k n j| ≤ t/(N:ℝ)^(j.val+1):=by
 have F:(0:ℝ)<n:=Á
 have D:=𝖚 c k F j
 set q:=j.val+1 with U
 have z:(q:ℝ)=(j.val:ℝ)+1:=by rw[U];exact È
 have V:=ī
 have G:(1:ℝ) ≤ (j.val:ℝ)+1:=by have:=è (α:=ℝ) j.val;exact Á
 have A:2 ≤ 2*c2*((j.val:ℝ)+1):=Ð ἀ
 have H:(N:ℝ)^q ≤ (n:ℝ)^q:=à v.le h.le q
 have B:(0:ℝ)<(n:ℝ)^q:=ą F q
 have W:(n:ℝ)^q ≤ 2*c2*((j.val:ℝ)+1)*(n:ℝ)^q:=by
  have:=ß A B.le
  exact Á
 have Y:t ≤ (N:ℝ)^q:=by
  rw[b,a, ←  Ī]
  apply ÿ.mpr
  rw[z]
  exact ß p d.le
 have J:|𝓢 t k n j| ≤ t/(N:ℝ)^q:=by
  rw[D]
  apply Ĺ c.le  À 
  exact H.trans W
 refine ⟨?_, ?_, ?_,J⟩
 ·intro δ
  have E:|𝓢 t k n j|=0:=by rw[δ,abs_zero]
  rw[D] at E
  have:0<t/(2*c2*((j.val:ℝ)+1)*(n:ℝ)^q):=À
  exact Á
 ·rw[D,ç  À ]
  have:=ß A B.le
  exact Á
 ·rw[D]
  have K:(x/2)^q ≤ (M:ℝ)^q:=à  Á  f q
  have O:(n:ℝ)^q ≤ (2*N)^q:=à F.le l q
  have P:(0:ℝ)<2^q:=À
  have Q:(2:ℝ)^q*2^q ≤ Ú ((q:ℝ)*2):=by
   rw[ ←  Ĉ,Ī]
   exact à  Ã  (by norm_num; exact aha) q
  have R:2*c2*((j.val:ℝ)+1) ≤ Ú (3*q):=by
   have E:2*c2*((j.val:ℝ)+1) ≤ 8*(q:ℝ):=by
    rw[z]; nlinarith[ἂ]
   exact E.trans (afv (by rw[z]; exact G))
  have ε:3*(q:ℝ)+(q:ℝ)*2+q*L ≤ u*L+q*(49/100*L):=by
   rw[z]
   have E:=ß r d.le
   have ζ:=ß o d.le
   exact Å
  have S:2*c2*((j.val:ℝ)+1)*(2*(N:ℝ))^q ≤ t *(x/2)^q:=by
   have Z:(2*(N:ℝ))^q=2^q*Ú (q*L):=by
    rw[Ĉ,a, ←  Ī]
   have β:(x/2)^q=Ú (q*(49/100*L))/2^q:=by
    rw[Ľ,e, ←  Ī]
   rw[Z,β,b,ᾡ,ë P]
   calc 2*c2*((j.val:ℝ)+1)*(2^q*Ú (q*L))*2^q
     = (2*c2*((j.val:ℝ)+1))*Ú (q*L)*(2^q*2^q):=Ä
    _ ≤ Ú (3*q)*Ú (q*L)*Ú ((q:ℝ)*2):=by
        apply å (ß R (ê _).le) Q
          À   À 
    _ = Ú (3*q+(q:ℝ)*2+q*L):=by
        rw[ ←  þ, ←  þ]; ring_nf
    _ ≤ Ú (u*L+q*(49/100*L)):=ÿ.mpr  Á 
    _=Ú (u*L)*Ú (q*(49/100*L)):=þ _ _
  have γ:2*c2*((j.val:ℝ)+1)*(n:ℝ)^q ≤ t *(M:ℝ)^q:=by
   calc 2*c2*((j.val:ℝ)+1)*(n:ℝ)^q
      ≤  2*c2*((j.val:ℝ)+1)*(2*(N:ℝ))^q:=
         Û O  À 
    _ ≤ t *(x/2)^q:=S
    _ ≤ t *(M:ℝ)^q:=Û K c.le
  rw[ᾡ,ë  À ,Ġ]
  push_cast
  have T:0 ≤ (M:ℝ)^q:=À
  have:t *(M:ℝ)^q ≤ (s:ℝ)*(M:ℝ)^q*t:=by
   have:=ß g (ô T c.le)
   exact Á
  exact Á
lemma aly {t:ℝ} {N b:ℕ} (d:2 ≤ N) (f:(N:ℝ)<t) (c:b ≤ 2*N)
  (g:Ù N/Ù t ≤ 9/20)
  (l:10^50*(Ù t/Ù N)^14 ≤ Ù N):
  ‖∑ n∈ⅆ N b,(n:ℂ)^(-((t:ℂ)*ŝ))‖ ≤ 
   (N:ℝ)^(1-(1/10^18)*(Ù N/Ù t)^6):=by
 have hNR:(2:ℝ) ≤ N:=É d
 have v:(0:ℝ)<N:=Á
 have t8:0<t:=Á
 set L:=Ù N with H
 set T:=Ù t with ace
 have w:0<L:=Ξ  Á 
 have hLT:L<T:=Real.log_lt_log v f
 have ua:0<T:=Á
 set u:=T/L with hu
 have x8:1 ≤ u:=by rw[hu,ë w];exact Á
 have θ:20/9 ≤ u:=by
  rw[hu,ë w]
  have:=g; rw[ç ua] at this;exact Á
 have a1s:L/T=1/u:=by rw[hu]; field_simp
 have be5:1 ≤ u^14:=ĕ x8
 have a6b:(10:ℝ)^50 ≤ L:=Ğ  Á  l
 have ι:∀ a:ℝ,(N:ℝ)^a=Ú (a*L):=by
  intro a; rw[Ś v,ĝ]
 have B:t=Ú (u*L):=by
  rw[hu,ὄ _ w.ne',ace,Ŏ t8]
 have y:(N:ℝ)=Ú L:=by rw[H,Ŏ v]
 set k:ℕ:=⌈50*u⌉₊+100 with hk
 have hk2:2 ≤ k:=Â
 have a6c:50*u+100 ≤ (k:ℝ):=by
  rw[hk]; push_cast; linarith[ĳ (50*u)]
 have κ:(k:ℝ) ≤ 150*u:=by
  rw[hk]; push_cast
  have:=Ō (Á:0 ≤ 50*u)
  exact Á
 have A:(1:ℝ) ≤ k:=Á
 have S:10^19*(k:ℝ)^14 ≤ L:=by
  have o:(k:ℝ)^14 ≤ (150*u)^14:=à  Á  κ 14
  have p:(150*u)^14=150^14*u^14:=Ä
  have U:(10:ℝ)^19*150^14 ≤ 10^50:=Ã
  have h4:=ß U (À:(0:ℝ) ≤ u^14)
  have h5:=Û o (Ã:(0:ℝ) ≤ 10^19)
  rw[p] at h5
  exact Á
 have ν:(k:ℝ) ≤ (k:ℝ)^14:=by
  calc (k:ℝ)=(k:ℝ)^1:=(𝓃 _).symm
   _ ≤ (k:ℝ)^14:=Ÿ A  Ã 
 obtain ⟨s,C,uu,hs4,x9,a1t,hJ⟩:=alc k hk2
 have q:(1:ℝ) ≤ s:=É uu
 have V:(s:ℝ) ≤ 4*(k:ℝ)^3:=É hs4
 set x:=(N:ℝ)^((49:ℝ)/100) with hx
 have z:x=Ú (49/100*L):=ι _
 have ξ:2 ≤ x:=by
  rw[z]; have:=ŀ (49/100*L);exact Á
 set M:ℕ:=⌊x⌋₊ with hM
 have ρ:(M:ℝ) ≤ x:=Ű  Á 
 have σ:x/2 ≤ M:=by
  have:=ϵ x
  rw[ ←  hM] at this
  exact Á
 have Y:(1:ℝ) ≤ M:=Á
 have w6:1 ≤ M:=É Y
 have K:(0:ℝ)<M:=Á
 have τ:Ù M ≤ 49/100*L:=by
  have:=õ K ρ
  rwa[z,Ϝ] at this
 have φ:(M:ℝ)^2 ≤ Ú (98/100*L):=by
  calc (M:ℝ)^2 ≤ x^2:=à  Á  ρ 2
   _=Ú (98/100*L):=by rw[z, ←  Ī]; congr 1;exact È
 have hMN:2*(M:ℝ)^2 ≤ N:=by
  rw[y]
  have o:Ú L=Ú (98/100*L)*Ú (2/100*L):=by
   rw[ ←  þ]; ring_nf
  have p:2 ≤ Ú (2/100*L):=by
   have:=ŀ (2/100*L);exact Á
  rw[o]
  have:=Û p (ê (98/100*L)).le
  exact Á
 set r:ℕ:=⌈u⌉₊ with bdf
 have α:u ≤ r:=ĳ u
 have χ:(r:ℝ)<u+1:=Ō  Á 
 have bbt:2 ≤ r:=by
  have:(2:ℝ)<r:=Á
  exact É this.le
 have azc:r+1<k:=by
  have:((r+1:ℕ):ℝ)<k:=by push_cast;exact Á
  exact É this
 set O:ⅅ k:=⟨r-1,Â⟩ with at8
 set P:ⅅ k:=⟨r,Â⟩ with at9
 have hj:O≠P:=by
  intro h; have:=ā Fin.val h; simp[at8,at9] at this; omega
 have ω:O.val+1=r:=by simp[at8]; omega
 have aub:P.val+1=r+1:=by simp[at9]
 have β:(O.val:ℝ)+1=r:=É ω
 have γ:(P.val:ℝ)+1=r+1:=É aub
 have aq4:5*((r:ℝ)+1) ≤ 6/1000*L:=by
  have:(r:ℝ)+1 ≤ k:=by
   have:((r+1:ℕ):ℝ) ≤ k:=É azc.le
   push_cast at this; exact this
  exact Á
 set Λ:=1+Ù (((s*M^k:ℕ):ℝ)) with hΛ
 have a6d:(1:ℝ) ≤ ((s*M^k:ℕ):ℝ):=by
  push_cast; exact ῷ q (ĕ Y)
 have azd:1 ≤ Λ:=by have:=Ě a6d;exact Á
 have a1u:Λ ≤ (k:ℝ)*L:=by
  rw[hΛ]
  push_cast
  rw[û  Á   À ,Ā]
  have o:Ù s ≤ s:=by
   have:=ĩ (Á:(0:ℝ)<s);exact Á
  have p:(k:ℝ)*Ù M ≤ (k:ℝ)*(49/100*L):=
   Û τ  Á 
  have be6:(k:ℝ)^3 ≤ (k:ℝ)^15:=Ÿ A  Ã 
  have bdg:(1:ℝ) ≤ (k:ℝ)^15:=ĕ A
  have hkL:=Û S (Á:(0:ℝ) ≤ k)
  have e:(k:ℝ)*(10^19*(k:ℝ)^14)=10^19*(k:ℝ)^15:=Ä
  rw[e] at hkL
  exact Á
 have aze:((s*M^(O.val+1):ℕ):ℝ) ≤ ((s*M^k:ℕ):ℝ)∧
   ((s*M^(P.val+1):ℕ):ℝ) ≤ ((s*M^k:ℕ):ℝ):=by
  constructor <;> push_cast <;> apply Û _  Á  <;>
   apply Ÿ Y <;> omega
 have hNq:t ≤ (N:ℝ)^r:=by
  rw[B,y, ←  Ī]
  apply ÿ.mpr
  exact ß α w.le
 set X:=Icc (1:ℤ) M with hX
 set g₁:ℝ:=25*1*Λ with ao1
 set g₂:ℝ:=25*(1/(N:ℝ))*Λ with ao2
 set e:ℝ:=2*(s:ℝ)-k*(k+1)/2+1 with he
 set R:ℝ:=(((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)+2*e with hEM
 have a6e:R=4*(s:ℝ)^2+2*s+2:=by
  rw[hEM,he]
  have:(((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)=
    2*(s:ℝ)*(2*s-1)+k*(k+1):=by
   rw[Nat.cast_add,ἲ,š  Â ];exact È
  rw[this]; ring
 set Q:ℝ:=(C+1)^2*((4:ℝ)^k*(s:ℝ)^(2*k))*(g₁*g₂) with hQ
 have azf:0<Λ:=Ó azd
 have hC1:0<C+1:=Ó x9
 have D:0<g₁:=by rw[ao1];exact À
 have E:0<g₂:=by rw[ao2];exact À
 have ε:0<(C+1)^2:=ą hC1 2
 have F:(0:ℝ)<(4:ℝ)^k:=À
 have G:(0:ℝ)<(s:ℝ)^(2*k):=ą (Ó q) _
 have hQ0:0<Q:=by rw[hQ]; exact ġ (ġ ε (ġ F G)) (ġ D E)
 set δ:ℝ:=1/(400*(s:ℝ)^2) with uf
 have a6f:Ù g₁=Ù 25+Ù Λ:=by
  rw[show g₁=25*Λ by rw[ao1]; ring,û  Ã  azf.ne']
 have a6g:Ù g₂=Ù 25+Ù Λ-L:=by
  rw[show g₂=25*Λ/N by rw[ao2]; ring,ŵ  À  v.ne',
   û  Ã  azf.ne',H]
 have a1v:Ù Q=2*Ù (C+1)+k*Ù 4+2*k*Ù s+
   2*Ù 25+2*Ù Λ-L:=by
  rw[hQ,û (ġ ε (ġ F G)).ne' (ġ D E).ne',
   û ε.ne' (ġ F G).ne',û F.ne' G.ne',
   û D.ne' E.ne',a6f,a6g,Ā,Ā,Ā]
  exact È
 have abd:2*Ù M+Ù Q+L/100+4*(s:ℝ)^2*Ù 3 ≤ 0:=by
  rw[a1v]
  have l4:Ù 4 ≤ 3:=by
   have:=ĩ (Ã:(0:ℝ)<4); linarith only[this]
  have l3:Ù 3 ≤ 2:=by
   have:=ĩ (Ã:(0:ℝ)<3); linarith only[this]
  have l25:Ù 25 ≤ 24:=by
   have:=ĩ (Ã:(0:ℝ)<25); linarith only[this]
  have ls:Ù s ≤ 4*(k:ℝ)^3:=by
   have:=ĩ (show (0:ℝ)<s by linarith only[q])
   exact Õ this V
  have lΛ:Ù Λ ≤ L/1000:=by
   refine (ag9 (Ó azd)).trans ?_
   have o:Λ ≤ ((L/2000)^2):=by
    have a6h:(k:ℝ) ≤ L/(4*10^6):=by
     rw[ë  Ã ]; linarith only[S,ν,A]
    have p:=ß a6h w.le
    have e:L/(4*10^6)*L=(L/2000)^2:=Ä
    linarith only[p,e,a1u]
   have p:=ĵ o
   rw[ķ (Ó w)] at p
   exact Ó p
  have hk4:(k:ℝ)^4 ≤ (k:ℝ)^14:=Ÿ A  Ã 
  have hk6:(k:ℝ)^6 ≤ (k:ℝ)^14:=Ÿ A  Ã 
  have ζ:(s:ℝ)^2 ≤ 16*(k:ℝ)^6:=by
   have:=à (Ó q) V 2
   have e:(4*(k:ℝ)^3)^2=16*(k:ℝ)^6:=Ä
   exact Õ this e
  have hks:(k:ℝ)*Ù s ≤ (k:ℝ)*(4*(k:ℝ)^3):=
   Û ls (Ó A)
  have a6i:=Ě (Ã:(1:ℝ) ≤ 3)
  have a1w:(s:ℝ)^2*Ù 3 ≤ 16*(k:ℝ)^6*2:=
   å ζ l3 a6i  À 
  have a6j:(k:ℝ)*Ù 4 ≤ (k:ℝ)*3:=
   Û l4 (Ó A)
  have a6k:(k:ℝ)*(4*(k:ℝ)^3)=4*(k:ℝ)^4:=Ä
  linarith only[a1t,a6j,hks,a6k,l25,lΛ,a1w,hk4,hk6,ν,A,S,τ,w]
 have ahu:0<δ:=by rw[uf];exact À
 have a6l:δ ≤ 1/400:=by
  rw[uf,ñ  À   Ã ]
  have:=ĕ (n:=2) q
  exact Ó this
 have a6m:(N:ℝ)*(2*|t| *((M:ℝ)^2/N)^(k+1)) ≤ 2:=by
  have o:(M:ℝ)^2/N ≤ Ú (-(2/100*L)):=by
   rw[ç v,y, ←  þ]
   refine φ.trans (ő ?_)
   congr 1; ring
  have p:((M:ℝ)^2/N)^(k+1) ≤ Ú (-(2/100*L))^(k+1):=
   à  À  o _
  rw[ ←  Ī] at p
  rw[é t8]
  have U:(N:ℝ)*t *Ú (((k+1:ℕ):ℝ)*-(2/100*L)) ≤ 1:=by
   rw[y,B, ←  þ, ←  þ]
   apply ἁ.mpr
   push_cast
   have:=ß a6c w.le
   exact Õ this w
  calc (N:ℝ)*(2*t *((M:ℝ)^2/N)^(k+1))
     ≤  (N:ℝ)*(2*t *Ú (((k+1:ℕ):ℝ)*-(2/100*L))):=by
        apply Û _ v.le
        exact Û p  À 
   _=2*((N:ℝ)*t *Ú (((k+1:ℕ):ℝ)*-(2/100*L))):=Ä
   _ ≤ 2:=Ó U
 have au3:2+2*(M:ℝ)^2 ≤ 2/3*Ú ((1-δ)*L):=by
  have o:Ú ((1-δ)*L) ≥ Ú (98/100*L)*10:=by
   have p:(1-δ)*L ≥ 98/100*L+175/10000*L:=by
    have:=ß a6l w.le
    exact Ó this
   have U:Ú (175/10000*L) ≥ 10:=by
    have:=ŀ (175/10000*L); linarith only[this,a6b]
   calc Ú ((1-δ)*L) ≥ Ú (98/100*L+175/10000*L):=
         ÿ.mpr p
    _=Ú (98/100*L)*Ú (175/10000*L):=þ _ _
    _ ≥ Ú (98/100*L)*10:=
        Û U (ê _).le
  have h4:1 ≤ Ú (98/100*L):=ᾁ  À 
  linarith only[o,h4,φ]
 have a6n:(1/10^18)*(Ù N/Ù t)^6 ≤ δ:=by
  rw[ ←  H, ←  ace,a1s,uf,one_div_pow,one_div_mul_one_div]
  have ζ:(s:ℝ)^2 ≤ 16*150^6*u^6:=by
   have o:(s:ℝ) ≤ 4*(150*u)^3:=
    V.trans (Û
     (à (Ó A) κ 3)  Ã )
   have p:=à (Ó q) o 2
   have e:(4*(150*u)^3)^2=16*150^6*u^6:=Ä
   exact Õ p e
  apply Ϥ  À 
  have U:(400:ℝ)*(16*150^6) ≤ 10^18:=Ã
  have h4:=ß U (À:(0:ℝ) ≤ u^6)
  exact Õ h4 ζ
 have uq:Ú ((1-δ)*L) ≤ 
   (N:ℝ)^(1-(1/10^18)*(Ù N/Ù t)^6):=by
  rw[ι]
  apply ÿ.mpr
  have:=ß a6n w.le
  exact Ó this
 have hJM:(J k s (Icc (1:ℤ) M):ℝ) ≤ (C+1)*(M:ℝ)^e:=by
  have o:=hJ M w6
  have hMe:0 ≤ (M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1):=ě K.le _
  rw[he]
  have e2:(C+1)*(M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1)=
    C*(M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1)+
     (M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1):=Ä
  linarith only[o,hMe,e2]
 have hYn:∀ n∈ⅆ N b,
   (∑ m∈X,‖W k X (λ j=>𝓢 t k n j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s) ≤ 
    (M:ℝ)^R*Q:=by
  intro n η
  rw[ϲ] at η
  have hnR:(N:ℝ)<n:=É η.1
  have ao4:(n:ℝ) ≤ 2*N:=É (Ğ η.2 c)
  obtain ⟨a0,a1,a2,a3⟩:=𝕞 (s:=s) (M:=M) O t8 w v y B z ξ
   σ q hnR ao4 θ (by rw[β]; exact α) (by rw[β]; linarith only[χ])
   (by rw[β]; linarith only[aq4])
  obtain ⟨b0,b1,b2,b3⟩:=𝕞 (s:=s) (M:=M) P t8 w v y B z ξ
   σ q hnR ao4 θ (by rw[γ]; linarith only[α]) (by rw[γ]; linarith only[χ])
   (by rw[γ]; exact aq4)
  have hB1:|𝓢 t k n O| ≤ 1:=by
   refine a3.trans ?_
   rw[č  À ,ω]
   exact hNq
  have hB2:|𝓢 t k n P| ≤ 1/(N:ℝ):=by
   refine b3.trans ?_
   rw[aub,œ,ñ  À  v,Ġ]
   exact ß hNq v.le
  have ajh:=𝕒 (s*M^(O.val+1)) a0 a1 a2 hB1 aze.1
  have aji:=𝕒 (s*M^(P.val+1)) b0 b1 b2 hB2 aze.2
  rw[ ←  hΛ] at ajh aji
  exact a1q k s M uu w6 (𝓢 t k n) hC1.le hJM O P hj D.le E.le ajh aji
 set Yb:ℝ:=Ú ((R*Ù M+Ù Q)/(2*s)) with hYb
 have azg:Ù ((M:ℝ)^R*Q)=R*Ù M+Ù Q:=by
  rw[û (Ų K _).ne' hQ0.ne',ἄ K]
 have a6o:∀ n∈ⅆ N b,
   ∑ m∈X,‖W k X (λ j=>𝓢 t k n j*(m:ℝ)^(j.val+1))‖^(2*s) ≤ Yb:=by
  intro n η
  set Yv:=∑ m∈X,‖W k X (λ j=>𝓢 t k n j*(m:ℝ)^(j.val+1))‖^(2*s) with hYv
  have a6p:0 ≤ Yv:=ē λ _ _=>by positivity
  rcases a6p.eq_or_lt with h0 | tj
  ·rw[ ←  h0]; exact (ê _).le
  ·have o:=õ (ą tj _) (hYn n η)
   rw[Ā,azg] at o
   have p:Ù Yv ≤ (R*Ù M+Ù Q)/(2*s):=by
    rw[ë  À ]; push_cast at o; linarith only[o]
   calc Yv=Ú (Ù Yv):=(Ŏ tj).symm
    _ ≤ Yb:=ÿ.mpr p
 set Z:=∑ n∈ⅆ N b,∑ m∈X,‖W k X (λ j=>𝓢 t k n j*(m:ℝ)^(j.val+1))‖ with hZ
 have a1x:=𝖜 s uu (ⅆ N b) X
  (λ n m=>‖W k X (λ j=>𝓢 t k n j*(m:ℝ)^(j.val+1))‖) (λ _ _=>á _)
  Yb a6o
 have aq5:((ⅆ N b).card:ℝ) ≤ N:=by
  rw[ό]; exact_mod_cast (Â:b-N ≤ N)
 have ag8:(X.card:ℝ)=M:=by rw[hX,Ζ]; simp
 have azh:Z^(2*s) ≤ ((N:ℝ)*M)^(2*s-1)*((N:ℝ)*Yb):=by
  refine a1x.trans ?_
  rw[ag8]
  apply å (à (ô (è _) K.le)
   (ß aq5 K.le) _)
   (ß aq5 (ê _).le)
   (ô (è _) (ê _).le)
   (ũ (ô v.le K.le) _)
 have a6q:Z ≤ Ú ((1-δ)*L+2*Ù M-Ù 3):=by
  have hZ0:0 ≤ Z:=ē λ _ _=>ē λ _ _=>á _
  rcases hZ0.eq_or_lt with h0 | tj
  ·rw[ ←  h0]; exact (ê _).le
  have o:=õ (ą tj _) azh
  rw[Ā,û  À   À ,Ā,
   û v.ne' K.ne',û v.ne' (ê _).ne',
   Ϝ, ←  H] at o
  have xc:(0:ℝ)<s:=Ó q
  have azi:(1-δ)*L+2*Ù M-Ù 3-
    (((2*s-1:ℕ):ℝ)*(L+Ù M)+(L+(R*Ù M+Ù Q)/(2*s)))/
     ((2*s:ℕ):ℝ)=
    -(2*Ù M+Ù Q+L/100+4*(s:ℝ)^2*Ù 3)/
     (4*(s:ℝ)^2):=by
   rw[a6e,uf,š  Â ]
   push_cast
   field_simp
   ring
  have hdiv:0 ≤ -(2*Ù M+Ù Q+L/100+4*(s:ℝ)^2*Ù 3)/
    (4*(s:ℝ)^2):=ė (Ó abd)  À 
  have p:Ù Z ≤ (((2*s-1:ℕ):ℝ)*(L+Ù M)+
    (L+(R*Ù M+Ù Q)/(2*s)))/((2*s:ℕ):ℝ):=by
   rw[ë  À ]
   push_cast at o ⊢
   exact Ó o
  have a1y:Ù Z ≤ (1-δ)*L+2*Ù M-Ù 3:=by
   linarith only[p,azi,hdiv]
  calc Z=Ú (Ù Z):=(Ŏ tj).symm
   _ ≤ _:=ÿ.mpr a1y
 have hS:=a56 t k M N b w6 c hMN
 have a6r:∑ n∈ⅆ N b,(n:ℂ)^(-((t:ℂ)*ŝ))=∑ n∈ⅆ N b,𝓘 (ψ t n):=by
  apply Þ rfl
  intro n η
  rw[ϲ] at η
  exact 𝔦 t  Â 
 rw[a6r]
 have hZM:Z/(M:ℝ)^2 ≤ Ú ((1-δ)*L)/3:=by
  rw[ç  À ]
  refine a6q.trans (ő ?_)
  rw[Real.exp_sub,þ,Ŏ (Ã:(0:ℝ)<3),
   show 2*Ù M=Ù ((M:ℝ)^2) by rw[Ā]; push_cast; ring,
   Ŏ  À ]
  ring
 linarith only[hS,hZM,a6m,au3,uq]
lemma afw (t:ℝ) (N a:ℕ) (b:a ≤ 2*N):
  ‖∑ n∈ⅆ N a,(n:ℂ)^(-((t:ℂ)*ŝ))‖ ≤ N:=by
 refine (Ą _ _).trans ?_
 have h:∀ n∈ⅆ N a,‖(n:ℂ)^(-((t:ℂ)*ŝ))‖=1:=by
  intro n c
  rw[ϲ] at c
  rw[𝔦 t  Â ,𝔚]
 rw[Þ rfl h,ð,ø,ó,ό]
 exact_mod_cast (Â:a-N ≤ N)
lemma aq6:bt.ar8.ES 6 14:=by
 refine ⟨1/10^18,À,10^50,⌈Ú 2000⌉₊,0,λ t _ N K M d e=>?_⟩
 have j:Ú 2000 ≤ N:=Nat.ceil_le.mp M
 have k:(2:ℝ) ≤ N:=by
  have:=ŀ (2000:ℝ);exact Á
 have l:2 ≤ N:=É k
 have h:(0:ℝ)<N:=Á
 have x:0<t:=Á
 set L:=Ù N with J
 set T:=Ù t with v
 have y:0<L:=Ξ  Á 
 have z:L<T:=Real.log_lt_log h d
 have n:0<T:=Á
 have A:2000 ≤ L:=by
  have o:=õ (ê _) j
  rwa[Ϝ] at o
 set b:=L/T with w
 have p:0<b:=Ἄ y n
 have q:b ≤ 1:=by rw[w,č n];exact Á
 have D:b^6 ≤ 1:=pow_le_one₀ p.le q
 have c:∀ a:ℝ,(N:ℝ)^a=Ú (a*L):=by
  intro a; rw[Ś h,ĝ]
 have E:1 ≤ Ú (10^50/b^14):=ᾁ  À 
 have r:0 ≤ (N:ℝ)^(1-1/10^18*b^6):=ě h.le _
 have f:∀ B:ℝ,B ≤ (N:ℝ)^(1-1/10^18*b^6) → 
   B ≤ Ú (10^50/b^14)*(N:ℝ)^(1-1/10^18*b^6):=by
  intro B O
  exact Å
 by_cases abh:b ≤ 9/20
 ·by_cases u5:10^50*(T/L)^14 ≤ L
  ·exact f _ (aly l d e abh u5)
  ·
   push Not at u5
   refine (afw t N K e).trans ?_
   have g:(T/L)^14=1/b^14:=by rw[w,Ľ,Ľ]; field_simp
   have F:(N:ℝ)=(N:ℝ)^(1/10^18*b^6)*(N:ℝ)^(1-1/10^18*b^6):=by
    rw[ ←  ù h];exact Ã
   have o:(N:ℝ)^(1/10^18*b^6) ≤ Ú (10^50/b^14):=by
    rw[c]
    apply ÿ.mpr
    have:10^50/b^14=10^50*(T/L)^14:=by rw[g]; ring
    rw[this]
    exact Å
   calc (N:ℝ)=(N:ℝ)^(1/10^18*b^6)*(N:ℝ)^(1-1/10^18*b^6):=F
    _ ≤ _:=ß o r
 ·
  push Not at abh
  apply f
  have s:(1024:ℝ) ≤ t:=by
   have:(1024:ℝ) ≤ N:=by
    have:=ŀ (2000:ℝ);exact Á
   exact Á
  refine (ald s  Â  d e).trans ?_
  have G:Ü N=Ú (L/2):=by
   rw[ų,c]; ring_nf
  have u:t^((1:ℝ)/5)=Ú (T/5):=by
   rw[Ś x, ←  v]; ring_nf
  have g:T ≤ 20/9*L:=by
   have:=abh; rw[w,Ἅ n] at this;exact Á
  rw[G,u,c]
  have H:(64:ℝ) ≤ Ú (L/25):=by
   have:=ŀ (L/25);exact Á
  calc 64*Ú (L/2)*Ú (T/5)
     ≤  Ú (L/25)*Ú (L/2)*Ú (T/5):=by
        gcongr
   _=Ú (L/25+L/2+T/5):=by rw[ ←  þ, ←  þ]
   _ ≤ Ú ((1-1/10^18*b^6)*L):=by
       apply ÿ.mpr
       exact Å
end bt.aow
lemma bt.aow.ao5:bt.abw.ZFR:=
 bt.ar8.aft  Ã  bt.aow.aq6
end


section
namespace BridgeTest
open Complex Real Filter Finset Topology bt.ZD

abbrev Z := {ρ : ℂ // ⅈ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}
def R (x : ℝ) (ρ : ℂ) : ℂ :=
  (x : ℂ) * ((1 - 1 / (x : ℂ)) / (2 - ρ) - ((x : ℂ) ^ ρ / (ρ * (ρ + 1)) - 1 / ρ + (x : ℂ) ^ (-1 : ℂ) / (1 + ρ)))
def Φ (x : ℝ) (ρ : ℂ) : ℂ := (x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))
def Δ (x h : ℝ) (ρ : ℂ) : ℂ := Φ (x + 2 * h) ρ - 2 * Φ (x + h) ρ + Φ x ρ
abbrev m (ρ : ℂ) : ℝ := (𝒞 ⅈ ρ : ℝ)

lemma 𝔇 (ρ : ℂ) : 𝓙 ρ = 0 ↔ ⅈ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
  have hΛne : ∀ {s : ℂ}, 1 ≤ s.re → ⅎ s ≠ 0 := λ {s} hs h =>
    ł hs (by rw [𝓊 (λ b => by simp [b] at hs; linarith), h, 𝓅])
  refine ⟨λ hρ => ?_, λ ⟨𝓖, b, h1⟩ => ?_⟩
  · have s0 : ρ ≠ 0 := λ h => by simp [h, 𝓙] at hρ
    have a : ρ ≠ 1 := λ h => by simp [h, 𝓙] at hρ
    rw [𝓥 s0 a] at hρ
    have hΛ : ⅎ ρ = 0 := (ᾠ.mp hρ).resolve_left (ϋ s0 (ć.mpr a))
    refine ⟨by rw [𝓊 s0, hΛ, 𝓅], ?_, ?_⟩
    · by_contra h; exact hΛne (s := 1 - ρ)  Ì  (by rw [𝓉, hΛ])
    · by_contra h; exact hΛne (𝓁.mp h) hΛ
  · have s0 : ρ ≠ 0 := λ h => by simp [h] at b
    have a : ρ ≠ 1 := λ h => by simp [h] at h1
    rw [𝓊 s0, div_eq_zero_iff] at 𝓖
    rw [𝓥 s0 a, 𝓖.resolve_right (𝓈 b), 𝒾]

lemma 𝓾 {x : ℝ} (a : 0 < x) (ρ : ℂ) :
    R x ρ = ((x : ℂ) - 1) / (2 - ρ) - Φ x ρ + (x : ℂ) / ρ - 1 / (1 + ρ) := by
  have b : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr a.ne'
  unfold R Φ; rw [ž _ _ b, Ἒ, cpow_neg_one]
  linear_combination (-(1 / (2 - ρ) + 1 / (1 + ρ))) * mul_inv_cancel₀ b

lemma 𝓧 {F : ℿ Z} {S' : Set ℂ} (a : S'.Finite) (h : ∀ ρ ∈ F, ρ.1 ∈ S') :
    ∑ ρ ∈ F, m ρ.1 ≤ ∑ᶠ ρ ∈ S', m ρ := by
  rw [← ϳ (f := m) (g := Subtype.val) (λ _ _ _ _ e => Subtype.ext e)]
  exact 𝔭 a λ z 𝓖 => by rcases Đ.mp 𝓖 with ⟨ρ, hρ, rfl⟩; exact h ρ hρ

lemma 𝔒 {x : ℝ} (b : 1 ≤ x) {ρ : ℂ} (a : 0 < ρ.re) (c : ρ.re < 1) (d : 2 ≤ |ρ.im|) :
    ‖R x ρ‖ ≤ (x ^ 2 + 6 * x + 6) / |ρ.im| ^ 2 := by
  have s0 : ρ ≠ 0 := λ h => by simp [h] at a
  have g : 1 + ρ ≠ 0 := λ h => by have := ā re h; simp at this;exact Á
  have j : 2 - ρ ≠ 0 := λ h => by have := ā re h; simp at this;exact Á
  rw [𝓾  Á , show ((x : ℂ) - 1) / (2 - ρ) - Φ x ρ + (x : ℂ) / ρ - 1 / (1 + ρ) =
    ((2 * (x : ℂ) - 3) * ρ + 2 * (x : ℂ)) / ((2 - ρ) * ρ * (1 + ρ)) - Φ x ρ by field_simp [s0, g, j]; ring]
  have nr : |ρ.im| ≤ ‖ρ‖ := Ę ρ
  have n1 : |ρ.im| ≤ ‖1 + ρ‖ := by simpa using Ę (1 + ρ)
  have n2 : |ρ.im| ≤ ‖2 - ρ‖ := by simpa using Ę (2 - ρ)
  have nρ : ‖ρ‖ ≤ 2 * |ρ.im| := by have := ύ ρ; rw [é a] at this;exact Á
  have n : ‖((2 * (x : ℂ) - 3) * ρ + 2 * (x : ℂ)) / ((2 - ρ) * ρ * (1 + ρ))‖ ≤ (6 * x + 6) / |ρ.im| ^ 2 := by
    rw [Ħ, ä, ä]
    have k : ‖2 * (x : ℂ) - 3‖ ≤ 2 * x + 3 := by
      rw [show 2 * (x : ℂ) - 3 = ((2 * x - 3 : ℝ) : ℂ) by push_cast; rfl, ĉ, î]; exact 𝒻.mpr ⟨Á, by linarith⟩
    have l : ‖2 * (x : ℂ)‖ = 2 * x := by
      rw [show 2 * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; rfl, ĉ, î, é  Á ]
    have e : ‖(2 * (x : ℂ) - 3) * ρ + 2 * (x : ℂ)‖ ≤ (6 * x + 6) * |ρ.im| := by
      have := (Ē _ _).trans (Ĝ ((ä _ _).le.trans (å k nρ (á _)  Á )) l.le);exact Å
    have f : |ρ.im| ^ 3 ≤ ‖2 - ρ‖ * ‖ρ‖ * ‖1 + ρ‖ := by
      have := å (å n2 nr  Á  (á _)) n1  Á   À ; linarith [(Ä:|ρ.im| ^ 3 = |ρ.im| * |ρ.im| * |ρ.im|)]
    exact (Ὀ  À  e  À  f).trans_eq (by field_simp)
  have o : ‖Φ x ρ‖ ≤ x ^ 2 / |ρ.im| ^ 2 := by
    unfold Φ; rw [Ħ, ä, Ὃ  Á ]; simp only [add_re, one_re]
    exact Ὀ  À  ((ò b (Á: ρ.re + 1 ≤ 2)).trans (by rw [(Ã:(2 : ℝ) = ((2 : ℕ) : ℝ)), ă]))
       À  (by rw [sq]; exact å nr (by simpa [add_comm] using n1)  Á  (á _))
  linarith [ĺ (((2 * (x : ℂ) - 3) * ρ + 2 * (x : ℂ)) / ((2 - ρ) * ρ * (1 + ρ))) (Φ x ρ),(Ä:(6 * x + 6) / |ρ.im| ^ 2 + x ^ 2 / |ρ.im| ^ 2 = (x ^ 2 + 6 * x + 6) / |ρ.im| ^ 2)]

lemma 𝓭 {x h : ℝ} (c : 0 < x) (d : 0 ≤ h) {ρ : ℂ} (e : 0 < ρ.re) (j : ρ.re < 1) :
    ‖Δ x h ρ‖ ≤ h ^ 2 * x ^ (ρ.re - 1) := by
  have s0 : ρ ≠ 0 := λ h => by simp [h] at e
  have n : ρ ≠ -1 := λ h => by have := ā re h; simp at this;exact Á
  have o : ∀ {a b : ℝ}, 0 < a → a ≤ b → ‖((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤ (b - a) * a ^ (ρ.re - 1) := λ {a b} ha hab => by
    have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := λ y : ℝ => (y : ℂ) ^ ρ / ρ) (f' := λ u : ℝ => (u : ℂ) ^ (ρ - 1)) (C := a ^ (ρ.re - 1))
      (λ u k => by simpa [sub_add_cancel] using (hasDerivAt_ofReal_cpow_const' (Ń ha k.1).ne' (r := ρ - 1) (λ h => s0 (by linear_combination h))).hasDerivWithinAt)
      (λ u k => by rw [Ὃ (Ń ha k.1)]; simpa using ţ ha k.1  Á )
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    rw [← sub_div, î, ö  Á ] at this;exact Á
  have dΦ : ∀ {u : ℝ}, 0 < u → 𝒱 (λ y : ℝ => Φ y ρ) ((u : ℂ) ^ ρ / ρ) u := λ {u} k => by
    have := (hasDerivAt_ofReal_cpow_const' k.ne' (r := ρ) n).div_const ρ
    rwa [show (λ y : ℝ => (y : ℂ) ^ (ρ + 1) / (ρ + 1) / ρ) = λ y : ℝ => Φ y ρ by ext y; unfold Φ; rw [div_div, ĝ]] at this
  set g : ℝ → ℂ := λ u => Φ (u + h) ρ - Φ u ρ
  have := (convex_Icc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := λ u : ℝ => (((u + h : ℝ) : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ) (C := h * x ^ (ρ.re - 1))
    (λ u k => by
      have h1' : 𝒱 (λ y : ℝ => Φ (y + h) ρ) (((u + h : ℝ) : ℂ) ^ ρ / ρ) u := by
        simpa [Function.comp_def] using (dΦ (Ï k.1)).scomp u ((hasDerivAt_id' u).add_const h)
      have l := h1'.sub (dΦ (Ń c k.1))
      rw [← sub_div] at l; exact l.hasDerivWithinAt)
    (λ u k => by
      have := o (Ń c k.1) (Á: u ≤ u + h); rw [(Ä:u + h - u = h)] at this
      exact this.trans (Û (ţ c k.1  Á ) d))
    (Set.left_mem_Icc.mpr  Á ) (Set.right_mem_Icc.mpr  Á )
  rw [show g (x + h) - g x = Δ x h ρ by simp [g, Δ,(Ä:x + h + h = x + 2 * h)]; ring,(Ä:x + h - x = h), î, ö d] at this;exact Å
lemma 𝓤 {x h : ℝ} (a : 0 < x) (e : 0 ≤ h) (b : h ≤ x / 4)
    {ρ : ℂ} (f : 0 < ρ.re) (g : ρ.re < 1) (d : 0 < |ρ.im|) :
    ‖Δ x h ρ‖ ≤ 7 * x ^ (ρ.re + 1) / |ρ.im| ^ 2 := by
  have hΦ : ∀ {u : ℝ}, 0 < u → ‖Φ u ρ‖ ≤ u ^ (ρ.re + 1) / |ρ.im| ^ 2 := λ {u} hu => by
    unfold Φ; rw [Ħ, ä, Ὃ hu]; simp only [add_re, one_re]
    exact Ĺ (ě hu.le _)  À  (by rw [sq]; exact å (Ę ρ) (by simpa using Ę (ρ + 1)) d.le (á _))
  have j : ∀ {u c : ℝ}, 0 ≤ u → 1 ≤ c → u ≤ c * x → u ^ (ρ.re + 1) ≤ c ^ 2 * x ^ (ρ.re + 1) := λ {u c} hu hc hle =>
    (Ķ hu hle  Á ).trans (by rw [ģ  Á  a.le]; exact ß ((ò hc (Á: ρ.re + 1 ≤ 2)).trans (by rw [(Ã:(2 : ℝ) = ((2 : ℕ) : ℝ)), ă])) (ě a.le _))
  have k : ‖Δ x h ρ‖ ≤ ‖Φ (x + 2 * h) ρ‖ + 2 * ‖Φ (x + h) ρ‖ + ‖Φ x ρ‖ := by
    have := (Ē (Φ (x + 2 * h) ρ - 2 * Φ (x + h) ρ) (Φ x ρ)).trans (Ĝ (ĺ _ _) 𝒹)
    rwa [ä,(Ã:‖(2 : ℂ)‖ = 2)] at this
  have l := ĸ (j (u := x + 2 * h) (c := 3 / 2)  Á   Ã   Á ) (À: (0 : ℝ) ≤ |ρ.im| ^ 2)
  have h1' := ĸ (j (u := x + h) (c := 5 / 4)  Á   Ã   Á ) (À: (0 : ℝ) ≤ |ρ.im| ^ 2)
  have := hΦ (Á: 0 < x + 2 * h); have := hΦ (Á: 0 < x + h); have := hΦ a
  have n : 0 ≤ x ^ (ρ.re + 1) / |ρ.im| ^ 2 :=À
  linarith [show ((3 / 2 : ℝ) ^ 2 * x ^ (ρ.re + 1)) / |ρ.im| ^ 2 + 2 * (((5 / 4 : ℝ) ^ 2 * x ^ (ρ.re + 1)) / |ρ.im| ^ 2) +
    x ^ (ρ.re + 1) / |ρ.im| ^ 2 = (51 / 8 : ℝ) * (x ^ (ρ.re + 1) / |ρ.im| ^ 2) by ring,(Ä:7 * x ^ (ρ.re + 1) / |ρ.im| ^ 2 = 7 * (x ^ (ρ.re + 1) / |ρ.im| ^ 2))]

lemma 𝓠 {C U : ℝ} (c : 0 < C) (b : Ú 8 ≤ U)
    (a : ∀ T : ℝ, Ú 8 ≤ T → (∑ᶠ ρ ∈ {ρ : ℂ | ⅈ ρ = 0 ∧ (0 : ℝ) ≤ ρ.re ∧ 0 < ρ.re ∧ |ρ.im| ≤ T}, m ρ) ≤ C * T * Ù T) :
    𝒮 (λ ρ : Z => if U < |ρ.1.im| then m ρ.1 / |ρ.1.im| ^ 2 else 0) ∧
    (∑' ρ : Z, if U < |ρ.1.im| then m ρ.1 / |ρ.1.im| ^ 2 else 0) ≤ 16 * C * Ù U / U := by
  have f : 0 < U := (ê 8).trans_le b
  have o : 8 ≤ Ù U := by simpa using õ (ê 8) b
  have e : ∀ K : ℕ, ∑ k ∈ ħ K, (k + 1 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 4 := λ K => by
    have p : ∀ N : ℕ, ∑ k ∈ ħ N, ((k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) = 4 - (N + 2 : ℝ) * (1 / 2 : ℝ) ^ N * 2 := λ N => by
      induction N with | zero => norm_num | succ n ih => rw [Ŕ, ih, œ];exact È
    rw [p K]; linarith [(À:0 ≤ (K + 2 : ℝ) * (1 / 2 : ℝ) ^ K * 2)]
  have d : ∀ F : ℿ Z, (∑ ρ ∈ F, if U < |ρ.1.im| then m ρ.1 / |ρ.1.im| ^ 2 else 0) ≤ 16 * C * Ù U / U := λ F => by
    set S := F.filter (λ ρ : Z => U < |ρ.1.im|)
    rw [← Β]
    rcases S.eq_empty_or_nonempty with q | hne
    · have : (∑ ρ ∈ S, m ρ.1 / |ρ.1.im| ^ 2) = 0 := by rw [q, ϖ]
      rw [this];exact À
    set K := (S.image (λ ρ : Z => æ 2 ⌊|ρ.1.im| / U⌋₊)).max' (hne.image _) + 1
    rw [← Ŋ (g := λ ρ : Z => æ 2 ⌊|ρ.1.im| / U⌋₊) (t := ħ K)
      λ ρ hρ => Ď.mpr (Ϸ (Finset.le_max' _ _ (ŕ (λ ρ : Z => æ 2 ⌊|ρ.1.im| / U⌋₊) hρ)))]
    have h : ∀ k ∈ ħ K, ∑ ρ ∈ S.filter (λ ρ : Z => æ 2 ⌊|ρ.1.im| / U⌋₊ = k), m ρ.1 / |ρ.1.im| ^ 2 ≤
        2 * C * Ù U / U * ((k + 1 : ℝ) * (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k) := λ k _ => by
      set l := S.filter (λ ρ : Z => æ 2 ⌊|ρ.1.im| / U⌋₊ = k)
      have j : ∀ ρ ∈ l, (2 : ℝ) ^ k * U ≤ |ρ.1.im| ∧ |ρ.1.im| ≤ (2 : ℝ) ^ (k + 1) * U := λ ρ hρ => by
        rw [Ý] at hρ
        have r : 1 ≤ ⌊|ρ.1.im| / U⌋₊ := (Nat.one_le_floor_iff _).mpr ((one_le_div f).mpr (Ý.mp hρ.1).2.le)
        exact ⟨(ë f).mp ((show ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k by push_cast; rfl) ▸
          (Nat.cast_le.mpr (hρ.2 ▸ ϙ 2  Â )).trans (Ű  À )),
          (ç f).mp ((ϵ _).le.trans (by exact_mod_cast (hρ.2 ▸ Nat.lt_pow_succ_log_self  Ã  _)))⟩
      have p : ∑ ρ ∈ l, m ρ.1 / |ρ.1.im| ^ 2 ≤ (1 / ((2 : ℝ) ^ k * U) ^ 2) * ∑ ρ ∈ l, m ρ.1 := by
        rw [í]; exact â λ ρ hρ => by rw [one_div_mul_eq_div]; exact Ĺ (À:0 ≤ m ρ.1)  À  (à  À  (j ρ hρ).1 2)
      have u : ∑ ρ ∈ l, m ρ.1 ≤ C * ((2 : ℝ) ^ (k + 1) * U) * Ù ((2 : ℝ) ^ (k + 1) * U) :=
        (𝓧 (𝔐 0 _) λ ρ hρ => ⟨ρ.2.1, ρ.2.2.1.le, ρ.2.2.1, (j ρ hρ).2⟩).trans
          (a _ (b.trans (le_mul_of_one_le_left f.le (ĕ  Ã ))))
      have s : Ù ((2 : ℝ) ^ (k + 1) * U) ≤ (k + 2 : ℝ) * Ù U := by
        rw [û  À  f.ne', Ā]; have : Ù 2 < 1 := (Real.log_lt_iff_lt_exp  Ã ).mpr (Ï Ἰ); push_cast;exact Å
      exact (p.trans (Û u  À )).trans ((Æ: (1 / ((2 : ℝ) ^ k * U) ^ 2) * (C * ((2 : ℝ) ^ (k + 1) * U) * Ù ((2 : ℝ) ^ (k + 1) * U)) ≤ (1 / ((2 : ℝ) ^ k * U) ^ 2) * (C * ((2 : ℝ) ^ (k + 1) * U) * ((k + 2 : ℝ) * Ù U))).trans_eq
        (by rw [œ, one_div_pow]; field_simp; ring))
    have v : ∑ k ∈ ħ K, (1 / 2 : ℝ) ^ k ≤ 4 :=
      (â λ (k : ℕ) _ => le_mul_of_one_le_left  À  (by linarith [è (α := ℝ) k] : (1 : ℝ) ≤ k + 1)).trans (e K)
    calc _ ≤ ∑ k ∈ ħ K, (2 * C * Ù U / U * ((k + 1 : ℝ) * (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k)) := â h
      _ = 2 * C * Ù U / U * ((∑ k ∈ ħ K, (k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) + ∑ k ∈ ħ K, (1 / 2 : ℝ) ^ k) := by rw [← í, ŉ]
      _ ≤ 2 * C * Ù U / U * (4 + 4) := by gcongr; exact e K
      _ = 16 * C * Ù U / U :=Ä
  exact ⟨summable_of_sum_le (λ _ => by split_ifs <;> positivity) d,
    Real.tsum_le_of_sum_le (λ _ => by split_ifs <;> positivity) d⟩

lemma 𝓡 {Cz x V η B : ℝ} (a : 0 ≤ Cz) (b : 1 ≤ x) (k : 10 ≤ Ù x) (c : 2 ≤ V) (d : V ≤ x)
    (e : ∀ σ T : ℝ, 2 ≤ T → (∑ᶠ ρ ∈ {ρ : ℂ | ⅈ ρ = 0 ∧ σ ≤ ρ.re ∧ 0 < ρ.re ∧ |ρ.im| ≤ T}, m ρ) ≤
      Cz * T ^ ((29 / 10 : ℝ) * (1 - σ)) * Ù T ^ (6 : ℝ))
    (l : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 - η → x ^ (σ - 1) * V ^ ((29 / 10 : ℝ) * (1 - σ)) ≤ B) (n : 0 ≤ B)
    (F : ℿ Z) (h : ∀ ρ ∈ F, 1 / 2 ≤ ρ.1.re ∧ ρ.1.re ≤ 1 - η ∧ |ρ.1.im| ≤ V) :
    ∑ ρ ∈ F, m ρ.1 * x ^ (ρ.1.re - 1) ≤ 4 * Ú 1 * Cz * Ù x ^ 7 * B := by
  have t : 0 < x :=Á
  set M := ⌈Ù x⌉₊ + 1
  set J := 2 * M
  have o : (0 : ℝ) < J :=À
  have E : (J : ℝ) = 2 * ((⌈Ù x⌉₊ : ℝ) + 1) := by push_cast [J, M]; ring
  have w : Ù x ≤ J := by have := ĳ (Ù x);exact Á
  have u : (J : ℝ) ≤ 4 * Ù x := by have := Ō (Á:0 ≤ Ù x);exact Á
  set p := (ħ J).filter (λ j : ℕ => 1 / 2 ≤ (j : ℝ) / J ∧ (j : ℝ) / J ≤ 1 - η)
  set g : ℕ → Z → ℝ := λ j ρ => if (j : ℝ) / J ≤ ρ.1.re then Ú 1 * (x ^ ((j : ℝ) / J - 1) * m ρ.1) else 0
  have y : ∀ ρ ∈ F, m ρ.1 * x ^ (ρ.1.re - 1) ≤ ∑ j ∈ p, g j ρ := λ ρ hρ => by
    obtain ⟨Q, hη, _⟩ := h ρ hρ
    set q := ⌊ρ.1.re * J⌋₊
    have z : (q : ℝ) ≤ ρ.1.re * J := Ű  À 
    have G : ρ.1.re * J < q + 1 := ϵ _
    have hσ1 : 1 / 2 ≤ (q : ℝ) / J := by
      rw [ë o]
      have : (M : ℝ) ≤ q := by exact_mod_cast ῖ (by push_cast [J]; nlinarith)
      push_cast [J];exact Á
    have hσ2 : (q : ℝ) / J ≤ ρ.1.re := (ç o).mpr z
    have H : x ^ (ρ.1.re - (q : ℝ) / J) ≤ Ú 1 :=
      (ò b (by rw [sub_le_iff_le_add, ← add_div, ë o]; linarith : ρ.1.re - (q : ℝ) / J ≤ 1 / J)).trans
        (by rw [Ś t,(Ä:Ù x * (1 / J) = Ù x / J)]; exact ÿ.mpr ((č o).mpr w))
    have K : m ρ.1 * x ^ (ρ.1.re - 1) ≤ g q ρ := by
      dsimp [g]; rw [if_pos hσ2, show x ^ (ρ.1.re - 1) = x ^ (ρ.1.re - (q : ℝ) / J) * x ^ ((q : ℝ) / J - 1) by rw [← ù t]; ring_nf]
      have : 0 ≤ x ^ ((q : ℝ) / J - 1) * m ρ.1 :=À
      exact Å
    have A : q < J := by exact_mod_cast (show (q : ℝ) < J by nlinarith [ρ.2.2.2])
    have D : q ∈ p := Ý.mpr ⟨Ď.mpr A, hσ1, hσ2.trans hη⟩
    exact K.trans (ἢ (f := λ j => g j ρ) (λ _ _ => by dsimp [g]; split_ifs <;> positivity) D)
  have L : ∑ ρ ∈ F, m ρ.1 * x ^ (ρ.1.re - 1) ≤ Ú 1 * ∑ j ∈ p, x ^ ((j : ℝ) / J - 1) * ∑ ρ ∈ F.filter (λ ρ : Z => (j : ℝ) / J ≤ ρ.1.re), m ρ.1 := by
    refine ((â y).trans_eq Ĩ).trans_eq ?_
    rw [í]; refine Þ rfl λ j _ => ?_; rw [Β, í, í]; exact Þ rfl λ ρ _ => by dsimp [g]; split_ifs <;> ring
  have r : ∀ j ∈ p, x ^ ((j : ℝ) / J - 1) * ∑ ρ ∈ F.filter (λ ρ : Z => (j : ℝ) / J ≤ ρ.1.re), m ρ.1 ≤ Cz * Ù x ^ 6 * B := λ j P => by
    obtain ⟨_, hσ1, hσ2⟩ := Ý.mp P; set σ := (j : ℝ) / J
    have v : ∑ ρ ∈ F.filter (λ ρ : Z => σ ≤ ρ.1.re), m ρ.1 ≤ Cz * V ^ ((29 / 10 : ℝ) * (1 - σ)) * Ù V ^ 6 := by
      have N : Ù V ^ (6 : ℝ) = Ù V ^ (6 : ℕ) := by rw [(Ã:(6 : ℝ) = ((6 : ℕ) : ℝ)), ă]
      rw [← N]; exact (𝓧 (𝔐 σ V) λ ρ hρ => ⟨ρ.2.1, (Ý.mp hρ).2, ρ.2.2.1, (h ρ (Ý.mp hρ).1).2.2⟩).trans (e σ V c)
    have s : Ù V ^ 6 ≤ Ù x ^ 6 := à (Ě  Á ) (õ  Á  d) 6
    exact (Û v  À ).trans ((Ä: _ = Cz * Ù V ^ 6 * (x ^ (σ - 1) * V ^ ((29 / 10 : ℝ) * (1 - σ)))).le.trans
      (å (Û s a) (l σ hσ1 hσ2)  À   À ))
  have O : (p.card : ℝ) ≤ 4 * Ù x := (Nat.cast_le.mpr ((ὦ _ _).trans (by rw [ľ]))).trans u
  calc _ ≤ Ú 1 * ∑ j ∈ p, Cz * Ù x ^ 6 * B := L.trans (Û (â r)  À )
    _ = Ú 1 * ((p.card : ℝ) * (Cz * Ù x ^ 6 * B)) := by rw [ð, ø]
    _ ≤ Ú 1 * ((4 * Ù x) * (Cz * Ù x ^ 6 * B)) := by gcongr
    _ = 4 * Ú 1 * Cz * Ù x ^ 7 * B :=Ä

lemma 𝔀 {a x h : ℝ} (d : 0 ≤ a) (b : 1 ≤ x) (e : 0 ≤ h) (f : h ≤ x / 4)
    (j : (1 / 16 : ℝ) * x ^ (33 / 25 : ℝ) ≤ h ^ 2) (l : 2 ≤ x ^ (12 / 35 : ℝ)) (n : 10 ≤ Ù x)
    (o : ∀ σ T : ℝ, 2 ≤ T → (∑ᶠ ρ ∈ {ρ : ℂ | ⅈ ρ = 0 ∧ σ ≤ ρ.re ∧ 0 < ρ.re ∧ |ρ.im| ≤ T}, m ρ) ≤
      a * T ^ ((29 / 10 : ℝ) * (1 - σ)) * Ù T ^ (6 : ℝ))
    (S : ℿ Z) (c : ∀ ρ ∈ S, x ^ (12 / 35 : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ x ∧ 1 / 2 ≤ ρ.1.re) :
    ∑ ρ ∈ S, m ρ.1 * ‖Δ x h ρ.1‖ ≤ h ^ 2 * (7168 * Ú 1 * a * (Ù x ^ 8 * x ^ (-(1 / 175 : ℝ)))) := by
  have p : 0 < x :=Á
  set T : ℝ := x ^ (12 / 35 : ℝ); have s : 0 < T :=Á
  have K : T ≤ x := (ò b (Ã: (12 / 35 : ℝ) ≤ 1)).trans (ō x).le
  set q := æ 2 ⌈x / T⌉₊ + 1
  have y : (q : ℝ) ≤ 4 * Ù x := by
    have O : (2 : ℝ) ^ æ 2 ⌈x / T⌉₊ ≤ ⌈x / T⌉₊ := by
      exact_mod_cast ϙ 2 (by have : 1 ≤ ⌈x / T⌉₊ := Nat.one_le_ceil_iff.mpr  À ; omega)
    have z : (⌈x / T⌉₊ : ℝ) ≤ 2 * x := by linarith [Ō (À:0 ≤ x / T), div_le_self p.le (Á: 1 ≤ T)]
    have P := õ (À: (0 : ℝ) < 2 ^ æ 2 ⌈x / T⌉₊) (O.trans z)
    rw [Ā, û  Ã  p.ne'] at P
    have : (q : ℝ) = (æ 2 ⌈x / T⌉₊ : ℝ) + 1 := by push_cast [q]; rfl
    exact Ð ś
  rw [← Ŋ (g := λ ρ : Z => æ 2 ⌊|ρ.1.im| / T⌋₊) (t := ħ q) λ ρ hρ => Ď.mpr (Ϸ (Μ (by
    exact_mod_cast (Ű  À ).trans ((ĸ (c ρ hρ).2.1 s.le).trans (ĳ _)))))]
  have L : ∀ k ∈ ħ q, ∑ ρ ∈ S.filter (λ ρ : Z => æ 2 ⌊|ρ.1.im| / T⌋₊ = k), m ρ.1 * ‖Δ x h ρ.1‖ ≤
      112 * Ú 1 * a * Ù x ^ 7 * x ^ (33 / 25 - 1 / 175 : ℝ) := λ k _ => by
    set J := S.filter (λ ρ : Z => æ 2 ⌊|ρ.1.im| / T⌋₊ = k)
    set A : ℝ := (2 : ℝ) ^ k * T; set r : ℝ := min (2 * A) x
    have w : ∀ ρ ∈ J, A ≤ |ρ.1.im| ∧ |ρ.1.im| ≤ r := λ ρ hρ => by
      rw [Ý] at hρ
      have N : 1 ≤ ⌊|ρ.1.im| / T⌋₊ := (Nat.one_le_floor_iff _).mpr ((one_le_div s).mpr (c ρ hρ.1).1.le)
      have h2' : |ρ.1.im| / T ≤ (2 : ℝ) ^ (k + 1) :=
        (ϵ _).le.trans (by exact_mod_cast (hρ.2 ▸ Nat.lt_pow_succ_log_self  Ã  ⌊|ρ.1.im| / T⌋₊))
      have z := (ç s).mp h2'
      rw [œ] at z
      exact ⟨(ë s).mp ((show ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k by push_cast; rfl) ▸
        (Nat.cast_le.mpr (hρ.2 ▸ ϙ 2  Â )).trans (Ű  À )), le_min (by dsimp [A]; linarith) (c ρ hρ.1).2.1⟩
    have B : T ≤ r := le_min (by have : (1 : ℝ) ≤ 2 ^ k := ĕ  Ã ; dsimp [A]; nlinarith) K
    have D : ∑ ρ ∈ J, m ρ.1 * ‖Δ x h ρ.1‖ ≤ (28 * x ^ 2 / r ^ 2) * ∑ ρ ∈ J, m ρ.1 * x ^ (ρ.1.re - 1) := by
      rw [í]; refine â λ ρ hρ => ?_
      have Q := 𝓤 p e f ρ.2.2.1 ρ.2.2.2 (Ń  À  (w ρ hρ).1)
      have E : (r / 2) ^ 2 ≤ |ρ.1.im| ^ 2 := à  À  (by linarith [min_le_left (2 * A) x, (w ρ hρ).1]) 2
      have M : x ^ (ρ.1.re + 1) = x ^ 2 * x ^ (ρ.1.re - 1) := by
        rw [show x ^ (2 : ℕ) = x ^ (2 : ℝ) by rw [(Ã:(2 : ℝ) = ((2 : ℕ) : ℝ)), ă], ← ù p]; congr 1; ring
      have z : ‖Δ x h ρ.1‖ ≤ (28 * x ^ 2 / r ^ 2) * x ^ (ρ.1.re - 1) :=
        Q.trans (by rw [M]; exact (Ĺ  À   À  E).trans_eq (by field_simp; ring))
      exact (Û z  À ).trans_eq  Ä 
    set u := Ù r / Ù x
    have R : 12 / 35 ≤ u := by rw [ë  Á , ← ἄ p]; exact õ s B
    have F : r = x ^ u := by rw [Ś p, ὃ _ (Á: Ù x ≠ 0), Ŏ  Á ]
    have U : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 - 0 → x ^ (σ - 1) * r ^ ((29 / 10 : ℝ) * (1 - σ)) ≤
        x ^ (33 / 25 - 1 / 175 : ℝ) / (x ^ 2 / r ^ 2) := λ σ hσ1 hσ2 => by
      rw [show x ^ (σ - 1) * r ^ ((29 / 10 : ℝ) * (1 - σ)) = x ^ ((1 - σ) * ((29 / 10 : ℝ) * u - 1)) by
        rw [F, ← đ p.le, ← ù p]; congr 1; ring,
        show x ^ (33 / 25 - 1 / 175 : ℝ) / (x ^ 2 / r ^ 2) = x ^ (2 * u - 17 / 25 - 1 / 175 : ℝ) by
        rw [F, ᾑ, ← ă x 2, ← ă (x ^ u) 2, ← đ p.le, ← ù p, ← ἅ p]; congr 1; push_cast; ring]
      apply ò b
      nlinarith [ô (Á:(0 : ℝ) ≤ 2 * σ - 1) (Á:(0 : ℝ) ≤ 2 * u - 17 / 25 - 1 / 175),
        ô (Á:(0 : ℝ) ≤ 2 - 2 * σ) (Á:(0 : ℝ) ≤ (2 * u - 17 / 25 - 1 / 175) - (1 / 2 : ℝ) * ((29 / 10 : ℝ) * u - 1))]
    have V := 𝓡 d b n (l.trans B) (min_le_right _ _) o U  À  J
      λ ρ hρ => ⟨(c ρ (Ý.mp hρ).1).2.2, by linarith [ρ.2.2.2], (w ρ hρ).2⟩
    exact (D.trans (Û V  À )).trans_eq (by
      have W : r ≠ 0 :=Á
      field_simp; ring)
  have v : ∑ k ∈ ħ q, ∑ ρ ∈ S.filter (λ ρ : Z => æ 2 ⌊|ρ.1.im| / T⌋₊ = k), m ρ.1 * ‖Δ x h ρ.1‖ ≤
      448 * Ú 1 * a * Ù x ^ 8 * x ^ (33 / 25 - 1 / 175 : ℝ) :=
    (â L).trans (by rw [ð, ľ, ø]; exact (ß y  À ).trans_eq  Ä )
  have G : x ^ (33 / 25 - 1 / 175 : ℝ) = x ^ (33 / 25 : ℝ) * x ^ (-(1 / 175 : ℝ)) := by rw [← ù p, ὅ]
  rw [G] at v
  have H := ß j (À:0 ≤ 7168 * Ú 1 * a * (Ù x ^ 8 * x ^ (-(1 / 175 : ℝ))))
  linarith only [v, H, show (1 / 16 : ℝ) * x ^ (33 / 25 : ℝ) * (7168 * Ú 1 * a * (Ù x ^ 8 * x ^ (-(1 / 175 : ℝ)))) =
    448 * Ú 1 * a * Ù x ^ 8 * (x ^ (33 / 25 : ℝ) * x ^ (-(1 / 175 : ℝ))) by ring]

lemma main_bridge :
    ∀ᶠ n : ℕ in 𝒷,
      -((λ n : ℕ => ⌊(n : ℝ) ^ (33/50 : ℝ)⌋₊ / 2) n : ℝ)^2/2 ≤ (λ (f : ℕ → ℝ) (a h : ℕ) =>
      f (a + 2*h) - 2 * f (a+h) + f a) (λ n : ℕ => İ (∑' z : {s : ℂ // (λ s : ℂ => s * (s - 1) * 𝒜 s + 1) s = 0},
      (𝒞 (λ s : ℂ => s * (s - 1) * 𝒜 s + 1) (z : ℂ) : ℂ) * ((n : ℂ) *
        ((1 - 1 / (n : ℂ)) / (2 - (z : ℂ)) -
         ((n : ℂ) ^ (z : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
          1 / (z : ℂ) + (n : ℂ) ^ (-1 : ℂ) / (1 + (z : ℂ))))))) (n+1) ((λ n : ℕ => ⌊(n : ℝ) ^ (33/50 : ℝ)⌋₊ / 2) n) := by
  obtain ⟨p, U, e⟩ := bt.ZD.𝕓
  obtain ⟨W, ξ, τ⟩ := bt.ZD.𝔁
  obtain ⟨φ, χ⟩ := bt.abw.aho bt.aow.ao5 (K := 600)  Ã 
  have g : ∀ T : ℝ, {ρ : Z | |ρ.1.im| ≤ T}.Finite := λ T =>
    (bt.abw.𝕬 T).preimage Subtype.val_injective.injOn |>.subset λ ρ h => ⟨ρ.2.1, ρ.2.2.1, h⟩
  have r : ∀ {x : ℝ}, 1 ≤ x → 𝒮 λ ρ : Z => (𝒞 ⅈ ρ.1 : ℂ) * R x ρ.1 := λ {x} hx => by
    have ht := (𝓠 U 𝒹 e).1.mul_left (x ^ 2 + 6 * x + 6)
    have Y : 𝒮 (ᾂ {ρ : Z | |ρ.1.im| ≤ Ú 8}
        (λ ρ : Z => ‖(𝒞 ⅈ ρ.1 : ℂ) * R x ρ.1‖)) :=
      summable_of_hasFiniteSupport ((g (Ú 8)).subset λ _ h => by by_contra hm; exact h (Set.indicator_of_notMem hm _))
    refine Summable.of_norm (ŏ (λ _ => á _) (λ ρ => ?_) (ht.add Y))
    by_cases h : Ú 8 < |ρ.1.im|
    · simp only [if_pos h]
      rw [ä, Ž]
      have hR := 𝔒 hx ρ.2.2.1 ρ.2.2.2 (Ğ (by linarith [ŀ (8 : ℝ)]) h.le)
      exact ((Û hR  À ).trans_eq  Ä ).trans (le_add_of_nonneg_right (Set.indicator_nonneg (λ _ _ => á _) _))
    · simp only [if_neg h, 𝒾, Į]
      rw [Set.indicator_of_mem (show ρ ∈ {ρ : Z | |ρ.1.im| ≤ Ú 8} from 𝓁.mp h)]
  have hΔ_eq : ∀ {x h : ℝ}, 1 ≤ x → 0 ≤ h → ∀ ρ : Z, R (x + 2 * h) ρ.1 - 2 * R (x + h) ρ.1 + R x ρ.1 = -Δ x h ρ.1 := λ hx hh ρ => by
    rw [𝓾  Á , 𝓾  Á , 𝓾  Á ]; unfold Δ;exact È
  have hΔ_sum : ∀ {x h : ℝ}, 1 ≤ x → 0 ≤ h → 𝒮 λ ρ : Z => m ρ.1 * ‖Δ x h ρ.1‖ := λ {x h} hx hh => by
    have V := r (x := x + 2 * h)  Á ; have M := r (x := x + h)  Á ; have s0 := r hx
    refine ŏ (λ _ =>À) (λ ρ => ?_) ((V.norm.add (M.norm.mul_left 2)).add s0.norm)
    have l : m ρ.1 * ‖Δ x h ρ.1‖ = ‖(𝒞 ⅈ ρ.1 : ℂ) * R (x + 2 * h) ρ.1 -
        2 * ((𝒞 ⅈ ρ.1 : ℂ) * R (x + h) ρ.1) + (𝒞 ⅈ ρ.1 : ℂ) * R x ρ.1‖ := by
      rw [show (𝒞 ⅈ ρ.1 : ℂ) * R (x + 2 * h) ρ.1 -
        2 * ((𝒞 ⅈ ρ.1 : ℂ) * R (x + h) ρ.1) + (𝒞 ⅈ ρ.1 : ℂ) * R x ρ.1 =
        (𝒞 ⅈ ρ.1 : ℂ) * (-Δ x h ρ.1) by rw [← hΔ_eq hx hh ρ]; ring, ä, Ž, norm_neg]
    rw [l]; have := ĺ ((𝒞 ⅈ ρ.1 : ℂ) * R (x + 2 * h) ρ.1) (2 * ((𝒞 ⅈ ρ.1 : ℂ) * R (x + h) ρ.1))
    rw [ä (2 : ℂ),(Ã:‖(2 : ℂ)‖ = 2)] at this; exact (Ē _ _).trans (Ĝ this 𝒹)
  have hD2 : ∀ n : ℕ, |((λ (f : ℕ → ℝ) (a h : ℕ) => f (a + 2 * h) - 2 * f (a + h) + f a)
      (λ k : ℕ => İ (∑' z : {s : ℂ // 𝓙 s = 0}, (𝒞 𝓙 (z : ℂ) : ℂ) * R k z))
      (n + 1) (⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ / 2))| ≤
      ∑' ρ : Z, m ρ.1 * ‖Δ ((n : ℝ) + 1) ((⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ / 2 : ℕ) : ℝ) ρ.1‖ := λ n => by
    set x : ℝ := (n : ℝ) + 1; set h : ℝ := ((⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ / 2 : ℕ) : ℝ)
    have N : ∀ k : ℕ, (∑' z : {s : ℂ // 𝓙 s = 0}, (𝒞 𝓙 (z : ℂ) : ℂ) * R k z) =
        ∑' ρ : Z, (𝒞 ⅈ ρ.1 : ℂ) * R k ρ.1 := λ k => by
      rw [← (Equiv.subtypeEquivRight 𝔇).tsum_eq]
      exact 𝓇 λ z => by obtain ⟨_, ψ, l⟩ := (𝔇 z.1).mp z.2; simp only [Equiv.subtypeEquivRight_apply_coe, 𝒞, 𝓫 ψ l]
    have V := r (x := x + 2 * h) (by linarith [show (0 : ℝ) ≤ h from è _, show (0 : ℝ) ≤ n from è _])
    have M := r (x := x + h) (by linarith [show (0 : ℝ) ≤ h from è _, show (0 : ℝ) ≤ n from è _])
    have s0 := r (x := x) (by simp [x])
    dsimp only; rw [N, N, N, show (((n + 1 + 2 * (⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ / 2) : ℕ) : ℝ)) = x + 2 * h by push_cast [x, h]; ring,
      show (((n + 1 + (⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ / 2) : ℕ) : ℝ)) = x + h by push_cast [x, h]; ring,
      show (((n + 1 : ℕ) : ℝ)) = x by push_cast [x]; ring]
    have hre : (∑' ρ : Z, (𝒞 ⅈ ρ.1 : ℂ) * R (x + 2 * h) ρ.1).re -
        2 * (∑' ρ : Z, (𝒞 ⅈ ρ.1 : ℂ) * R (x + h) ρ.1).re +
        (∑' ρ : Z, (𝒞 ⅈ ρ.1 : ℂ) * R x ρ.1).re =
        (∑' ρ : Z, (𝒞 ⅈ ρ.1 : ℂ) * (-Δ x h ρ.1)).re := by
      rw [show ∀ a b c : ℂ, a.re - 2 * b.re + c.re = (a - 2 * b + c).re from λ _ _ _ => by simp,
        ← ᾕ, ← V.tsum_sub (M.mul_left 2), ← (V.sub (M.mul_left 2)).tsum_add s0]
      congr 1; exact 𝓇 λ ρ => by rw [← hΔ_eq (by simp [x]) (è _) ρ]; ring
    rw [hre]
    exact ((ώ _).trans (ϧ (by simpa [ä, Ž, norm_neg] using hΔ_sum (by simp [x]) (è _)))).trans_eq
      (𝓇 λ ρ => by rw [ä, Ž, norm_neg])
  have O : 𝒶 (λ n : ℕ => (n : ℝ) + 1) 𝒷 𝒷 := tendsto_atTop_add_const_right 𝒷 1 Ὺ
  have F : ∀ (c α : ℝ) (k : ℕ), 0 < α → ∀ᶠ n : ℕ in 𝒷, c * (Ù ((n : ℝ) + 1) ^ k * ((n : ℝ) + 1) ^ (-α)) ≤ 1 / 10 := λ c α k hα => by
    have tlp : 𝒶 (λ x : ℝ => Ù x ^ k * x ^ (-α)) 𝒷 (nhds 0) := by
      by_cases hk : k = 0
      · subst hk; simpa using Ὁ hα
      · have β : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        have hp := ((ᾒ (Ἄ hα β)).tendsto_div_nhds_zero).pow k
        rw [zero_pow hk] at hp
        refine hp.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Ľ, ← ă (x ^ (α / k)) k, ← đ hx.le, ὄ α β.ne', Ο hx.le, Ũ]
    exact ((by simpa using tlp.const_mul c : 𝒶 (λ x : ℝ => c * (Ù x ^ k * x ^ (-α))) 𝒷 (nhds 0)).comp O).eventually (ge_mem_nhds (Ã: (0 : ℝ) < 1 / 10))
  have thb : ∀ᶠ n : ℕ in 𝒷,
      (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (33 / 50 : ℝ) ≤ ((⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ / 2 : ℕ) : ℝ) ∧
      ((⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ / 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / 4 := by
    have l : 𝒶 (λ n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) 𝒷 (nhds 1) := by
      have ψ := Ἀ (x := (1 : ℝ)).sub (Ἀ (x := (1 : ℝ)).div_atTop O); rw [ļ] at ψ
      exact ψ.congr' (by filter_upwards [𝒸 1] with n _; field_simp [ne_of_gt (À: (0 : ℝ) < n + 1)]; ring)
    have ω : 𝒶 (λ n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ (33 / 50 : ℝ)) 𝒷 (nhds 1) := by
      simpa [Function.comp_def] using (Real.continuousAt_rpow_const 1 (33 / 50 : ℝ) (Or.inl one_ne_zero)).tendsto.comp l
    filter_upwards [ω.eventually (lt_mem_nhds (Ã: (3 / 4 : ℝ) < 1)),
      ((tendsto_rpow_atTop (Ã: (0 : ℝ) < 33 / 50)).comp O).eventually (𝒸 (16 : ℝ)),
      ((Ὁ (Ã: (0 : ℝ) < 17 / 50)).comp O).eventually (gt_mem_nhds (Ã: (0 : ℝ) < 1 / 4))] with n ω h16 hs
    set x : ℝ := (n : ℝ) + 1; have d : 0 < x :=À
    have hnr : (3 / 4 : ℝ) * x ^ (33 / 50 : ℝ) ≤ (n : ℝ) ^ (33 / 50 : ℝ) := by rw [ῡ (è _) d.le, Ἅ (Ų d _)] at ω; exact ω.le
    have hdiv : (⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ : ℝ) ≤ 2 * ((⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (Â: ⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ ≤ 2 * (⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ / 2) + 1)
    have u : ((⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ / 2 : ℕ) : ℝ) ≤ x ^ (33 / 50 : ℝ) :=
      (Nat.cast_le.mpr (Ϙ _ 2)).trans ((Ű  À ).trans (Ķ (è _)  Á   Ã ))
    have P : x ^ (33 / 50 : ℝ) = x * x ^ (-(17 / 50 : ℝ)) := by rw [← Real.rpow_one_add' d.le  Ã ];exact Ã
    exact ⟨by linarith [ϵ ((n : ℝ) ^ (33 / 50 : ℝ)), show (16 : ℝ) ≤ x ^ (33 / 50 : ℝ) from h16], u.trans (by rw [P]; nlinarith [show x ^ (-(17 / 50 : ℝ)) < 1 / 4 from hs])⟩
  have v : ∀ᶠ n : ℕ in 𝒷, 10 ≤ Ù ((n : ℝ) + 1) := (Ἲ.comp O).eventually (𝒸 10)
  have e_T : ∀ᶠ n : ℕ in 𝒷, max (max (Ú 8) 2) φ ≤ ((n : ℝ) + 1) ^ (12 / 35 : ℝ) :=
    ((tendsto_rpow_atTop (Ã: (0 : ℝ) < 12 / 35)).comp O).eventually (𝒸 _)
  have γ : ∀ᶠ n : ℕ in 𝒷, 4 * Ú 1 * W * Ù ((n : ℝ) + 1) ^ 7 * ((12 / 35 : ℝ) * Ù ((n : ℝ) + 1)) ^ (-10 : ℝ) ≤ 1 / 10 := by
    have l : 𝒶 (λ x : ℝ => 4 * Ú 1 * W * (12 / 35 : ℝ) ^ (-10 : ℝ) * Ù x ^ (-3 : ℝ)) 𝒷 (nhds 0) := by
      simpa using ((Ὁ (Ã: (0 : ℝ) < 3)).comp Ἲ).const_mul (4 * Ú 1 * W * (12 / 35 : ℝ) ^ (-10 : ℝ))
    filter_upwards [(l.comp O).eventually (ge_mem_nhds (Ã: (0 : ℝ) < 1 / 10)), v] with n hn hl
    set L := Ù ((n : ℝ) + 1); have hL : 0 < L :=Á
    refine (ő ?_).trans hn
    have h7 : L ^ (7 : ℕ) * L ^ (-10 : ℝ) = L ^ (-3 : ℝ) := by rw [← ă, ← ù hL];exact Ã
    rw [ģ  Ã  hL.le]
    have h8 : 4 * Ú 1 * W * L ^ 7 * ((12 / 35 : ℝ) ^ (-10 : ℝ) * L ^ (-10 : ℝ)) =
        4 * Ú 1 * W * (12 / 35 : ℝ) ^ (-10 : ℝ) * (L ^ 7 * L ^ (-10 : ℝ)) :=Ä
    rw [h8, h7]; rfl
  filter_upwards [thb, v, e_T, F ((12 / 35 : ℝ) * p) (11 / 70) 1  Ã , γ,
    F (1792 * p) (57 / 350) 1  Ã , F (7168 * Ú 1 * W) (1 / 175) 8  Ã ,
    F (1792 * p) (8 / 25) 1  Ã ] with n ⟨hlo, u⟩ hlx hTm hp1 hp2 ι hp4 hp5
  set x : ℝ := (n : ℝ) + 1
  set h : ℝ := ((⌊(n : ℝ) ^ (33 / 50 : ℝ)⌋₊ / 2 : ℕ) : ℝ)
  set T : ℝ := x ^ (12 / 35 : ℝ)
  have q : 1 ≤ x := by simp [x]
  have d : 0 < x :=Á
  have t : 0 ≤ h := è _
  have w : Ú 8 ≤ T := (ï _ _).trans ((ï _ _).trans hTm)
  have δ : 2 ≤ T := (Č _ _).trans ((ï _ _).trans hTm)
  have Q : T ≤ x := (ò q (Ã: (12 / 35 : ℝ) ≤ 1)).trans (ō x).le
  have S : (1 / 16 : ℝ) * x ^ (33 / 25 : ℝ) ≤ h ^ 2 := by
    have := à  À  hlo 2; rw [Ĉ, ← ă (x ^ (33 / 50 : ℝ)), ← đ d.le] at this; norm_num at this; exact this
  suffices hsum : (∑' ρ : Z, m ρ.1 * ‖Δ x h ρ.1‖) ≤ h ^ 2 / 2 by
    have l := (𝒻.mp ((hD2 n).trans hsum)).1; rw [← ὂ] at l
    have : 𝓙 = λ s : ℂ => s * (s - 1) * 𝒜 s + 1 := rfl; rw [this] at l
    simpa only [h, R, Ἑ] using l
  set f : Z → ℝ := λ ρ => m ρ.1 * ‖Δ x h ρ.1‖
  have o : 𝒮 f := hΔ_sum q t
  set y := (g x).toFinset
  have G : ∑' ρ : Z, f ρ = (∑ ρ ∈ y, f ρ) + ∑' ρ : Z, if x < |ρ.1.im| then f ρ else 0 := by
    have M : 𝒮 λ ρ : Z => if |ρ.1.im| ≤ x then f ρ else 0 := ŏ (λ _ => by split_ifs <;> positivity) (λ _ => by split_ifs <;> [exact 𝒹; positivity]) o
    have V : 𝒮 λ ρ : Z => if x < |ρ.1.im| then f ρ else 0 := ŏ (λ _ => by split_ifs <;> positivity) (λ _ => by split_ifs <;> [exact 𝒹; positivity]) o
    conv_lhs => rw [show f = λ ρ => (if |ρ.1.im| ≤ x then f ρ else 0) + (if x < |ρ.1.im| then f ρ else 0) by ext ρ; by_cases h : |ρ.1.im| ≤ x <;> simp [h, 𝓁.mpr, lt_of_not_ge]]
    rw [M.tsum_add V, tsum_eq_sum (s := y)]
    · congr 1; exact Þ rfl λ ρ hρ => if_pos ((g x).mem_toFinset.mp hρ)
    · exact λ ρ hρ => if_neg λ h => hρ ((g x).mem_toFinset.mpr h)
  rw [G]
  set A := y.filter (λ ρ : Z => |ρ.1.im| ≤ T); set B := y.filter (λ ρ : Z => ¬ |ρ.1.im| ≤ T)
  set D := A.filter (λ ρ : Z => ρ.1.re < 1 / 2); set H := A.filter (λ ρ : Z => ¬ ρ.1.re < 1 / 2)
  set E := B.filter (λ ρ : Z => ρ.1.re < 1 / 2); set ε := B.filter (λ ρ : Z => ¬ ρ.1.re < 1 / 2)
  have hP1 : ∑ ρ ∈ D, f ρ ≤ h ^ 2 / 10 := by
    have l : ∑ ρ ∈ D, f ρ ≤ (h ^ 2 * x ^ (-(1 / 2 : ℝ))) * ∑ ρ ∈ D, m ρ.1 := by
      rw [í]; refine â λ ρ hρ => (Û ((𝓭 d t ρ.2.2.1 ρ.2.2.2).trans
        (Û (ò q (by linarith [(Ý.mp hρ).2] : ρ.1.re - 1 ≤ -(1 / 2 : ℝ))) (ì h)))  À ).trans_eq  Ä 
    have ζ : ∑ ρ ∈ D, m ρ.1 ≤ p * T * Ù T :=
      (𝓧 (𝔐 0 T) λ ρ hρ => ⟨ρ.2.1, ρ.2.2.1.le, ρ.2.2.1, (Ý.mp (Ý.mp hρ).1).2⟩).trans (e T w)
    have hb : ∑ ρ ∈ D, f ρ ≤ h ^ 2 * ((12 / 35 : ℝ) * p * (Ù x ^ 1 * x ^ (-(11 / 70 : ℝ)))) :=
      (l.trans (Û ζ  À )).trans_eq (by
        rw [ἄ d, 𝓃]; have : x ^ (-(1 / 2 : ℝ)) * T = x ^ (-(11 / 70 : ℝ)) := by dsimp [T]; rw [← ù d];exact Ã
        linear_combination (h ^ 2 * ((12 / 35 : ℝ) * p * Ù x)) * this)
    linarith only [hb.trans (Û hp1 (ì h))]
  have hP2 : ∑ ρ ∈ H, f ρ ≤ h ^ 2 / 10 := by
    set η := (600 : ℝ) * Ù (Ù T) / Ù T
    have j : Ù T = (12 / 35 : ℝ) * Ù x := ἄ d _
    have hB : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 - η → x ^ (σ - 1) * T ^ ((29 / 10 : ℝ) * (1 - σ)) ≤ Ù T ^ (-10 : ℝ) := λ σ _ hσ2 => by
      rw [show x ^ (σ - 1) * T ^ ((29 / 10 : ℝ) * (1 - σ)) = x ^ (-(1 / 175 : ℝ) * (1 - σ)) by dsimp [T]; rw [← đ d.le, ← ù d]; congr 1; ring]
      refine (ò q (Á: -(1 / 175 : ℝ) * (1 - σ) ≤ -(1 / 175 : ℝ) * η)).trans_eq ?_
      rw [Ś d, show Ù x * (-(1 / 175 : ℝ) * η) = -10 * Ù (Ù T) by dsimp [η]; rw [j]; field_simp; ring,
        Ś (by rw [j]; linarith)]; ring_nf
    have l : ∑ ρ ∈ H, f ρ ≤ h ^ 2 * ∑ ρ ∈ H, m ρ.1 * x ^ (ρ.1.re - 1) := by
      rw [í]; exact â λ ρ _ => (Û (𝓭 d t ρ.2.2.1 ρ.2.2.2)  À ).trans_eq  Ä 
    have h2 := 𝓡 ξ q hlx δ Q τ hB (ě (by rw [j]; linarith) _) H λ ρ hρ => by
      have θ := (Ý.mp (Ý.mp hρ).1).2
      exact ⟨𝓁.mp (Ý.mp hρ).2, χ T ((Č _ _).trans hTm) ρ.1 ⟨ρ.2.1, ρ.2.2.1, θ⟩, θ⟩
    rw [j] at h2; linarith only [(l.trans (Û h2 (ì h))).trans (Û hp2 (ì h))]
  have hP3 : ∑ ρ ∈ E, f ρ ≤ h ^ 2 / 10 := by
    obtain ⟨hsT, hbT⟩ := 𝓠 U w e
    have l : ∑ ρ ∈ E, f ρ ≤ 7 * x ^ (3 / 2 : ℝ) * ∑ ρ ∈ E, (if T < |ρ.1.im| then m ρ.1 / |ρ.1.im| ^ 2 else 0) := by
      rw [í]; refine â λ ρ hρ => ?_
      have J : T < |ρ.1.im| := lt_of_not_ge (Ý.mp (Ý.mp hρ).1).2; rw [if_pos J]
      exact (Û ((𝓤 d t u ρ.2.2.1 ρ.2.2.2 (lt_trans  Á  J)).trans
        (ĸ (Û (ò q (by linarith [(Ý.mp hρ).2] : ρ.1.re + 1 ≤ 3 / 2))  Ã )  À ))  À ).trans_eq  Ä 
    have h2 := (hsT.sum_le_tsum E (λ _ _ => by split_ifs <;> positivity)).trans hbT
    have h3 : ∑ ρ ∈ E, f ρ ≤ 112 * p * Ù x * (x ^ (33 / 25 : ℝ) * x ^ (-(57 / 350 : ℝ))) := by
      have j : Ù T ≤ Ù x := õ  Á  Q
      have hp3' : x ^ (3 / 2 : ℝ) / x ^ (12 / 35 : ℝ) = x ^ (33 / 25 : ℝ) * x ^ (-(57 / 350 : ℝ)) := by rw [← ἅ d, ← ù d];exact Ã
      exact (l.trans (Û h2  À )).trans ((Æ: 7 * x ^ (3 / 2 : ℝ) * (16 * p * Ù T / T) ≤ 7 * x ^ (3 / 2 : ℝ) * (16 * p * Ù x / T)).trans_eq
        (by dsimp [T]; rw [← hp3']; ring))
    have κ := ß S (À:0 ≤ 1792 * p * (Ù x ^ 1 * x ^ (-(57 / 350 : ℝ))))
    rw [𝓃] at κ ι
    linarith only [h3, κ, Û ι (ì h), show (1 / 16 : ℝ) * x ^ (33 / 25 : ℝ) * (1792 * p * (Ù x * x ^ (-(57 / 350 : ℝ)))) =
      112 * p * Ù x * (x ^ (33 / 25 : ℝ) * x ^ (-(57 / 350 : ℝ))) by ring]
  have hP4 : ∑ ρ ∈ ε, f ρ ≤ h ^ 2 / 10 := by
    have hb := 𝔀 ξ q t u S δ hlx τ ε λ ρ hρ => by
      have hm := Ý.mp (Ý.mp hρ).1; exact ⟨lt_of_not_ge hm.2, (g x).mem_toFinset.mp hm.1, 𝓁.mp (Ý.mp hρ).2⟩
    linarith only [hb.trans (Û hp4 (ì h))]
  have hP5 : (∑' ρ : Z, if x < |ρ.1.im| then f ρ else 0) ≤ h ^ 2 / 10 := by
    obtain ⟨hsx, hbx⟩ := 𝓠 U (w.trans Q) e
    have M : 𝒮 λ ρ : Z => if x < |ρ.1.im| then f ρ else 0 := ŏ (λ _ => by split_ifs <;> positivity) (λ _ => by split_ifs <;> [exact 𝒹; positivity]) o
    have l : (∑' ρ : Z, if x < |ρ.1.im| then f ρ else 0) ≤ 7 * x ^ 2 * (16 * p * Ù x / x) :=
      (M.tsum_le_tsum (λ ρ => by
        split_ifs with J
        · exact (Û ((𝓤 d t u ρ.2.2.1 ρ.2.2.2 (d.trans J)).trans
            (ĸ (Û ((ò q (by linarith [ρ.2.2.2] : ρ.1.re + 1 ≤ 2)).trans (by rw [(Ã:(2 : ℝ) = ((2 : ℕ) : ℝ)), ă]))  Ã )  À ))  À ).trans_eq  Ä 
        · simp) (hsx.mul_left _)).trans ((tsum_mul_left.le).trans (Û hbx  À ))
    have ν : x ^ (33 / 25 : ℝ) * x ^ (-(8 / 25 : ℝ)) = x := by rw [← ù d];exact Ã
    have κ := ß S (À:0 ≤ 1792 * p * (Ù x ^ 1 * x ^ (-(8 / 25 : ℝ))))
    rw [𝓃] at κ hp5
    have : 7 * x ^ 2 * (16 * p * Ù x / x) = 112 * p * Ù x * (x ^ (33 / 25 : ℝ) * x ^ (-(8 / 25 : ℝ))) := by rw [ν];exact Ç
    linarith only [l, κ, this, Û hp5 (ì h), show (1 / 16 : ℝ) * x ^ (33 / 25 : ℝ) * (1792 * p * (Ù x * x ^ (-(8 / 25 : ℝ)))) =
      112 * p * Ù x * (x ^ (33 / 25 : ℝ) * x ^ (-(8 / 25 : ℝ))) by ring]
  linarith only [(Ů y (λ ρ : Z => |ρ.1.im| ≤ T) f).symm, (Ů A (λ ρ : Z => ρ.1.re < 1 / 2) f).symm,
    (Ů B (λ ρ : Z => ρ.1.re < 1 / 2) f).symm, hP1, hP2, hP3, hP4, hP5]

end BridgeTest
end
end MillsCore

end

theorem OMA_E687_III_H2.sol : ∀ᶠ n : ℕ in Filter.atTop,
  -((fun n : ℕ => ⌊(n : ℝ) ^ (33/50 : ℝ)⌋₊ / 2) n : ℝ)^2/2 ≤ (fun (f : ℕ → ℝ) (a h : ℕ) =>
  f (a + 2*h) - 2 * f (a+h) + f a) (fun n : ℕ => Complex.re (∑' z : {s : ℂ // (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) s = 0},
  (analyticOrderNatAt (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) (z : ℂ) : ℂ) * ((n : ℂ) *
    ((1 - 1 / (n : ℂ)) / (2 - (z : ℂ)) -
     ((n : ℂ) ^ (z : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
      1 / (z : ℂ) + (n : ℂ) ^ (-1 : ℂ) / (1 + (z : ℂ))))))) (n+1) ((fun n : ℕ => ⌊(n : ℝ) ^ (33/50 : ℝ)⌋₊ / 2) n) :=
  MillsCore.BridgeTest.main_bridge

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R4_H1_R1.H2 :=
  OMA_E687_III_H2.sol
