import OMAStatements.S_arxiv_2611_30144
/-!
# Proof of arXiv:2611.30144
-/
section
open MeasureTheory Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace Matrix FourierTransform
open OMA.S_arxiv_2611_30144
open _root_ renaming AntitoneOn→𝔷,Complex→Β,Continuous→Ó,ContinuousAt→ῷ,Disjoint→ά,Finset→Ò,HasDerivAt→Õ,HasFDerivAt→Ρ,IntegrableOn→ℨ,Ioo_mem_nhdsGT→ⅅ,IsClosed→Ὃ,IsCompact→𝔾,IsOpen→Ὗ,LinearMap→ϩ,Matrix→Ù,Measurable→Į,MeasurableSet→Œ,MeasurePreserving→ⅇ,MonotoneOn→𝔲,OrthonormalBasis→Ὼ,StrictMonoOn→𝖂,Subtype→ᾕ,abs_add_le→Ä4,abs_div→𝔁,abs_le→Ħ,abs_lt→ķ,abs_mul→ă,abs_neg→𝔮,abs_nonneg→ê,abs_of_neg→ϫ,abs_of_nonneg→ą,abs_of_pos→à,abs_one→𝔯,abs_real_inner_le_norm→ϯ,abs_sub_comm→ἣ,abs_zero→ῳ,absurd→ℱ,add_comm→𝔀,add_le_add→𝕰,add_nonneg→ᾒ,add_pos_of_nonneg_of_pos→Í5,add_sub_cancel→𝓪,add_zero→Ł,ae_of_all→ı,antitoneOn_of_deriv_nonpos→Δ,beq_iff_eq→𝖚,beq_self_eq_true→Ò7,congrArg→ī,congrFun→ῂ,conj_trivial→Ů,continuousAt_const→𝖙,continuousWithinAt_const→Õ2,continuous_abs→ϵ,continuous_apply→ᾱ,continuous_const→Ö,continuous_finsetProd→𝒸,continuous_finsetSum→ς,continuous_fst→ϝ,continuous_id→ù,continuous_iff_continuousAt→Ὦ,continuous_norm→À4,continuous_of_dominated→𝔭,continuous_pow→𝔃,continuous_snd→χ,convex_Icc→ℎ,convex_Ici→Ô0,decide_eq_true_eq→𝓮,dist_zero_right→Ἒ,div_eq_mul_inv→Å2,div_eq_one_iff_eq→Æ1,div_le_div_iff_of_pos_right→𝒮,div_le_div_iff₀→Α,div_le_div_of_nonneg_left→ἐ,div_le_div_of_nonneg_right→ϰ,div_le_iff₀→Ŝ,div_le_one→Ὰ,div_lt_one→ϡ,div_mul_cancel₀→𝓉,div_mul_div_comm→Ä6,div_mul_eq_mul_div→𝕯,div_nonneg→Ο,div_one→ἡ,div_pos→î,div_pow→Ś,div_self→ὃ,dotProduct→ť,dotProduct_add→𝓹,dotProduct_smul→𝓴,eq_or_eq_neg_of_abs_eq→𝔰,eq_or_lt_of_le→ś,exists_hasDerivAt_eq_slope→𝓐,exists_nat_one_div_lt→𝕜,finSumFinEquiv→ľ,finrank_euclideanSpace_fin→𝕮,ge_of_tendsto→𝔸,gt_mem_nhds→ὑ,hasDerivAt_const→ě,hasDerivAt_id→ἥ,hasDerivAt_id'→ÿ,hasDerivAt_pow→Χ,hasFiniteIntegral_iff_ofReal→Á5,id_eq→𝓈,if_neg→Đ,if_pos→ğ,innerSL→ϖ,inner_add_left→ώ,inner_add_right→ύ,inner_neg_right→Ä8,inner_smul_right→Ē,inner_sub_left→ᾥ,inner_sub_right→ή,inner_zero_left→À3,integrableOn_Ioi_rpow_of_lt→Ó6,integrableOn_const→ℍ,integrable_exp_neg_mul_sq→Å,integrable_finsetSum→ἴ,integrable_indicator_iff→𝕻,integral_const→𝔪,integral_div→ὕ,integral_gaussian→𝓭,integral_indicator→Ϲ,integral_mono→ἇ,integral_mul_const→ℌ,integral_nonneg→ž,integral_pos_of_integrable_nonneg_nonzero→𝓊,integral_prod→𝔬,integral_prod_mul→𝖞,integral_prod_symm→𝓩,integral_sub→𝓳,interior_Icc→ℑ,interior_subset→Ὠ,inv_anti₀→𝔱,inv_inv→𝔻,inv_mul_cancel₀→ϒ,inv_mul_le_iff₀→Ῥ,inv_ne_zero→𝕴,inv_nonneg→Ϯ,inv_pos→ď,inv_pow→𝔹,isClosed_iInter→𝒱,isClosed_le→ϣ,isOpen_iInter_of_finite→Å9,isOpen_lt→Ϭ,isUnit_iff_ne_zero→𝖘,le_antisymm→Ŕ,le_div_iff₀→ἆ,le_max_left→ĵ,le_max_right→ἢ,le_min→𝔫,le_of_not_ge→ὔ,le_refl→Î5,le_rfl→ĩ,le_total→ῴ,le_trans→ĸ,lintegral_congr→ᾠ,lintegral_const_mul'→ℜ,lintegral_mono→ι,lintegral_prod_symm→𝖓,lt_div_iff₀→𝔨,lt_mem_nhds→Ὅ,lt_min→Ύ,lt_of_le_of_lt→π,lt_of_le_of_ne→ē,lt_of_lt_of_le→ġ,lt_of_mul_lt_mul_right→Á7,lt_of_not_ge→𝖁,lt_or_gt_of_ne→𝔳,lt_trans→ὡ,map_add→𝓌,map_smul→Ϫ,max_eq_left→ὐ,max_eq_right→ᾤ,max_le→𝓆,measurableSet_Icc→Ἑ,measurableSet_Iic→Ἰ,measurableSet_Ioc→Ä3,measurableSet_Ioi→ἠ,measurable_const→ῆ,measurable_fst→ὂ,measurable_id→ℊ,measurable_pi_apply→ῇ,measurable_snd→Ἳ,measure_closedBall_lt_top→ΐ,measure_empty→ᾗ,measure_iUnion_null→𝖒,measure_mono→ŵ,measure_union_le→Å8,measure_union_null→𝖗,min_eq_left→Ť,min_eq_right→Ţ,min_le_left→Ϟ,min_le_right→Ῑ,monotoneOn_of_deriv_nonneg→ⅉ,mul_assoc→Ę,mul_comm→ú,mul_eq_zero→𝓍,mul_inv→𝓎,mul_inv_cancel₀→Ϩ,mul_le_mul→Ă,mul_le_mul_of_nonneg_left→á,mul_le_mul_of_nonneg_right→ĺ,mul_le_of_le_one_left→Å3,mul_left_comm→ΰ,mul_lt_mul_of_pos_left→ἱ,mul_lt_mul_of_pos_right→𝔊,mul_ne_zero→ό,mul_neg→ῲ,mul_neg_of_pos_of_neg→Ê6,mul_nonneg→Ð,mul_nonneg_of_nonpos_of_nonpos→Ò6,mul_nonpos_of_nonneg_of_nonpos→𝒳,mul_one→ç,mul_one_div_cancel→ħ,mul_pos→Ý,mul_pow→ô,mul_self_le_mul_self→Ὣ,mul_zero→Ď,ne_iff_lt_or_gt→Ë2,ne_of_lt→𝔽,neg_one_mul→𝔶,neg_zero→𝓲,nhdsWithin_le_nhds→ᾄ,nonneg_of_mul_nonneg_right→Ó9,norm_add_sq_real→ℓ,norm_eq_zero→ᾔ,norm_indicator_le_norm_self→Â9,norm_nonneg→Č,norm_pos_iff→Ĕ,norm_smul→ţ,norm_sub_sq_real→Ἱ,norm_zero→ὓ,not_and_or→𝔴,not_forall→𝔂,not_lt→đ,nsmul_eq_mul→ἀ,ofReal_integral_eq_lintegral_ofReal→Ε,one_div→Γ,one_div_le_one_div_of_le→Ĩ,one_div_lt_one_div_of_lt→Í4,one_div_mul_cancel→Å7,one_div_one_div→Å6,one_div_pos→ᾃ,one_le_div→Ᾱ,one_le_pow₀→𝔩,one_mul→þ,one_pos→𝓋,one_pow→İ,one_smul→Ű,orthonormal_iff_ite→Æ2,pi_norm_le_iff_of_nonneg→𝕺,pow_add→ὅ,pow_le_pow_left₀→ᾑ,pow_mul→𝓇,pow_nonneg→ℹ,pow_pos→Ἂ,pow_succ→ὄ,real_inner_comm→Ċ,real_inner_self_eq_norm_sq→Ĺ,real_inner_smul_left→ö,real_inner_smul_right→𝒿,reduceIte→ė,self_mem_nhdsWithin→Ί,setIntegral_congr_fun→𝔅,setIntegral_const→𝕖,setIntegral_le_integral→𝕽,setIntegral_mono_on→Ώ,setIntegral_union→𝓬,setLIntegral_le_lintegral→Ä9,smul_eq_mul→ó,smul_smul→Ķ,sq_abs→ü,sq_eq_one_iff→Å4,sq_eq_zero_iff→Ἲ,sq_le_sq'→ᾰ,sq_nonneg→Í,sq_pos_of_ne_zero→Å5,sq_pos_of_pos→Ŀ,sub_eq_add_neg→Ä7,sub_eq_zero→ᾲ,sub_ne_zero→Ä5,sub_neg→𝓏,sub_nonneg→ż,sub_nonpos→ᾢ,sub_pos→ŀ,sub_self→Ż,sub_smul→𝔵,sub_zero→Υ,sum_inner→ὒ,tendsto_const_nhds→ἵ,tendsto_integral_filter_of_dominated_convergence→Í0,tendsto_integral_of_dominated_convergence→Â5,tendsto_natCast_atTop_atTop→À6,tendsto_neg_atBot_atTop→Æ0,tendsto_neg_atTop_atBot→Å0,tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within→𝓺,tendsto_nhds_unique→Å1,true_and→ᾴ,two_ne_zero→Ν,two_pos→ř,volume_preserving_piFinSuccAbove→ϙ,zero_add→ἦ,zero_div→Ἁ,zero_le_one→Ź,zero_le_two→ώ,zero_lt_one→ϭ,zero_mul→Ϣ,zero_pow→Τ
open _root_.AddHom renaming coe_mk→ᾣ
open _root_.Bool renaming and_eq_true→ℰ
open _root_.Bornology renaming IsBounded→𝔧
open _root_.Classical renaming choose→ᾐ,choose_spec→Ὺ
open _root_.Complex renaming I→Ĵ,I_ne_zero→Õ1,continuous_ofReal→Ò1,exp→Ū,exp_mul_I→Õ0,exp_zero→Ö0,ofRealCLM→𝓣,ofReal_injective→Ò3,ofReal_zero→Ó8
open _root_.Continuous renaming intervalIntegrable→Ø2
open _root_.ContinuousLinearMap renaming smulRight→τ
open _root_.ENNReal renaming ofReal→Ë,ofReal_eq_ofReal_iff→Â2,ofReal_le_ofReal→ŋ,ofReal_le_ofReal_iff→𝓜,ofReal_lt_top→𝒢,ofReal_mul→ň,ofReal_ne_top→ϋ,ofReal_one→ℯ,ofReal_prod_of_nonneg→É7,ofReal_toReal→Ó3,ofReal_zero→Ù0,toReal_mono→ἷ,toReal_mul→Ὸ,toReal_ofReal→ş,toReal_pos→Ô4
open _root_.Equiv renaming Perm→Ϗ,piCongrLeft→Ï7
open _root_.EuclideanSpace renaming basisFun→𝕞,inner_single_left→ϔ,proj→ἓ,real_norm_sq_eq→ĕ,single→õ
open _root_.Filter renaming Tendsto→ñ,eventuallyEq_iff_exists_mem→Ï3,eventually_ge_atTop→Â4,eventually_lt_atBot→Ö8
open _root_.Filter.Eventually renaming of_forall→Ú
open _root_.Fin renaming cases→Ų,cons→Ô,cons_succ→𝓁,cons_zero→ἤ,elim0→ϗ,eq_zero→Ã3,sum_univ_succ→ĉ
open _root_.Finset renaming add_sum_erase→ϱ,card_compl→𝖎,card_eq_of_bijective→Ñ1,card_univ→ῖ,disjoint_filter→Â1,disjoint_left→𝒹,filter_eq'→Õ9,inf'_le→Ϧ,le_sup'→ὶ,lt_inf'_iff→Ô9,measurable_sum→È7,mem_Icc→𝓢,mem_biUnion→Ù1,mem_erase→Η,mem_filter→â,mem_image→Ή,mem_image_of_mem→Á3,mem_union→𝔟,mem_univ→Û,mul_prod_erase→Á6,mul_sum→è,not_disjoint_iff→Ì4,not_nonempty_iff_eq_empty→𝕆,prod_biUnion→Ô3,prod_bij→Ø5,prod_congr→ἑ,prod_const→ᾂ,prod_eq_zero→Ê1,prod_le_prod→Ὡ,prod_mul_distrib→Ì3,prod_nonneg→Ï2,prod_pos→ϲ,prod_subset→Ô8,single_le_sum→Ἧ,subset_univ→ὤ,sum_add_distrib→ę,sum_apply→𝔇,sum_biUnion→𝓶,sum_bij→𝔏,sum_comm→Κ,sum_congr→Ê,sum_const→ψ,sum_const_zero→𝕷,sum_eq_zero→ϥ,sum_eq_zero_iff_of_nonneg→ὧ,sum_filter→Á8,sum_insert→Õ8,sum_ite_mem→Ἕ,sum_le_sum→ċ,sum_lt_sum→𝖍,sum_mul→ĳ,sum_neg_distrib→K,sum_nonneg→Ĝ,sum_sub_distrib→ũ,sum_subset→𝒩,sum_union→É4,univ→Ç,univ_inter→Ἓ
open _root_.Fintype renaming card_fin→Θ,card_subtype→ί
open _root_.Function renaming comp_apply→Ϥ,comp_def→𝓵,update→Ì5,update_of_ne→𝔈,update_self→É3
open _root_.Int renaming cast_ofNat→𝓃,cast_one→ἅ,cast_zero→Ã6,natCast_natAbs→Ã7
open _root_.LinearIsometry renaming id→𝕶,mk→𝕵
open _root_.LinearIsometryEquiv renaming ofSurjective→Ë7
open _root_.LinearMap renaming coe_mk→ᾅ,det→ᾳ,det_id→À9,det_smul→À5,det_toMatrix→Ò2,toMatrix_apply→Ñ0
open _root_.Matrix renaming add_apply→Ἶ,add_mulVec→𝓥,conjTranspose_apply→Ò0,conjTranspose_eq_transpose_of_trivial→Ὕ,det_mul→ᾖ,det_one→ℛ,diag→𝓽,diagonal→ŷ,diagonal_mul_diagonal→Ð9,diagonal_one→Ô2,dotProduct_mulVec→𝓀,fromBlocks→𝓤,fromBlocks_multiply→Ñ9,inv_eq_right_inv→Ò8,isHermitian_one→𝕲,mulVec→ἁ,mulVec_add→𝖌,mulVec_mulVec→𝕼,mulVec_smul→𝖆,mul_apply→Ŷ,mul_assoc→Ἵ,mul_nonsing_inv→Ó1,mul_one→𝓱,mul_smul→𝓫,mul_sub→𝖝,of→č,of_apply→Ŏ,one_apply→ℐ,one_apply_eq→𝖀,one_mul→𝖜,one_mulVec→ᾁ,posDef_iff_dotProduct_mulVec→Έ,smul_apply→Ι,smul_mul→ℒ,smul_mulVec→𝓡,star_eq_conjTranspose→ὦ,sum_apply→ϊ,trace→𝓸,trace_smul→ℇ,trace_sum→ℏ,transpose_apply→Ó0,vecMul_mulVec→Ó7
open _root_.MeasurableEquiv renaming piFinSuccAbove→ŕ,toLp→Ľ
open _root_.Measure renaming measurePreserving_neg→𝖑,pi→ᾶ,pi_univ→𝖔,prod_apply→Ô1,real_def→ὺ,restrict_univ→ᾀ,volume_eq_prod→ω
open _root_.MeasureTheory renaming Integrable→Ø,Measure→Ĉ,integral_Icc_eq_integral_Ioc→ῄ,integral_add→ϓ,integral_congr_ae→Ὀ,integral_const_mul→ć,integral_finsetSum→ῶ,integral_image_eq_integral_abs_det_fderiv_smul→Ç5,lintegral_image_eq_lintegral_abs_det_fderiv_mul→𝒜,volume→É
open _root_.Metric renaming closedBall→έ,continuousAt_iff→𝕭,eventually_nhds_iff→Ø8,isBounded_iff_subset_closedBall→Ὲ,isClosed_closedBall→Ñ8,isCompact_of_isClosed_isBounded→𝔛,mem_closedBall→ἒ,tendsto_atTop→ῢ
open _root_.Module renaming finrank→Ä2
open _root_.Nat renaming add_le_add_right→𝔠,card_eq_fintype_card→ὲ,cast_le→Ñ7,cast_ne_zero→Λ,cast_nonneg→ļ,cast_ofNat→𝓅,cast_one→ϧ,cast_pos→ø,div_add_mod→Μ,div_lt_iff_lt_mul→ἳ,div_pos→𝓨,div_self→À8,factorial→Ã8,factorial_ne_zero→Ä0,factorial_succ→Ã9,le_div_iff_mul_le→ϳ,mod_lt→Ⅎ,mul_div_cancel→𝖐,mul_le_mul_right→ῦ,mul_mod_left→𝖛,mul_pos→ì,one_pos→ā,sub_add_cancel→𝖏,succ_pos→𝓰
open _root_.Ne renaming symm→ϑ
open _root_.OMA.S_arxiv_2611_30144 renaming IsBalanced→Ἷ,balancedVolume→ŝ,sectionVolume→ð
open _root_.Or renaming inl→Ž,inr→ϐ
open _root_.Pi renaming add_apply→Ä1,neg_apply→𝔦,zero_apply→𝔥
open _root_.PiLp renaming add_apply→Ω,continuous_ofLp→𝕿,continuous_toLp→ό,inner_apply→ŏ,norm_single→ᾆ,single_apply→Ὧ,smul_apply→υ,volume_preserving_ofLp→ἰ,volume_preserving_toLp→Ἦ
open _root_.RCLike renaming inner_apply→Ō
open _root_.Real renaming add_one_le_exp→ὼ,continuous_exp→Á0,continuous_sinc→ῥ,cos→Ī,cos_le_one→Æ7,cos_sq'→À7,cos_two_mul→𝖕,cos_zero→Æ6,dist_eq→𝓼,exp→Á,exp_add→Ř,exp_le_exp→ů,exp_le_one_iff→Ζ,exp_log→ℭ,exp_mul→Ç2,exp_nat_mul→ὰ,exp_neg→Ç3,exp_one_gt_d9→Æ4,exp_pos→ë,exp_zero→ᾓ,fourierInv_eq'→Õ7,hasDerivAt_cos→𝔓,hasDerivAt_exp→ύ,hasDerivAt_sin→Ὢ,inv_rpow→Ὁ,log→Æ,log_div→ᾡ,log_exp→Ϡ,log_inv→Ÿ,log_le_log→𝔤,log_le_log_iff→Õ6,log_le_sub_one_of_pos→𝕦,log_lt_sub_one_of_pos→Ã0,log_mul→ő,log_nonneg→𝓯,log_nonpos→Ã1,log_one→𝓻,log_pow→Ὄ,log_prod→𝓧,log_rpow→𝓦,log_sqrt→À2,lt_sqrt→𝕀,mul_rpow→À1,mul_self_sqrt→ῠ,norm_eq_abs→ã,one_le_exp→Ç4,one_rpow→Ç1,pi→Ä,pi_gt_d4→𝓷,pi_gt_three→Æ9,pi_lt_d4→Æ8,pi_ne_zero→Ĳ,pi_pos→Ğ,rpow_add→Ò9,rpow_def_of_pos→Â8,rpow_le_rpow→Ϸ,rpow_lt_rpow→Ã2,rpow_mul→Ŭ,rpow_natCast→ἶ,rpow_neg→Ξ,rpow_nonneg→Ϝ,rpow_one→À0,rpow_pos_of_pos→Ļ,rpow_sum_of_pos→𝕛,rpow_two→𝕗,sin→Ő,sin_nonneg_of_mem_Icc→Â7,sin_pos_of_pos_of_lt_pi→𝕝,sin_two_pi→Í7,sinc→Ñ,sinc_neg→Ό,sinc_of_ne_zero→Ϛ,sinc_zero→Ò5,sq_sqrt→ò,sqrt→Ã,sqrt_div→ἃ,sqrt_eq_rpow→Ἐ,sqrt_le_iff→𝕁,sqrt_le_left→Ø4,sqrt_le_one→Æ3,sqrt_le_sqrt→𝓘,sqrt_lt_sqrt→Ø3,sqrt_mul→ź,sqrt_nonneg→Ą,sqrt_one→ᾦ,sqrt_pos→ä,sqrt_prod→Ò4,sqrt_sq→ἕ,tendsto_exp_atBot→Æ5,volume_Icc→Ç0,volume_Ioc→Ø7,zero_rpow→ῤ
open _root_.Set renaming Icc→ï,Ici→Ἢ,Ico→Ø9,Iic→ϕ,Iic_disjoint_Ioc→Õ5,Iic_union_Ioc_eq_Iic→Ó4,Iio→ἧ,Ioc→Ì2,Ioi→ł,Ioo→Ĭ,Ioo_subset_Icc_self→ᾇ,PairwiseDisjoint→Õ4,disjoint_left→Ö7,indicator→𝓂,indicator_nonneg→Õ3,indicator_of_mem→Ŋ,indicator_of_notMem→ŧ,left_mem_Icc→𝓛,mem_Icc→ℼ,mem_Ici→Ã4,mem_Ico→Ö6,mem_Iio→𝖅,mem_Ioi→𝓖,mem_empty_iff_false→𝕳,mem_iUnion→𝕐,mem_image→Ã5,mem_ofPred_eq→ŉ,mem_preimage→Ϻ,mem_union→𝖋,mem_univ→Á1,right_mem_Icc→È6,self_mem_Ici→Ö9,uIcc→Í1,uIcc_of_le→ℾ,univ→Ć
open _root_.Submodule renaming smul_mem→Ῡ,span→Ù2,span_le→𝖄,subset_span→𝓔,sum_mem→𝖃
open _root_.Subsingleton renaming elim→ᾧ
open _root_.Sum renaming inl→Ὓ,inr→Ὑ
open _root_.WithLp renaming ofLp→Ð3,ofLp_toLp→𝓙,toLp→Î
open _root_.intervalIntegral renaming integral_add→Í6,integral_add_adjacent_intervals→𝓿,integral_comp_neg→𝕬,integral_congr→Ῠ,integral_congr_ae→Ì1,integral_const_mul→Ö5,integral_eq_sub_of_hasDerivAt→Ᾰ,integral_finsetSum→Ö4,integral_mono_on→Â3,integral_of_le→Ἠ
namespace CubeProof
noncomputable section
lemma ℙ {k:ℕ} (r:Fin k→ℝ) (_:∀ j,0 ≤  r j) :
  É {x:E k | ∀ j,|x j| ≤ r j}=∏ j:Fin k,Ë (2*r j):=by
 have a:{x:E k | ∀ j,|x j| ≤ r j} =
   (Ð3:E k→(Fin k→ℝ)) ⁻¹' Ć.pi (λ j=>ï (-r j) (r j)):=by
  ext x;simp only[ŉ,Ϻ,Set.mem_univ_pi,ℼ,Ħ]
 rw[a,(ἰ (Fin k)).measure_preimage
  (Œ.univ_pi λ j=>Ἑ).nullMeasurableSet]
 change (ᾶ λ _:Fin k=>(É:Ĉ ℝ)) (Ć.pi λ j=>ï (-r j) (r j))=_
 rw[Ĉ.pi_pi]
 refine ἑ rfl λ j _=>?_
 rw[Ç0];congr 1;ring
lemma ℋ {ι:Type*} {k:ℕ} (s:Ò ι) (g:ι→ E k) (j:Fin k) :
  (∑ i∈s,g i) j=∑ i∈s,g i j:=by
 classical
 induction s using Ò.induction with
 | empty=>simp
 | insert a s ha ih=>rw[Õ8 ha,Õ8 ha,Ω,ih]
lemma ῃ {k:ℕ} (U:E k ≃ₗᵢ[ℝ] E k) :
  ⅇ U É É:=by
 let b:=(𝕞 (Fin k) ℝ).map U
 have c:(b.repr:E k→ E k)=U.symm:=by
  ext x j
  simp only[b,Ὼ.repr_apply_apply,Ὼ.map_apply,
   EuclideanSpace.basisFun_apply,LinearIsometryEquiv.inner_map_eq_flip,
   ϔ,þ,starRingEnd_apply,star_trivial]
 have a:ⅇ U.symm É É:=by
  simpa only[c] using b.measurePreserving_repr
 have d:=a.symm (U.symm.toHomeomorph.toMeasurableEquiv)
 simpa using d
lemma ὀ (n:ℕ):Ὃ (cube n):=by
 have:cube n=⋂ i:Fin n,{x:E n | |x i| ≤ (1/2:ℝ)}:=by ext x;simp[cube]
 rw[this]
 exact 𝒱 λ i=>ϣ (ϵ.comp (ἓ i).continuous) Ö
lemma ῐ {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) :
  Œ (f ⁻¹' cube n) :=
 ((ὀ n).preimage f.continuous).measurableSet
lemma 𝕂 {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) (U:E k ≃ₗᵢ[ℝ] E k) :
  ð (f.comp U.toLinearIsometry)=ð f:=by
 unfold ð
 have a:(f.comp U.toLinearIsometry) ⁻¹' cube n=U ⁻¹' (f ⁻¹' cube n):=rfl
 rw[a]
 exact (ῃ U).measure_preimage
  (ῐ f).nullMeasurableSet
lemma Ê3 {n k:ℕ} (f g:E k →ₗᵢ[ℝ] E n)
  (e:f.toLinearMap.range=g.toLinearMap.range) :
  ð f=ð g:=by
 let c :=f.equivRange
 let a :=g.equivRange
 let b :=LinearIsometryEquiv.ofEq _ _ e
 let U :=c.trans (b.trans a.symm)
 have d:g.comp U.toLinearIsometry=f:=by
  apply LinearIsometry.ext;intro x
  change (a (U x):E n)=f x
  simp[U,b,c,a]
 rw[←d,𝕂]
lemma Ἇ {n k:ℕ} (b:Fin n→ Fin k) (j:Fin k) :
  blockSize b j=(Ç.filter λ i:Fin n=>b i=j).card:=by
 unfold blockSize
 rw[ὲ,ί]
lemma Ì9 {n k:ℕ} (b:Fin n→ Fin k)
  (e:∀ j,blockSize b j=n/k∨blockSize b j=n/k+1)
  (i:Nat.card {j // blockSize b j=n/k+1}=n % k) :
  ∏ j:Fin k,(blockSize b j:ℝ) =
   ((n/k:ℕ):ℝ)^(k-n % k)*((n/k+1:ℕ):ℝ)^(n % k):=by
 let S :=Ç.filter λ j=>blockSize b j=n/k+1
 have f:S.card=n % k:=by
  rw[←i,ὲ,ί]
 have g:Sᶜ.card=k-n % k:=by
  rw[𝖎,Θ,f]
 rw[←Ò.prod_compl_mul_prod S]
 congr 1
 ·calc
   ∏ j∈Sᶜ,(blockSize b j:ℝ)
    = ∏ _j∈Sᶜ,((n/k:ℕ):ℝ):=by
     refine ἑ rfl λ j a=>?_
     have c:blockSize b j≠n/k+1:=by simpa[S] using a
     rcases e j with h | h
     ·exact_mod_cast h
     ·exact ℱ h c
   _=((n/k:ℕ):ℝ)^(k-n % k):=by rw[ᾂ,g]
 ·calc
   ∏ j∈S,(blockSize b j:ℝ)
    = ∏ _j∈S,((n/k+1:ℕ):ℝ):=by
     refine ἑ rfl λ j a=>?_
     have d:blockSize b j=n/k+1:=by simpa[S] using a
     exact_mod_cast d
   _=((n/k+1:ℕ):ℝ)^(n % k):=by rw[ᾂ,f]
def ὁ {n k:ℕ} (b:Fin n→ Fin k) (a:Fin n→ℝ)
  (f:∀ i,a i=1∨a i=-1) (e:∀ j,0< blockSize b j) :
  E k →ₗᵢ[ℝ] E n:=by
 let T:E k →ₗ[ℝ] E n :=
  {toFun:=λ x=>Î 2 λ i=>a i/Ã (blockSize b (b i):ℝ)*x (b i)
   map_add':=λ x y=>by ext i;simp[mul_add]
   map_smul':=λ c x=>by ext i;simp[ΰ] }
 refine T.isometryOfInner λ x y=>?_
 simp only[ŏ,Ō,Ů,T,ᾅ,ᾣ]
 have o:∀ i:Fin n,
   (a i/Ã (blockSize b (b i):ℝ)*y (b i)) *
    (a i/Ã (blockSize b (b i):ℝ)*x (b i)) =
   (1/(blockSize b (b i):ℝ))*(y (b i)*x (b i)):=by
  intro i
  have m:a i^2=1:=by rcases f i with h | h <;> rw[h] <;> norm_num
  have d:(0:ℝ)<(blockSize b (b i):ℝ):=ø.mpr (e (b i))
  have l:Ã (blockSize b (b i):ℝ)^2=(blockSize b (b i):ℝ):=ò d.le
  field_simp[d.ne',(ä.mpr d).ne']
  rw[m,l];ring
 simp_rw[o]
 rw[←Ò.sum_fiberwise_of_maps_to (g:=b) (t:=Ç) (λ _ _=>Û _)]
 refine Ê rfl λ j _=>?_
 have p:∑ i∈Ç.filter (λ i:Fin n=>b i=j),
   (1/(blockSize b (b i):ℝ))*(y (b i)*x (b i)) =
   ∑ _i∈Ç.filter (λ i:Fin n=>b i=j),
    (1/(blockSize b j:ℝ))*(y j*x j) :=
  Ê rfl λ i q=>by rw[(â.mp q).2]
 rw[p,ψ,ἀ,←Ἇ]
 have d:(0:ℝ)<(blockSize b j:ℝ):=ø.mpr (e j)
 field_simp[d.ne']
lemma 𝒾 {k:ℕ} (x:E k) :
  x=∑ j:Fin k,x j • õ j (1:ℝ):=by
 ext j
 rw[ℋ]
 simp[õ,Ὧ]
lemma 𝕢 {n k:ℕ} (b:Fin n→ Fin k) (a:Fin n→ℝ)
  (g:∀ i,a i=1∨a i=-1) (e:∀ j,0< blockSize b j) :
  (ὁ b a g e).toLinearMap.range =
   Ù2 ℝ (Set.range λ j:Fin k =>
    (Î 2 (λ i=>if b i=j then a i else 0):E n)):=by
 apply Ŕ
 ·rintro _ ⟨x,rfl⟩
  rw[𝒾 x,map_sum]
  refine 𝖃 _ λ j _=>?_
  rw[Ϫ]
  refine Ῡ _ _ ?_
  have d:(ὁ b a g e).toLinearMap (õ j (1:ℝ)) =
    (Ã (blockSize b j:ℝ))⁻¹ •
     (Î 2 (λ i=>if b i=j then a i else 0):E n):=by
   ext i
   change a i/Ã (blockSize b (b i):ℝ)*(õ j (1:ℝ) (b i)) =
    (Ã (blockSize b j:ℝ))⁻¹*(if b i=j then a i else 0)
   simp only[õ,Ὧ]
   by_cases c:b i=j
   ·subst c;simp[Å2,ú]
   ·simp[c]
  rw[d]
  exact Ῡ _ _ (𝓔 ⟨j,rfl⟩)
 ·rw[𝖄]
  rintro _ ⟨j,rfl⟩
  refine ⟨Ã (blockSize b j:ℝ) • õ j (1:ℝ),?_⟩
  ext i
  change a i/Ã (blockSize b (b i):ℝ) *
    ((Ã (blockSize b j:ℝ) • õ j (1:ℝ)) (b i)) =
   if b i=j then a i else 0
  simp only[υ,ó,õ,Ὧ]
  have f:(0:ℝ)<(blockSize b j:ℝ):=ø.mpr (e j)
  by_cases c:b i=j
  ·subst c
   simp only[↓ė,ç]
   have hs :=(ä.mpr f).ne'
   field_simp[hs]
  ·simp[c]
lemma Ê9 {n k:ℕ} (b:Fin n→ Fin k) (a:Fin n→ℝ)
  (g:∀ i,a i=1∨a i=-1) (f:∀ j,0< blockSize b j) :
  ð (ὁ b a g f) =
   Ë (Ã (∏ j:Fin k,(blockSize b j:ℝ))):=by
 unfold ð
 have o:(ὁ b a g f) ⁻¹' cube n =
   {x:E k | ∀ j:Fin k,|x j| ≤ Ã (blockSize b j:ℝ)/2}:=by
  ext x
  change (∀ i:Fin n,|a i/Ã (blockSize b (b i):ℝ)*x (b i)| ≤ 1/2)↔_
  constructor
  ·intro h j
   have m:(Ç.filter λ i:Fin n=>b i=j).Nonempty:=by
    rw[←Ò.card_pos,←Ἇ];exact f j
   obtain ⟨i,q⟩:=m
   have l :=(â.mp q).2
   have d:=h i
   rw[l] at d
   have e:|a i|=1:=by rcases g i with h' | h' <;> rw[h'] <;> norm_num
   have c :=ä.mpr (ø.mpr (f j))
   rw[ă,𝔁,e,à c] at d
   rw[Γ,Ῥ c] at d;linarith
  ·intro h i
   have e:|a i|=1:=by rcases g i with h' | h' <;> rw[h'] <;> norm_num
   have c :=ä.mpr (ø.mpr (f (b i)))
   rw[ă,𝔁,e,à c,Γ,Ῥ c]
   linarith [h (b i)]
 rw[o,ℙ _ (λ j=>by positivity)]
 have p:∀ j:Fin k,2*(Ã (blockSize b j:ℝ)/2)=Ã (blockSize b j:ℝ) :=
  λ j=>by ring
 simp_rw[p]
 rw[←É7 (λ j _=>Ą _),
  Ò4 _ (λ j _=>ļ _)]
lemma ὖ {n k:ℕ} (r:1 ≤ k) (d:k ≤ n)
  (f:E k →ₗᵢ[ℝ] E n) (m:Ἷ k f.toLinearMap.range) :
  ð f=ŝ n k:=by
 obtain ⟨b,p,i,a,l,o⟩:=m
 have e:∀ j,0< blockSize b j:=λ j=>by
  have q :=𝓨 d (by omega)
  rcases a j with h | h <;> omega
 let g:=ὁ b p i e
 have c:f.toLinearMap.range=g.toLinearMap.range:=by
  rw[o,𝕢]
 rw[Ê3 f g c,Ê9,
  Ì9 b a l]
 rfl
lemma 𝔑 {n k:ℕ} (C:1 ≤ k) (e:k ≤ n) :
  ∃ f:E k →ₗᵢ[ℝ] E n,Ἷ k f.toLinearMap.range∧ð f=ŝ n k:=by
 have a:0< k:=by omega
 let b:Fin n→ Fin k:=λ i=>⟨i.val % k,Ⅎ _ a⟩
 have u:∀ j:Fin k,blockSize b j=n/k+if j.val< n % k then 1 else 0:=by
  intro j
  rw[Ἇ]
  let m:=n/k+if j.val< n % k then 1 else 0
  refine Ñ1 (λ t c=>⟨t*k+j.val,?_⟩) ?_ ?_ ?_
  ·have v:(n/k)*k+n % k=n:=by linarith [Μ n k,ú k (n/k)]
   by_cases d:j.val< n % k
   ·simp only[d,↓ė] at c
    have l:t*k ≤ (n/k)*k:=ῦ k (by omega)
    omega
   ·simp only[d,↓ė,Ł] at c
    have l:(t+1)*k ≤ (n/k)*k:=ῦ k (by omega)
    have J:t*k+k=(t+1)*k:=by ring
    have x:j.val< k:=j.isLt
    omega
  ·intro i F
   have B:i.val % k=j.val:=ī Fin.val (â.mp F).2
   have I:(i.val/k)*k+i.val % k=i.val:=by
    linarith [Μ i.val k,ú k (i.val/k)]
   have H:(n/k)*k+n % k=n:=by
    linarith [Μ n k,ú k (n/k)]
   refine ⟨i.val/k,?_,?_⟩
   ·by_cases d:j.val< n % k
    ·simp only[d,↓ė]
     by_contra o
     have l:(n/k+1)*k ≤ (i.val/k)*k:=ῦ k (by omega)
     have r:n % k< k:=Ⅎ n a
     have y:i.val< n:=i.isLt
     nlinarith
    ·simp only[d,↓ė,Ł]
     by_contra o
     have l:(n/k)*k ≤ (i.val/k)*k:=ῦ k (by omega)
     have y:i.val< n:=i.isLt
     nlinarith
   ·ext;dsimp only;omega
  ·intro t c
   simp only[â,Û,ᾴ]
   ext;simp[b,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt j.isLt]
  ·intro w q _ _ p
   have l:w*k+j.val=q*k+j.val:=ī Fin.val p
   exact Nat.eq_of_mul_eq_mul_right a (by omega)
 have g:∀ j,blockSize b j=n/k∨blockSize b j=n/k+1:=λ j=>by
  rw[u j];split_ifs <;> simp
 have D:Nat.card {j // blockSize b j=n/k+1}=n % k:=by
  rw[ὲ,ί]
  have A:(Ç.filter λ j:Fin k=>blockSize b j=n/k+1) =
    Ç.filter λ j:Fin k=>j.val< n % k:=by
   ext j;simp only[â,Û,ᾴ,u j]
   split_ifs with h <;> simp[h]
  rw[A]
  refine Ñ1
   (λ t c=>⟨t,ὡ c (Ⅎ n a)⟩) ?_ ?_ ?_
  ·intro j d;exact ⟨j.val,(â.mp d).2,rfl⟩
  ·intro t c;simp[c]
  ·intro w q _ _ h;exact ī Fin.val h
 have z:∀ j,0< blockSize b j:=λ j=>by
  have G:0< n/k:=𝓨 e a
  rcases g j with h | h <;> omega
 let f:=ὁ b (λ _=>1) (λ _=>Ž rfl) z
 have s:Ἷ k f.toLinearMap.range :=
  ⟨b,λ _=>1,λ _=>Ž rfl,g,D,𝕢 _ _ _ _⟩
 exact ⟨f,s,ὖ C e f s⟩
def Â {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) (i:Fin n):E k :=
 Î 2 λ j=>f (õ j 1) i
lemma ŗ {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) (i:Fin n) (x:E k) :
  ⟪Â f i,x⟫=f x i:=by
 conv_rhs=>rw[𝒾 x,map_sum]
 simp only[ŏ,Ō,Ů,Â,Ϫ]
 rw[ℋ]
 refine Ê rfl λ j _=>by simp[υ]
lemma Ϙ {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) :
  f ⁻¹' cube n={x:E k | ∀ i:Fin n,|⟪Â f i,x⟫| ≤ (1/2:ℝ)}:=by
 ext x;simp only[Ϻ,cube,ŉ,ŗ]
lemma 𝒽 {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) (x y:E k) :
  ∑ i:Fin n,⟪Â f i,x⟫*⟪Â f i,y⟫=⟪x,y⟫:=by
 have h:=f.inner_map_map x y
 rw[ŏ] at h
 simpa only[ŗ,Ō,Ů,ú] using h
lemma ἲ {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) (x:E k) :
  ∑ i:Fin n,⟪Â f i,x⟫^2=‖x‖^2:=by
 have h:=𝒽 f x x
 simp_rw[←sq] at h
 rw[h,Ĺ]
lemma Ὥ {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) :
  ∑ i:Fin n,‖Â f i‖^2=(k:ℝ):=by
 have b:∀ i:Fin n,‖Â f i‖^2=∑ j:Fin k,(f (õ j 1) i)^2:=by
  intro i;rw[ĕ];rfl
 simp_rw[b]
 rw[Κ]
 have a:∀ j:Fin k,∑ i:Fin n,(f (õ j 1) i)^2=1:=by
  intro j
  have:=ἲ f (õ j (1:ℝ))
  simp only[ŗ,ᾆ,ã,𝔯,İ] at this
  exact this
 simp[a]
lemma Î2 {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) (i:Fin n) :
  ‖Â f i‖^2 ≤ 1:=by
 by_cases b:Â f i=0
 ·simp[b]
 ·have c :=Ŀ (Ĕ.mpr b)
  have d:=ἲ f (Â f i)
  have a :=
   Ἧ (f:=λ j=>⟪Â f j,Â f i⟫^2) (λ j _=>Í _) (Û i)
  rw[d,Ĺ] at a
  nlinarith
lemma É1 {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) :
  έ (0:E k) (1/2)⊆f ⁻¹' cube n:=by
 intro x a
 rw[ἒ,Ἒ] at a
 rw[Ϙ]
 intro i
 calc
  |⟪Â f i,x⟫| ≤ ‖Â f i‖*‖x‖:=ϯ _ _
  _ ≤ 1*(1/2):=by
    have b:‖Â f i‖ ≤ 1:=by
     have:=Î2 f i;nlinarith [Č (Â f i)]
    exact Ă b a (Č _) Ź
  _=1/2:=þ _
lemma 𝔒 {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) :
  f ⁻¹' cube n⊆έ (0:E k) (Ã n/2):=by
 intro x a
 rw[ἒ,Ἒ]
 rw[Ϙ] at a
 have b:‖x‖^2 ≤ (Ã n/2)^2:=by
  rw[←ἲ f x]
  calc
   ∑ i:Fin n,⟪Â f i,x⟫^2
    ≤ ∑ _i:Fin n,((1/2:ℝ)^2):=ċ λ i _ =>
      sq_le_sq.mpr (by simpa[ą (by norm_num:(0:ℝ) ≤ 1/2)] using a i)
   _=(n:ℝ)/4:=by simp[ψ];ring
   _=(Ã n/2)^2:=by rw[Ś,ò (ļ n)];ring
 nlinarith [Č x,Ą n]
lemma Ï9 {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n):0<ð f:=by
 refine ġ ?_ (ŵ (É1 f))
 exact Metric.measure_closedBall_pos É 0 (by norm_num)
lemma ἔ {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n):ð f<⊤ :=
 π (ŵ (𝔒 f)) ΐ
def Þ {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n):ℝ :=
 (ð f).toReal
lemma ϻ {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n):0<Þ f :=
 Ô4 (Ï9 f).ne' (ἔ f).ne
lemma ū {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) :
  Ë (Þ f)=ð f :=
 Ó3 (ἔ f).ne
lemma Ï5 {n:ℕ} (c:1 ≤ n) (f:E 1 →ₗᵢ[ℝ] E n) :
  ð f ≤ ŝ n 1 ∧
  (ð f=ŝ n 1↔Ἷ 1 f.toLinearMap.range):=by
 let a:Fin n→ℝ:=λ i=>f (õ 0 1) i
 have D:∑ i:Fin n,(a i)^2=1:=by
  have:=ἲ f (õ 0 (1:ℝ))
  simp only[ŗ,ᾆ,ã,𝔯,İ] at this
  exact this
 have l:(Ç:Ò (Fin n)).Nonempty :=
  Ò.univ_nonempty_iff.mpr ⟨⟨0,c⟩⟩
 let M:ℝ:=Ç.sup' l (λ i=>|a i|)
 have y:1/Ã n ≤ M:=by
  have F:1/(n:ℝ) ≤ M^2:=by
   have t:(1:ℝ) ≤ (n:ℝ)*M^2:=by
    calc
     (1:ℝ)=∑ i:Fin n,(a i)^2:=D.symm
     _ ≤ ∑ _i:Fin n,M^2:=ċ λ i _=>by
       have d:|a i| ≤ M:=ὶ (λ j=>|a j|) (Û i)
       rw[←ü (a i)]
       exact ᾰ (by linarith [ê (a i)]) d
     _=(n:ℝ)*M^2:=by simp
   have e:(0:ℝ)< n:=ø.mpr c
   rwa[Ŝ e,ú]
  have G :=ĸ (ê (a ⟨0,c⟩)) (ὶ (λ j=>|a j|) (Û _))
  have b:0<Ã n:=ä.mpr (ø.mpr c)
  have B:(1/Ã n)^2 ≤ M^2:=by
   rwa[Ś,İ,ò (ļ n)]
  nlinarith
 have k:0< M:=ġ (by positivity) y
 have H:f ⁻¹' cube n={x:E 1 | ∀ j:Fin 1,|x j| ≤ 1/(2*M)}:=by
  ext x
  simp only[Ϻ,cube,ŉ,Fin.forall_fin_one]
  have q:∀ i:Fin n,f x i=a i*x 0:=λ i=>by
   rw[←ŗ f i x,ŏ,Fin.sum_univ_one]
   simp[Â,a,Ō,ú]
  simp_rw[q,ă]
  constructor
  ·intro h
   obtain ⟨z,_,r⟩:=Ò.exists_mem_eq_sup' l (λ i=>|a i|)
   have:=h z
   rw[←r] at this
   rw[ἆ (by positivity:0<2*M)]
   linarith
  ·intro h i
   have d:|a i| ≤ M:=ὶ (λ j=>|a j|) (Û i)
   calc
    |a i| * |x 0| ≤ M*(1/(2*M)):=Ă d h (ê _) k.le
    _=1/2:=by field_simp[k.ne']
 have w:ð f=Ë (1/M):=by
  unfold ð
  rw[H,ℙ _ (λ _=>by positivity),Fin.prod_univ_one]
  congr 1;field_simp[k.ne']
 have u:ŝ n 1=Ë (Ã n):=by
  unfold ŝ;rw[Nat.div_one,Nat.mod_one];simp
 have o:ð f ≤ ŝ n 1:=by
  rw[w,u]
  apply ŋ
  have b:0<Ã n:=ä.mpr (ø.mpr c)
  rw[Ŝ k]
  linarith [(Ŝ b).mp y]
 refine ⟨o,⟨λ m=>?_,ὖ ĩ c f⟩⟩
 rw[w,u] at m
 have A:M=1/Ã n:=by
  have b:0<Ã n:=ä.mpr (ø.mpr c)
  have t:1/M=Ã n:=(Â2 (by positivity) b.le).mp m
  field_simp[k.ne',b.ne'] at t ⊢
  linarith
 have C:∀ i:Fin n,|a i|=1/Ã n:=by
  have v:∀ i:Fin n,(a i)^2 ≤ 1/(n:ℝ):=λ i=>by
   have d:|a i| ≤ 1/Ã n:=A ▸ ὶ (λ j=>|a j|) (Û i)
   rw[←ü (a i)]
   calc
    |a i|^2 ≤ (1/Ã n)^2:=ᾰ (by linarith [ê (a i)]) d
    _=1/(n:ℝ):=by rw[Ś,İ,ò (ļ n)]
  have K:∀ i:Fin n,(a i)^2=1/(n:ℝ):=by
   intro i
   by_contra g
   have p:(a i)^2<1/(n:ℝ):=ē (v i) g
   have J:∑ j:Fin n,(a j)^2<∑ _j:Fin n,(1/(n:ℝ)) :=
    𝖍 (λ j _=>v j) ⟨i,Û i,p⟩
   have e:(n:ℝ)≠0:=Λ.mpr (by omega)
   simp[ψ,e] at J
   linarith
  intro i
  have b :=ä.mpr (ø.mpr c)
  have:|a i|^2=(1/Ã n)^2:=by
   rw[ü,K i,Ś,İ,ò (ļ n)]
  nlinarith [ê (a i)]
 refine ⟨λ _=>0,λ i=>if 0 ≤ a i then 1 else -1,λ i=>by dsimp only;split_ifs <;> simp,
  λ j=>Ž (by
   rw[Ã3 j,Ἇ];simp),
  by
    simp[Nat.div_one,Nat.mod_one,ὲ,ί,
    Ἇ],?_⟩
 have s:f.toLinearMap (õ 0 1) =
   (1/Ã n) • (Î 2 (λ i=>if 0 ≤ a i then (1:ℝ) else -1):E n):=by
  ext i
  change a i=(1/Ã n)*(if 0 ≤ a i then (1:ℝ) else -1)
  have d:=C i
  by_cases h:0 ≤ a i
  ·rw[ğ h,ç,←d,ą h]
  ·rw[Đ h,←d,ϫ (𝖁 h)];ring
 have b :=ä.mpr (ø.mpr c)
 apply Ŕ
 ·rintro _ ⟨x,rfl⟩
  have I:x=x 0 • õ 0 (1:ℝ):=by
   conv_lhs=>rw[𝒾 x,Fin.sum_univ_one]
  rw[I,Ϫ,s,Ķ]
  refine Ῡ _ _ (𝓔 ?_)
  exact ⟨0,by ext i;simp⟩
 ·rw[𝖄]
  rintro _ ⟨j,rfl⟩
  rw[Ã3 j]
  refine ⟨Ã n • õ 0 (1:ℝ),?_⟩
  rw[Ϫ,s,Ķ,ħ b.ne',Ű]
  ext i;simp
lemma Ð7 {k:ℕ} (n:1 ≤ k) (f:E k →ₗᵢ[ℝ] E k) :
  ð f ≤ ŝ k k ∧
  (ð f=ŝ k k↔Ἷ k f.toLinearMap.range):=by
 have a:Function.Bijective f :=
  (ϩ.injective_iff_surjective.mp f.injective) |> λ h=>⟨f.injective,h⟩
 let U:E k ≃ₗᵢ[ℝ] E k:=Ë7 f a.2
 have l:(𝕶:E k →ₗᵢ[ℝ] E k).comp U.toLinearIsometry=f:=by
  apply LinearIsometry.ext;intro x;rfl
 have m:ð f=1:=by
  have:ð f=ð (𝕶:E k →ₗᵢ[ℝ] E k):=by
   rw[←l,𝕂]
  rw[this];unfold ð
  have d:(𝕶:E k →ₗᵢ[ℝ] E k) ⁻¹' cube k={x:E k | ∀ j:Fin k,|x j| ≤ 1/2}:=rfl
  rw[d,ℙ _ (λ _=>by norm_num)]
  simp
 have c:ŝ k k=1:=by
  unfold ŝ;rw[À8 (by omega),Nat.mod_self];simp
 have e :=ϩ.range_eq_top.mpr a.2
 have b:Ἷ k f.toLinearMap.range:=by
  rw[e]
  refine ⟨id,λ _=>1,λ _=>Ž rfl,
   λ j=>Ž (by
    rw[Ἇ,À8 (by omega)]
    simp[Õ9]),
   by
    rw[Nat.mod_self,À8 (by omega),ὲ,ί]
    simp[Ἇ,Õ9],?_⟩
  symm;rw[eq_top_iff];intro x _
  have g:x=∑ j:Fin k,x j • (Î 2 (λ i:Fin k=>if i=j then (1:ℝ) else 0):E k):=by
   ext i
   rw[ℋ];simp[υ]
  rw[g]
  exact 𝖃 _ λ j _=>Ῡ _ _ (𝓔 ⟨j,rfl⟩)
 rw[m,c]
 exact ⟨ĩ,⟨λ _=>b,λ _=>rfl⟩⟩
def ϟ {k:ℕ} {M:Ù (Fin k) (Fin k) ℝ} (a:M.PosDef) :
  Ù (Fin k) (Fin k) ℝ :=
 let U:Ù (Fin k) (Fin k) ℝ:=a.1.eigenvectorUnitary
 U*ŷ (λ i=>(Ã (a.1.eigenvalues i))⁻¹)*Uᵀ
lemma Ï4 {k:ℕ} {M:Ù (Fin k) (Fin k) ℝ} (a:M.PosDef) :
  (ϟ a)ᵀ=ϟ a:=by
 unfold ϟ
 simp[Ἵ]
lemma Ë0 {k:ℕ} {M:Ù (Fin k) (Fin k) ℝ} (b:M.PosDef) :
  ϟ b*M*ϟ b=1:=by
 let U:Ù (Fin k) (Fin k) ℝ:=b.1.eigenvectorUnitary
 let a:Ù (Fin k) (Fin k) ℝ:=ŷ (λ i=>(Ã (b.1.eigenvalues i))⁻¹)
 let c:Ù (Fin k) (Fin k) ℝ:=ŷ b.1.eigenvalues
 have e:Uᵀ*U=1:=by
  have:=Unitary.coe_star_mul_self b.1.eigenvectorUnitary
  simpa[U,ὦ,Ὕ] using this
 have d:U*Uᵀ=1:=by
  have:=Unitary.coe_mul_star_self b.1.eigenvectorUnitary
  simpa[U,ὦ,Ὕ] using this
 have l:M=U*c*Uᵀ:=by
  have h:=b.1.spectral_theorem
  simpa[U,c,Unitary.conjStarAlgAut_apply,ὦ,
   Ὕ,𝓵] using h
 change (U*a*Uᵀ)*M*(U*a*Uᵀ)=1
 rw[l]
 have j :
   (U*a*Uᵀ)*(U*c*Uᵀ)*(U*a*Uᵀ)=U*(a*c*a)*Uᵀ:=by
  simp only[Ἵ]
  have g:∀ X:Ù (Fin k) (Fin k) ℝ,Uᵀ*(U*X)=X:=λ X=>by
   rw[←Ἵ,e,𝖜]
  rw[g,g]
 rw[j]
 have m:a*c*a=1:=by
  simp only[a,c,Ð9]
  rw[←Ô2];congr 1;ext i
  have f:=b.eigenvalues_pos i
  have hs:=(ä.mpr f).ne'
  have n:=ò f.le
  field_simp[hs];linarith
 rw[m,𝓱,d]
lemma Ð0 {k:ℕ} {M:Ù (Fin k) (Fin k) ℝ} (a:M.PosDef) :
  (ϟ a).det=(Ã M.det)⁻¹:=by
 let U:Ù (Fin k) (Fin k) ℝ:=a.1.eigenvectorUnitary
 have b:U*Uᵀ=1:=by
  have:=Unitary.coe_mul_star_self a.1.eigenvectorUnitary
  simpa[U,ὦ,Ὕ] using this
 have c:U.det*Uᵀ.det=1:=by rw[←ᾖ,b,ℛ]
 unfold ϟ
 rw[ᾖ,ᾖ,Ù.det_diagonal]
 have:U.det*(∏ i,(Ã (a.1.eigenvalues i))⁻¹)*Uᵀ.det =
   (U.det*Uᵀ.det)*∏ i,(Ã (a.1.eigenvalues i))⁻¹:=by ring
 rw[this,c,þ,Ò.prod_inv_distrib,
  ←Ò4 _ (λ i _=>(a.eigenvalues_pos i).le)]
 congr 2
 simpa using a.1.det_eq_prod_eigenvalues.symm
lemma ⅈ {m k:ℕ} (a:Fin m→ E k)
  (M:Ù (Fin k) (Fin k) ℝ)
  (B:∀ j l,M j l=∑ i:Fin m,a i j*a i l)
  (d:M.PosDef) :
  ∃ f:E k →ₗᵢ[ℝ] E m,
   (∀ i,Â f i=Î 2 (ϟ d *ᵥ (a i:Fin k→ℝ))) ∧
   ð f=Ë (Ã M.det) *
    É {x:E k | ∀ i:Fin m,|⟪a i,x⟫| ≤ (1/2:ℝ)}:=by
 let S:=ϟ d
 have o :=Ï4 d
 have z :=Ë0 d
 have h :=Ð0 d
 have F:0< S.det:=by rw[h];exact ď.mpr (ä.mpr d.det_pos)
 let T:E k →ₗ[ℝ] E k :=
  {toFun:=λ x=>Î 2 (S *ᵥ (x:Fin k→ℝ))
   map_add':=λ x y=>by ext j;simp[𝖌]
   map_smul':=λ c x=>by ext j;simp[𝖆] }
 let A:E k →ₗ[ℝ] E m :=
  {toFun:=λ x=>Î 2 (λ i=>⟪a i,x⟫)
   map_add':=λ x y=>by ext i;simp[ύ]
   map_smul':=λ c x=>by ext i;simp[Ē] }
 let e :=A.comp T
 have w:∀ x y:E k,⟪e x,e y⟫=⟪x,y⟫:=by
  intro x y
  simp only[e,ϩ.comp_apply,A,T,ᾅ,ᾣ,
   ŏ,Ō,Ů]
  have C:∀ u v:E k,
    ∑ i:Fin m,⟪a i,u⟫*⟪a i,v⟫=(u:Fin k→ℝ) ⬝ᵥ (M *ᵥ (v:Fin k→ℝ)):=by
   intro u v
   simp only[ŏ,Ō,Ů,ť,ἁ,B]
   calc
    ∑ i:Fin m,(∑ j:Fin k,u j*a i j)*(∑ l:Fin k,v l*a i l)
     = ∑ i:Fin m,∑ j:Fin k,∑ l:Fin k,u j*(a i j*a i l)*v l:=by
      refine Ê rfl λ i _=>?_
      rw[ĳ];refine Ê rfl λ j _=>?_
      rw[è];refine Ê rfl λ l _=>by ring
    _=∑ j:Fin k,u j*∑ l:Fin k,(∑ i:Fin m,a i j*a i l)*v l:=by
      rw[Κ];refine Ê rfl λ j _=>?_
      rw[Κ,è];refine Ê rfl λ l _=>?_
      rw[ĳ,è];refine Ê rfl λ i _=>by ring
  have p:=C (Î 2 (S *ᵥ (y:Fin k→ℝ))) (Î 2 (S *ᵥ (x:Fin k→ℝ)))
  have D:(S *ᵥ (y:Fin k→ℝ)) ⬝ᵥ (M *ᵥ (S *ᵥ (x:Fin k→ℝ)))=(y:Fin k→ℝ) ⬝ᵥ (x:Fin k→ℝ):=by
   rw[𝓀,Ó7,o,←𝓀,
    𝕼,z,ᾁ]
  have t:(y:Fin k→ℝ) ⬝ᵥ (x:Fin k→ℝ)=∑ j:Fin k,y j*x j:=rfl
  have q:∑ i:Fin m,⟪a i,Î 2 (S *ᵥ (y:Fin k→ℝ))⟫ *
    ⟪a i,Î 2 (S *ᵥ (x:Fin k→ℝ))⟫=∑ j:Fin k,y j*x j:=by
   rw[p,D,t]
  simpa only[ŏ,Ō,Ů] using q
 let f :=e.isometryOfInner w
 refine ⟨f,λ i=>?_,?_⟩
 ·ext j
  change ⟪a i,Î 2 (S *ᵥ (õ j (1:ℝ):Fin k→ℝ))⟫ =
   (S *ᵥ (a i:Fin k→ℝ)) j
  simp only[ŏ,Ō,Ů,ἁ,ť]
  have g:∀ l:Fin k,(∑ r:Fin k,S l r*(õ j (1:ℝ):Fin k→ℝ) r)=S l j:=by
   intro l;simp[õ,Ὧ]
  simp_rw[g]
  refine Ê rfl λ l _=>?_
  have:S l j=S j l:=ῂ (ῂ o j) l
  rw[this]
 ·unfold ð
  have s:f ⁻¹' cube m=T ⁻¹' {x:E k | ∀ i:Fin m,|⟪a i,x⟫| ≤ (1/2:ℝ)}:=by
   ext x;rfl
  rw[s]
  have n:ᾳ T=S.det:=by
   let b:=(𝕞 (Fin k) ℝ).toBasis
   rw[←Ò2 b]
   congr 1;ext j l
   simp[Ñ0,b,T,õ]
  have G:ᾳ T≠0:=by rw[n];exact F.ne'
  rw[Ĉ.addHaar_preimage_linearMap É G]
  congr 1
  rw[n,h,𝔻,à (ä.mpr d.det_pos)]
def ű (n k:ℕ):Set (Fin n→ Fin k→ℝ) :=
 {A | (č A)ᵀ*č A=1}
lemma Ï8 (n k:ℕ):𝔾 (ű n k):=by
 have d:Ὃ (ű n k):=by
  have m:Ó (λ A:Fin n→ Fin k→ℝ =>
    λ j l:Fin k=>∑ i:Fin n,A i j*A i l):=by
   fun_prop
  have c:ű n k={A:Fin n→ Fin k→ℝ |
    (λ j l:Fin k=>∑ i:Fin n,A i j*A i l)=λ j l=>if j=l then 1 else 0}:=by
   ext A;simp only[ű,ŉ]
   constructor
   ·intro h;ext j l
    have:=ῂ (ῂ h j) l
    simpa[Ŷ,ℐ] using this
   ·intro h;ext j l
    have:=ῂ (ῂ h j) l
    simpa[Ŷ,ℐ] using this
  rw[c]
  exact isClosed_eq m Ö
 have b:𝔧 (ű n k):=by
  rw[Ὲ 0]
  refine ⟨1,λ A g=>?_⟩
  rw[ἒ,Ἒ,𝕺 Ź]
  intro i
  rw[𝕺 Ź]
  intro j
  have e:((č A)ᵀ*č A) j j=1:=by rw[g];simp
  simp only[Ŷ,Ó0,Ŏ] at e
  have a :=
   Ἧ (f:=λ r=>A r j*A r j) (λ r _=>mul_self_nonneg _) (Û i)
  rw[e,←sq] at a
  have:|A i j| ≤ 1:=by rw[←ü] at a;nlinarith [ê (A i j)]
  simpa[ã] using this
 exact 𝔛 d b
def ὸ {n k:ℕ} (A:Fin n→ Fin k→ℝ) (a:A∈ű n k) :
  E k →ₗᵢ[ℝ] E n:=by
 let M :=č A
 let L:E k →ₗ[ℝ] E n :=
  {toFun:=λ x=>Î 2 (M *ᵥ (x:Fin k→ℝ))
   map_add':=λ x y=>by ext i;simp[𝖌]
   map_smul':=λ c x=>by ext i;simp[𝖆] }
 refine L.isometryOfInner λ x y=>?_
 simp only[L,ᾅ,ᾣ,ŏ,Ō,Ů]
 change (M *ᵥ (y:Fin k→ℝ)) ⬝ᵥ (M *ᵥ (x:Fin k→ℝ))=(y:Fin k→ℝ) ⬝ᵥ (x:Fin k→ℝ)
 rw[𝓀,Ó7,show Mᵀ*M=1 from a,Ù.vecMul_one]
def ϸ {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n):Fin n→ Fin k→ℝ :=
 λ i j=>f (õ j 1) i
lemma Ὴ {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) :
  ϸ f∈ű n k:=by
 ext j l
 simp only[Ŷ,Ó0,ϸ,Ŏ,
  ℐ]
 have h:=𝒽 f (õ j (1:ℝ)) (õ l (1:ℝ))
 simp only[ŗ,ϔ,õ,Ὧ,
  þ,starRingEnd_apply,star_trivial] at h
 exact h
lemma È0 {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) :
  ὸ (ϸ f) (Ὴ f)=f:=by
 apply LinearIsometry.ext;intro x;ext i
 change ((č (ϸ f)) *ᵥ (x:Fin k→ℝ)) i=f x i
 rw[←ŗ f i x,ŏ]
 simp only[ἁ,ť,Ŏ,ϸ,Â,
  PiLp.toLp_apply,Ō,Ů]
 refine Ê rfl λ j _=>ú _ _
lemma ὥ {k:ℕ} (a:E k) (i:a≠0) (c:ℝ) :
  É {x:E k | ⟪a,x⟫=c}=0:=by
 let S :=ϩ.ker (ϖ ℝ a).toLinearMap
 have e:S≠⊤:=by
  intro j
  have l:a∈S:=j ▸ Submodule.mem_top
  have b:⟪a,a⟫=0:=l
  rw[Ĺ] at b
  exact i (ᾔ.mp (Ἲ.mp b))
 have b :=Ĉ.addHaar_submodule É S e
 let d:E k:=(c / ‖a‖^2) • a
 have m:{x:E k | ⟪a,x⟫=c}=(λ x=>-d+x) ⁻¹' (S:Set (E k)):=by
  ext x
  change ⟪a,x⟫=c↔⟪a,-d+x⟫=0
  have f :=(Ŀ (Ĕ.mpr i)).ne'
  have g:⟪a,d⟫=c:=by
   dsimp only[d];rw[Ē,Ĺ];field_simp[f]
  rw[ύ,Ä8,g]
  constructor <;> intro h <;> linarith
 rw[m,measure_preimage_add,b]
lemma É0 (n k:ℕ) :
  ContinuousOn (λ A:Fin n→ Fin k→ℝ =>
   (É {x:E k | ∀ i:Fin n,|(č A *ᵥ (x:Fin k→ℝ)) i| ≤ (1/2:ℝ)}).toReal)
   (ű n k):=by
 rw[Metric.continuousOn_iff]
 intro A z ε I
 by_contra c
 push Not at c
 have H:∀ m:ℕ,∃ B∈ű n k,dist B A<(1:ℝ)/(m+1) ∧
   ε ≤ dist ((É {x:E k | ∀ i:Fin n,|(č B *ᵥ (x:Fin k→ℝ)) i| ≤ 1/2}).toReal)
       ((É {x:E k | ∀ i:Fin n,|(č A *ᵥ (x:Fin k→ℝ)) i| ≤ 1/2}).toReal):=by
  intro m;exact c (1/(m+1)) (by positivity)
 choose B hB_mem hB_dist hB_far using H
 have S:ñ B atTop (𝓝 A):=by
  rw[ῢ]
  intro δ L
  obtain ⟨M,p⟩:=𝕜 L
  exact ⟨M,λ m b=>ġ (hB_dist m)
   (ĸ (Ĩ (by positivity) (by exact_mod_cast 𝔠 b 1)) p.le)⟩
 let a:(Fin n→ Fin k→ℝ)→ Set (E k):=λ M =>
  {x:E k | ∀ i:Fin n,|(č M *ᵥ (x:Fin k→ℝ)) i| ≤ (1/2:ℝ)}
 let R:ℝ:=Ã n/2
 let o :=έ (0:E k) R
 have U:∀ M∈ű n k,a M⊆o:=λ M p=>by
  have h:=𝔒 (ὸ M p)
  simpa[a,o,R,ὸ,cube] using h
 have y:∀ M:Fin n→ Fin k→ℝ,Œ (a M):=λ M=>by
  have:a M=⋂ i:Fin n,{x:E k | |(č M *ᵥ (x:Fin k→ℝ)) i| ≤ 1/2}:=by
   ext x;simp[a]
  rw[this]
  refine Œ.iInter λ i=>(ϣ ?_ Ö).measurableSet
  have O:Ó (λ x:E k=>∑ j:Fin k,M i j*x j):=by
   refine ς _ λ j _=>Ö.mul (ἓ j).continuous
  simpa[ἁ,ť] using O.abs
 have w:∀ M∈ű n k,
   (É (a M)).toReal=∫ x:E k,(a M).indicator (λ _=>(1:ℝ)) x:=by
  intro M p
  rw[Ϲ (y M),𝕖,ó,ç,ὺ]
 let g :=⋃ i:Fin n,{x:E k | |(č A *ᵥ (x:Fin k→ℝ)) i|=1/2}
 have K:É g=0:=by
  refine 𝖒 λ i=>?_
  let f:E k:=Î 2 (λ j=>A i j)
  have v:∀ x:E k,(č A *ᵥ (x:Fin k→ℝ)) i=⟪f,x⟫:=λ x=>by
   simp[ἁ,ť,ŏ,f,Ō,ú]
  by_cases s:f=0
  ·have D:{x:E k | |(č A *ᵥ (x:Fin k→ℝ)) i|=1/2}=∅:=by
    ext x;simp[v,s]
   rw[D,ᾗ]
  ·have P:{x:E k | |(č A *ᵥ (x:Fin k→ℝ)) i|=1/2} =
     {x:E k | ⟪f,x⟫=1/2}∪{x:E k | ⟪f,x⟫=-(1/2)}:=by
    ext x;simp only[ŉ,𝖋,v]
    exact abs_eq (by norm_num:(0:ℝ) ≤ 1/2)
   rw[P]
   exact 𝖗 (ὥ f s (1/2))
    (ὥ f s (-(1/2)))
 have G:∀ᵐ x ∂(É:Ĉ (E k)),
   ñ (λ m=>(a (B m)).indicator (λ _=>(1:ℝ)) x) atTop
    (𝓝 ((a A).indicator (λ _=>(1:ℝ)) x)):=by
  have F:∀ᵐ x ∂(É:Ĉ (E k)),x ∉ g:=by
   rw[ae_iff];simpa using K
  filter_upwards [F] with x l
  have u:∀ i:Fin n,ñ (λ m=>|(č (B m) *ᵥ (x:Fin k→ℝ)) i|) atTop
    (𝓝 |(č A *ᵥ (x:Fin k→ℝ)) i|):=λ i=>by
   have T:Ó (λ M:Fin n→ Fin k→ℝ=>|(č M *ᵥ (x:Fin k→ℝ)) i|):=by
    have:(λ M:Fin n→ Fin k→ℝ=>|(č M *ᵥ (x:Fin k→ℝ)) i|) =
      λ M=>|∑ j:Fin k,M i j*x j|:=by ext M;simp[ἁ,ť]
    rw[this];fun_prop
   exact (T.tendsto A).comp S
  by_cases q:x∈a A
  ·have N:∀ i:Fin n,|(č A *ᵥ (x:Fin k→ℝ)) i| < 1/2:=λ i=>by
    refine ē (q i) ?_
    intro t;exact l (𝕐.mpr ⟨i,t⟩)
   have e:∀ᶠ m in atTop,x∈a (B m):=by
    have C:∀ i:Fin n,∀ᶠ m in atTop,|(č (B m) *ᵥ (x:Fin k→ℝ)) i| ≤ 1/2:=λ i =>
     ((u i).eventually (ὑ (N i))).mono λ _ h=>h.le
    exact Filter.eventually_all.mpr C
   rw[Ŋ q]
   exact ἵ.congr' (e.mono λ m b=>(Ŋ b _).symm)
  ·have d:∃ i:Fin n,(1/2:ℝ) < |(č A *ᵥ (x:Fin k→ℝ)) i|:=by
    simpa[a] using q
   obtain ⟨i,V⟩:=d
   have e:∀ᶠ m in atTop,x ∉ a (B m):=by
    exact ((u i).eventually (Ὅ V)).mono λ m b r=>đ.mpr (r i) b
   rw[ŧ q]
   exact ἵ.congr' (e.mono λ m b=>(ŧ b _).symm)
 have W:Ø (o.indicator (λ _=>(1:ℝ))) (É:Ĉ (E k)) :=
  (ℍ (hs:=ΐ.ne)).integrable_indicator
   Ñ8.measurableSet
 have J:ñ (λ m=>(É (a (B m))).toReal) atTop (𝓝 ((É (a A)).toReal)):=by
  simp_rw[λ m=>w (B m) (hB_mem m),w A z]
  refine Â5 (o.indicator (λ _=>(1:ℝ)))
   (λ m=>(ῆ.indicator (y (B m))).aestronglyMeasurable)
   W (λ m=>Ú λ x=>?_) G
  rw[ã]
  by_cases l:x∈a (B m)
  ·rw[Ŋ l,Ŋ (U (B m) (hB_mem m) l),𝔯]
  ·rw[ŧ l,ῳ]
   exact Õ3 (λ _ _=>Ź) x
 obtain ⟨m,b⟩:=ῢ.mp J ε I
 exact đ.mpr (hB_far m) (b m ĩ)
lemma ῒ {n k:ℕ} (o:1 ≤ k) (b:k ≤ n) :
  ∃ f_max:E k →ₗᵢ[ℝ] E n,∀ f:E k →ₗᵢ[ℝ] E n,ð f ≤ ð f_max:=by
 obtain ⟨g,_,_⟩:=𝔑 o b
 have a:(ű n k).Nonempty:=⟨ϸ g,Ὴ g⟩
 obtain ⟨d,e,l⟩ :=
  (Ï8 n k).exists_isMaxOn a (É0 n k)
 let c:=ὸ d e
 refine ⟨c,λ f=>?_⟩
 rw[←ū f,←ū c]
 apply ŋ
 have h:∀ (A:Fin n→ Fin k→ℝ) (hA:A∈ű n k),
   Þ (ὸ A hA) =
    (É {x:E k | ∀ i:Fin n,|(č A *ᵥ (x:Fin k→ℝ)) i| ≤ 1/2}).toReal :=
  λ _ _=>rfl
 have m:Þ f =
   (É {x:E k | ∀ i:Fin n,|(č (ϸ f) *ᵥ (x:Fin k→ℝ)) i| ≤ 1/2}).toReal:=by
  rw[←h (ϸ f) (Ὴ f),È0]
 have j :=
  h d e
 rw[m,j]
 exact l (Ὴ f)
def ß {k:ℕ} (v:E k):Ù (Fin k) (Fin k) ℝ :=
 č λ j l=>v j*v l
lemma Ῐ {k:ℕ} (v:E k):(ß v).IsHermitian:=by
 ext j l;simp[ß,ú]
lemma Ἅ {k:ℕ} (v x:E k) :
  (x:Fin k→ℝ) ⬝ᵥ (ß v *ᵥ (x:Fin k→ℝ))=⟪v,x⟫^2:=by
 simp only[ť,ἁ,ß,Ŏ,ŏ,
  Ō,Ů,sq]
 calc
  ∑ j:Fin k,x j*∑ l:Fin k,(v j*v l)*x l
   = ∑ j:Fin k,∑ l:Fin k,(x j*v j)*(x l*v l):=by
    refine Ê rfl λ j _=>?_
    rw[è];refine Ê rfl λ l _=>by ring
  _=(∑ j:Fin k,x j*v j)*(∑ l:Fin k,x l*v l):=by
    rw[ĳ];refine Ê rfl λ j _=>(è _ _ _).symm
lemma 𝕩 {k:ℕ} (v:E k) (M:Ù (Fin k) (Fin k) ℝ) :
  (ß v*M).trace=(v:Fin k→ℝ) ⬝ᵥ (M *ᵥ (v:Fin k→ℝ)):=by
 simp only[𝓸,𝓽,Ŷ,ß,Ŏ,
  ť,ἁ]
 rw[Κ]
 refine Ê rfl λ l _=>?_
 rw[è]
 refine Ê rfl λ j _=>by ring
lemma Ë3 {k:ℕ} (u v:E k) :
  (ß u*ß v).trace=⟪u,v⟫^2:=by
 rw[𝕩,Ἅ,Ċ]
def í {m k:ℕ} (a:Fin m→ℝ) (u:Fin m→ E k) (w:Fin m→ℝ) :
  Ù (Fin k) (Fin k) ℝ :=
 ∑ i:Fin m,(a i*w i) • ß (u i)
def Ĥ {m k:ℕ} (a:Fin m→ℝ) (u:Fin m→ E k):Prop :=
 (∀ i,0< a i)∧(∀ i,‖u i‖=1)∧í a u (λ _=>1)=1
lemma Î3 {m k:ℕ} (a:Fin m→ℝ) (u:Fin m→ E k) (w:Fin m→ℝ) :
  (í a u w).IsHermitian:=by
 unfold í
 ext j l
 simp only[Ò0,star_trivial,ϊ,Ι,
  ó,ß,Ŏ]
 refine Ê rfl λ i _=>by ring
lemma 𝔞 {m k:ℕ} (a:Fin m→ℝ) (u:Fin m→ E k) (w:Fin m→ℝ)
  (x:E k) :
  (x:Fin k→ℝ) ⬝ᵥ (í a u w *ᵥ (x:Fin k→ℝ)) =
   ∑ i:Fin m,a i*w i*⟪u i,x⟫^2:=by
 unfold í
 simp only[Ù.sum_mulVec,𝓡,dotProduct_sum,𝓴,ó]
 refine Ê rfl λ i _=>?_
 rw[Ἅ]
lemma Ĥ.sum_sq_inner {m k:ℕ} {a:Fin m→ℝ} {u:Fin m→ E k}
  (b:Ĥ a u) (x:E k) :
  ∑ i:Fin m,a i*⟪u i,x⟫^2=‖x‖^2:=by
 have h:=𝔞 a u (λ _=>1) x
 rw[b.2.2,ᾁ] at h
 have c:(x:Fin k→ℝ) ⬝ᵥ (x:Fin k→ℝ)=‖x‖^2:=by
  rw[ĕ];simp[ť,sq]
 rw[c] at h
 simpa using h.symm
lemma Ĥ.sum_weights {m k:ℕ} {a:Fin m→ℝ} {u:Fin m→ E k}
  (c:Ĥ a u) :
  ∑ i:Fin m,a i=(k:ℝ):=by
 have b:(í a u (λ _=>1)).trace=(1:Ù (Fin k) (Fin k) ℝ).trace:=by
  rw[c.2.2]
 simp only[Ù.trace_one,Θ] at b
 rw[←b]
 unfold í
 rw[ℏ]
 refine Ê rfl λ i _=>?_
 rw[ℇ,ó,ç]
 have d:(ß (u i)).trace=‖u i‖^2:=by
  rw[ĕ];simp[𝓸,𝓽,ß,sq]
 rw[d,c.2.1 i,İ,ç]
lemma Ĥ.frameMat_posDef {m k:ℕ} {a:Fin m→ℝ} {u:Fin m→ E k}
  (e:Ĥ a u) {w:Fin m→ℝ} (p:∀ i,0< w i) :
  (í a u w).PosDef:=by
 rw[Έ]
 refine ⟨Î3 a u w,λ x r=>?_⟩
 let b:E k:=Î 2 x
 have f:b≠0:=λ h=>r (by ext j;exact ī (λ v:E k=>v j) h)
 have g :=Ŀ (Ĕ.mpr f)
 have o:star x ⬝ᵥ (í a u w *ᵥ x)=∑ i:Fin m,a i*w i*⟪u i,b⟫^2:=by
  simpa[b] using 𝔞 a u w b
 rw[o]
 by_cases d:(Ç:Ò (Fin m)).Nonempty
 ·let c:ℝ:=Ç.inf' d w
  have n:0< c:=(Ô9 d).mpr λ i _=>p i
  calc
   0< c*‖b‖^2:=Ý n g
   _=c*∑ i:Fin m,a i*⟪u i,b⟫^2:=by rw[e.sum_sq_inner]
   _=∑ i:Fin m,a i*c*⟪u i,b⟫^2:=by
     rw[è];refine Ê rfl λ i _=>by ring
   _ ≤ ∑ i:Fin m,a i*w i*⟪u i,b⟫^2:=by
     refine ċ λ i _=>?_
     have l:c ≤ w i:=Ϧ w (Û i)
     have s:0 ≤ a i*⟪u i,b⟫^2:=Ð (e.1 i).le (Í _)
     nlinarith
 ·rw[𝕆] at d
  have q:=e.sum_sq_inner b
  rw[d,Ò.sum_empty] at q
  linarith
lemma ņ {f:ℝ→ℝ} {a b x:ℝ} (h:Õ f a x) (c:a=b) :
  Õ f b x:=c ▸ h
lemma Ņ {f g:ℝ→ℝ} {a x:ℝ} (h:Õ f a x) (b:f=g) :
  Õ g a x:=b ▸ h
lemma 𝒶 {k:ℕ} {α:Type*} [TopologicalSpace α]
  {M:α→Ù (Fin k) (Fin k) ℝ} (b:∀ i j,Ó λ t=>M t i j) :
  Ó λ t=>(M t).det:=by
 have a:(λ t=>(M t).det) =
   λ t=>∑ σ:Ϗ (Fin k),(Ϗ.sign σ:ℝ)*∏ j:Fin k,M t (σ j) j:=by
  ext t;simp[Ù.det_apply,Units.smul_def,zsmul_eq_mul]
 rw[a]
 exact ς _ λ σ _ =>
  Ö.mul (𝒸 _ λ j _=>b (σ j) j)
lemma Î0 {k:ℕ} (M:ℝ→Ù (Fin k) (Fin k) ℝ)
  (B:Ù (Fin k) (Fin k) ℝ) (c:ℝ)
  (e:M c=1) (h:∀ i j,Õ (λ t=>M t i j) (B i j) c) :
  Õ (λ t=>(M t).det) B.trace c:=by
 have w:(λ t=>(M t).det) =
   λ t=>∑ σ:Ϗ (Fin k),(Ϗ.sign σ:ℝ)*∏ j:Fin k,M t (σ j) j:=by
  ext t;simp[Ù.det_apply,Units.smul_def,zsmul_eq_mul]
 rw[w]
 have x:∀ σ:Ϗ (Fin k),
   Õ (λ t=>(Ϗ.sign σ:ℝ)*∏ j:Fin k,M t (σ j) j)
    (if σ=1 then B.trace else 0) c:=by
  intro σ
  have v:=Õ.finsetProd (u:=Ç)
   (f:=λ j t=>M t (σ j) j) (f':=λ j=>B (σ j) j) (λ j _=>h (σ j) j)
  have q:Õ (λ t=>(Ϗ.sign σ:ℝ)*∏ j:Fin k,M t (σ j) j)
    ((Ϗ.sign σ:ℝ)*∑ j:Fin k,(∏ r∈Ç.erase j,M c (σ r) r)*B (σ j) j) c :=
   Ņ (ņ (v.const_mul (Ϗ.sign σ:ℝ))
    (by simp[ó])) (by ext t;simp[Ò.prod_apply])
  refine ņ q ?_
  by_cases l:σ=1
  ·subst l
   simp only[↓ė,Ϗ.sign_one,Units.val_one,ἅ,þ,
    Ϗ.coe_one,𝓈,𝓸,𝓽]
   refine Ê rfl λ j _=>?_
   have p:∀ r∈Ç.erase j,M c r r=1:=λ r _=>by rw[e];simp
   rw[Ò.prod_eq_one p,þ]
  ·simp only[Đ l]
   refine mul_eq_zero_of_right _ (ϥ λ j _=>?_)
   have n:∃ r:Fin k,r≠j∧σ r≠r:=by
    by_cases b:σ j=j
    ·obtain ⟨r,o⟩:∃ r,σ r≠r:=by
      by_contra a;push Not at a;exact l (Equiv.ext a)
     exact ⟨r,λ d=>o (d ▸ b),o⟩
    ·refine ⟨σ j,b,λ d=>b (σ.injective d)⟩
   obtain ⟨r,g,m⟩:=n
   refine mul_eq_zero_of_left (Ê1 (Η.mpr ⟨g,Û r⟩) ?_) _
   rw[e,Ù.one_apply_ne m]
 have s:=Õ.sum (u:=Ç) (λ σ _=>x σ)
 refine Ņ (ņ s (by simp)) (by ext t;simp[𝔇])
lemma Ë5 {k:ℕ} (A:ℝ→Ù (Fin k) (Fin k) ℝ)
  (b:Ù (Fin k) (Fin k) ℝ) (a:ℝ)
  (h:(A a).PosDef) (d:∀ i j,Õ (λ t=>A t i j) (b i j) a) :
  Õ (λ t=>Æ (A t).det) ((A a)⁻¹*b).trace a:=by
 let M:ℝ→Ù (Fin k) (Fin k) ℝ:=λ t=>(A a)⁻¹*A t
 have c :=h.det_pos.ne'
 have g :=Ù.nonsing_inv_mul (A a) (𝖘.mpr c)
 have f:∀ i j,Õ (λ t=>M t i j) (((A a)⁻¹*b) i j) a:=λ i j=>by
  have e:(λ t=>M t i j)=λ t=>∑ r:Fin k,(A a)⁻¹ i r*A t r j:=by
   ext t;simp[M,Ŷ]
  rw[e]
  have n:=Õ.sum (u:=Ç) λ r _=>(d r j).const_mul ((A a)⁻¹ i r)
  exact Ņ (ņ n (by simp[Ŷ]))
   (by ext t;simp[𝔇])
 have p:=Î0 M ((A a)⁻¹*b) a g f
 have o:Õ (λ t=>(A t).det) ((A a).det*((A a)⁻¹*b).trace) a:=by
  have l:(λ t=>(A t).det)=λ t=>(A a).det*(M t).det:=by
   ext t
   have m:A t=A a*M t:=by
    dsimp only[M]
    rw[←Ἵ,Ó1 (A a) (𝖘.mpr c),𝖜]
   conv_lhs=>rw[m]
   rw[ᾖ]
  rw[l]
  exact p.const_mul (A a).det
 exact ņ (o.log c) (by field_simp[c])
lemma Ê7 {m k:ℕ} (X:Ù (Fin k) (Fin k) ℝ) (d:X.PosDef)
  (a:Fin m→ℝ) (y:∀ i,0 ≤ a i) (u:Fin m→ E k) (s:Ò (Fin m)) :
  let S:=∑ i∈s,a i • ß (u i)
  (S*(1-X)).trace ≤ (S*(X⁻¹ - 1)).trace:=by
 intro S
 have t:(S*(X⁻¹ - 1)).trace-(S*(1-X)).trace =
   (S*(X⁻¹ - (2:ℝ) • (1:Ù (Fin k) (Fin k) ℝ)+X)).trace:=by
  rw[←Ù.trace_sub,←𝖝];congr 2;ext i j;simp;ring
 rw[←ż,t]
 dsimp only[S]
 rw[ĳ,ℏ]
 refine Ĝ λ i _=>?_
 rw[ℒ,ℇ,ó]
 refine Ð (y i) ?_
 rw[𝕩]
 let U:Ù (Fin k) (Fin k) ℝ:=d.1.eigenvectorUnitary
 let b:Fin k→ℝ:=d.1.eigenvalues
 have g:Uᵀ*U=1:=by
  have:=Unitary.coe_star_mul_self d.1.eigenvectorUnitary
  simpa[U,ὦ,Ὕ] using this
 have e:U*Uᵀ=1:=by
  have:=Unitary.coe_mul_star_self d.1.eigenvectorUnitary
  simpa[U,ὦ,Ὕ] using this
 have o:X=U*ŷ b*Uᵀ:=by
  have h:=d.1.spectral_theorem
  simpa[U,b,Unitary.conjStarAlgAut_apply,ὦ,
   Ὕ,𝓵] using h
 have B:X⁻¹=U*ŷ (λ r=>(b r)⁻¹)*Uᵀ:=by
  refine Ò8 ?_
  rw[o]
  have z:(U*ŷ b*Uᵀ)*(U*ŷ (λ r=>(b r)⁻¹)*Uᵀ) =
    U*(ŷ b*ŷ (λ r=>(b r)⁻¹))*Uᵀ:=by
   simp only[Ἵ]
   have p:∀ Y:Ù (Fin k) (Fin k) ℝ,Uᵀ*(U*Y)=Y:=λ Y=>by
    rw[←Ἵ,g,𝖜]
   rw[p]
  rw[z,Ð9]
  have x:ŷ (λ r=>b r*(b r)⁻¹)=1:=by
   rw[←Ô2];congr 1;ext r;exact Ϩ (d.eigenvalues_pos r).ne'
  rw[x,𝓱,e]
 have v:X⁻¹ - (2:ℝ) • (1:Ù (Fin k) (Fin k) ℝ)+X =
   U*ŷ (λ r=>(b r)⁻¹ - 2+b r)*Uᵀ:=by
  rw[B,o]
  have q:(2:ℝ) • (1:Ù (Fin k) (Fin k) ℝ)=U*ŷ (λ _=>(2:ℝ))*Uᵀ:=by
   rw[←Ù.smul_one_eq_diagonal,𝓫,ℒ,𝓱,e]
  rw[q,←Ù.sub_mul,←Ù.add_mul,←𝖝,←Ù.mul_add]
  congr 2;ext r c;by_cases l:r=c <;> simp[l]
 rw[v]
 let w:Fin k→ℝ:=Uᵀ *ᵥ (u i:Fin k→ℝ)
 have A:(u i:Fin k→ℝ) ⬝ᵥ ((U*ŷ (λ r=>(b r)⁻¹ - 2+b r)*Uᵀ) *ᵥ (u i:Fin k→ℝ)) =
   ∑ r:Fin k,((b r)⁻¹ - 2+b r)*(w r)^2:=by
  rw[Ἵ,←𝕼,←𝕼,
   𝓀,←Ù.mulVec_transpose]
  change w ⬝ᵥ (ŷ (λ r=>(b r)⁻¹ - 2+b r) *ᵥ w)=_
  simp only[ť,Ù.mulVec_diagonal,sq]
  refine Ê rfl λ r _=>by ring
 rw[A]
 refine Ĝ λ r _=>Ð ?_ (Í _)
 have n:0< b r:=d.eigenvalues_pos r
 have f:0 ≤ (b r-1)^2:=Í _
 have:(b r)⁻¹ - 2+b r=(b r-1)^2/b r:=by field_simp[n.ne'];ring
 rw[this];exact Ο f n.le
def ý {m k:ℕ} (a:Fin m→ℝ) (u:Fin m→ E k) (z:Fin m→ℝ):ℝ :=
 Æ (í a u (λ i=>Á (z i))).det - ∑ i:Fin m,a i*z i
def û (t:ℝ):ℝ:=t-1+Á (-t)
lemma Ø6:û 0=0:=by simp[û]
lemma 𝖈 {t:ℝ} (_:0 ≤ t):0 ≤  û t:=by
 unfold û
 have:=ὼ (-t)
 linarith
lemma 𝓗 (t:ℝ):Õ û (1-Á (-t)) t:=by
 unfold û
 have a:Õ (λ s=>s-1) 1 t:=(ἥ t).sub_const 1
 have b:Õ (λ s=>Á (-s)) (-Á (-t)) t :=
  Ņ (ņ ((ύ (-t)).comp t (ἥ t).neg) (by ring))
   (by ext s;rfl)
 exact Ņ (ņ (a.add b) (by ring)) (by ext s;rfl)
lemma ℿ {m : ℕ} (f : Fin m → Fin m → ℝ) :
    ∑ i : Fin m, ∑ j ∈ Ç.erase i, f i j =
      ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), (f i j + f j i) := by
  have a : ∀ i : Fin m, ∑ j ∈ Ç.erase i, f i j =
      (∑ j ∈ Ç.filter (λ j : Fin m => i < j), f i j) +
      ∑ j ∈ Ç.filter (λ j : Fin m => j < i), f i j := λ i => by
    rw [← É4 (Â1.mpr λ _ _ a b => lt_asymm a b)]
    congr 1; ext j; simp only [Η, Û, and_true, 𝔟, â, ᾴ, Ë2, or_comm]
  simp_rw [a, ę]
  congr 1; simp_rw [Á8]; exact Κ
lemma 𝓑 {m k : ℕ} {a : Fin m → ℝ} {u : Fin m → E k} (w : Ĥ a u) (z : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j),
      a i * a j * ⟪u i, u j⟫ ^ 2 * û |z i - z j| ≤ ý a u z := by
  by_cases O : (Ç : Ò (Fin m)).Nonempty
  · let b : ℝ → Fin m → ℝ := λ t i => min (z i) t
    let G : ℝ → ℝ := λ t => ý a u (b t) -
      ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), a i * a j * ⟪u i, u j⟫ ^ 2 * û |b t i - b t j|
    let Ŵ := Ç.inf' O z
    let t1 := Ç.sup' O z
    have P : G Ŵ = 0 := by
      have V : ∀ i, b Ŵ i = Ŵ := λ i => Ţ (Ϧ z (Û i))
      dsimp only [G, ý]; simp_rw [V, Ż, ῳ, show û 0 = 0 by simp [û], Ď, 𝕷, Υ]
      have : í a u (λ _ => Á Ŵ) = Á Ŵ • (1 : Ù (Fin k) (Fin k) ℝ) := by
        rw [← w.2.2]; unfold í; rw [Ò.smul_sum]; refine Ê rfl λ i _ => by rw [Ķ]; ring_nf
      rw [this, Ù.det_smul, ℛ, ç, Θ, Ὄ, Ϡ, ← ĳ, w.sum_weights, Ż]
    have T : G t1 = ý a u z - ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), a i * a j * ⟪u i, u j⟫ ^ 2 * û |z i - z j| := by
      dsimp only [G, ý]; simp_rw [show ∀ i, b t1 i = z i from λ i => Ť (ὶ z (Û i))]
    have q : Ó G := by
      have U : ∀ i, Ó (λ t => b t i) := λ i => Ö.min ù
      have hL : Ó (λ t => (í a u (λ i => Á (b t i))).det) :=
        𝒶 λ r c => by
          rw [show (λ t => í a u (λ i => Á (b t i)) r c) = λ t => ∑ i : Fin m, a i * Á (b t i) * ß (u i) r c from
            funext λ t => by simp [í, ϊ, Ι]]
          exact ς _ λ i _ => (Ö.mul (Á0.comp (U i))).mul Ö
      exact ((hL.log λ t => (w.frameMat_posDef λ _ => ë _).det_pos.ne').sub
        (ς _ λ i _ => Ö.mul (U i))).sub
        (ς _ λ i _ => ς _ λ j _ =>
          Ö.mul ((by unfold û; fun_prop : Ó û).comp (ϵ.comp ((U i).sub (U j)))))
    have v : ∀ t : ℝ, (∀ i : Fin m, t ≠ z i) → ∃ d : ℝ, 0 ≤ d ∧ Õ G d t := λ t n => by
      let A : Ò (Fin m) := Ç.filter λ i => t < z i
      let S : Ù (Fin k) (Fin k) ℝ := ∑ i ∈ A, a i • ß (u i)
      let X : Ù (Fin k) (Fin k) ℝ := í a u (λ i => Á (b t i - t))
      have hX : X.PosDef := w.frameMat_posDef λ _ => ë _
      have p : ∀ i, Õ (λ s => b s i) (if i ∈ A then 1 else 0) t := λ i => by
        by_cases g : t < z i
        · have D : i ∈ A := â.mpr ⟨Û i, g⟩
          rw [ğ D]
          exact (ἥ t).congr_of_eventuallyEq (by filter_upwards [ὑ g] with s hs; exact Ţ hs.le)
        · have D : i ∉ A := λ h => g (â.mp h).2
          rw [Đ D]
          exact (ě t (z i)).congr_of_eventuallyEq
            (by filter_upwards [Ὅ (ē (đ.mp g) (n i).symm)] with s hs; exact Ť hs.le)
      have hC : Õ (λ s => Æ (í a u (λ i => Á (b s i))).det) (X⁻¹ * S).trace t := by
        have hP : ∀ r c, Õ (λ s => í a u (λ i => Á (b s i)) r c) ((Á t • S) r c) t := λ r c => by
          rw [show (λ s => í a u (λ i => Á (b s i)) r c) = λ s => ∑ i : Fin m, a i * Á (b s i) * ß (u i) r c from
            funext λ s => by simp [í, ϊ, Ι]]
          refine (Õ.fun_sum λ i _ =>
            ((((ύ (b t i)).comp t (p i)).const_mul (a i)).mul_const (ß (u i) r c))).congr_deriv ?_
          simp only [S, Ι, ϊ, ó, è]
          rw [show ∑ i : Fin m, a i * (Á (b t i) * if i ∈ A then 1 else 0) * ß (u i) r c =
            ∑ i : Fin m, if i ∈ A then Á t * (a i * ß (u i) r c) else 0 by
            refine Ê rfl λ i _ => ?_
            by_cases g : i ∈ A
            · rw [ğ g, ğ g, show b t i = t from Ţ (â.mp g).2.le]; ring
            · rw [Đ g, Đ g]; ring,
            Ἕ, Ἓ]
        refine (Ë5 (λ s => í a u (λ i => Á (b s i))) (Á t • S) t (w.frameMat_posDef λ _ => ë _) hP).congr_deriv ?_
        have hM : í a u (λ i => Á (b t i)) = Á t • X := by
          dsimp only [X]; unfold í; rw [Ò.smul_sum]; refine Ê rfl λ i _ => ?_
          rw [Ķ, show Á t * (a i * Á (b t i - t)) = a i * (Á t * Á (b t i - t)) by ring, ← Ř, 𝓪]
        have M : (í a u (λ i => Á (b t i)))⁻¹ = (Á t)⁻¹ • X⁻¹ := by
          rw [hM]; exact Ò8 (by rw [ℒ, 𝓫, Ķ, Ϩ (ë t).ne', Ű, Ó1 X (𝖘.mpr hX.det_pos.ne')])
        rw [M, ℒ, 𝓫, Ķ, ϒ (ë t).ne', Ű]
      have hJ : Õ (λ s => ∑ i : Fin m, a i * b s i) S.trace t := by
        refine (Õ.fun_sum λ i _ => (p i).const_mul (a i)).congr_deriv ?_
        simp only [S, ℏ, ℇ, ó,
          show ∀ i : Fin m, (ß (u i)).trace = 1 from λ i => by
            have : (ß (u i)).trace = ‖u i‖ ^ 2 := by rw [ĕ]; simp [𝓸, 𝓽, ß, sq]
            rw [this, w.2.1 i, İ], ç, mul_ite, Ď, Ἕ, Ἓ]
      have hB : ∀ i j : Fin m, Õ (λ s => û |b s i - b s j|)
          (if i ∈ A ∧ j ∉ A then 1 - Á (z j - t) else if j ∈ A ∧ i ∉ A then 1 - Á (z i - t) else 0) t := λ i j => by
        have y : ∀ l, l ∉ A → z l < t := λ l hl => ē (đ.mp λ h => hl (â.mpr ⟨Û _, h⟩)) (n l).symm
        by_cases g : i ∈ A <;> by_cases o : j ∈ A
        · simp only [g, o, not_true_eq_false, and_false, ↓ė]
          exact (ě t 0).congr_of_eventuallyEq (by
            filter_upwards [(ὑ (â.mp g).2).and (ὑ (â.mp o).2)] with s ⟨h1, h2⟩
            simp [b, Ţ h1.le, Ţ h2.le, û])
        · simp only [g, o, not_false_eq_true, and_self, ↓ė]
          have K := (𝓗 (t - z j)).comp t ((ÿ t).sub_const (z j))
          refine (K.congr_deriv (by simp [neg_sub])).congr_of_eventuallyEq (by
            filter_upwards [(ὑ (â.mp g).2).and (Ὅ (y j o))] with s ⟨h1, h2⟩
            dsimp only [Ϥ]
            rw [show b s i = s from Ţ h1.le, show b s j = z j from Ť h2.le, à (ŀ.mpr h2)])
        · simp only [g, o, false_and, ↓ė, not_false_eq_true, and_self]
          have K := (𝓗 (t - z i)).comp t ((ÿ t).sub_const (z i))
          refine (K.congr_deriv (by simp [neg_sub])).congr_of_eventuallyEq (by
            filter_upwards [(Ὅ (y i g)).and (ὑ (â.mp o).2)] with s ⟨h1, h2⟩
            dsimp only [Ϥ]
            rw [show b s i = z i from Ť h1.le, show b s j = s from Ţ h2.le, ἣ, à (ŀ.mpr h1)])
        · simp only [g, o, false_and, ↓ė]
          exact (ě t (û |z i - z j|)).congr_of_eventuallyEq (by
            filter_upwards [(Ὅ (y i g)).and (Ὅ (y j o))] with s ⟨h1, h2⟩
            simp [b, Ť h1.le, Ť h2.le])
      have h8 : Õ (λ s => ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j),
          a i * a j * ⟪u i, u j⟫ ^ 2 * û |b s i - b s j|) (S * (1 - X)).trace t := by
        refine (Õ.fun_sum λ i _ => Õ.fun_sum λ j _ => (hB i j).const_mul _).congr_deriv ?_
        have W : 1 - X = í a u (λ j => 1 - Á (b t j - t)) := by
          dsimp only [X]; rw [← w.2.2]; unfold í; rw [← ũ]
          refine Ê rfl λ j _ => by rw [← 𝔵]; congr 1; ring
        have htr : (S * (1 - X)).trace = ∑ i ∈ A, ∑ j ∈ Aᶜ, a i * a j * ⟪u i, u j⟫ ^ 2 * (1 - Á (z j - t)) := by
          rw [W]; dsimp only [S]; unfold í; rw [ĳ, ℏ]
          refine Ê rfl λ i _ => ?_
          rw [è, ℏ, ← 𝒩 (ὤ Aᶜ) λ j _ o => by
            have Z : j ∈ A := by simpa using o
            simp [b, Ţ (â.mp Z).2.le]]
          refine Ê rfl λ j o => ?_
          dsimp only
          rw [show b t j = z j from Ť (đ.mp λ h => Ò.mem_compl.mp o (â.mpr ⟨Û _, h⟩)),
            ℒ, 𝓫, ℇ, ℇ, Ë3, ó, ó]; ring
        let f : Fin m → Fin m → ℝ := λ i j => if i ∈ A ∧ j ∉ A then a i * a j * ⟪u i, u j⟫ ^ 2 * (1 - Á (z j - t)) else 0
        have Y : (S * (1 - X)).trace = ∑ i : Fin m, ∑ j ∈ Ç.erase i, f i j := by
          rw [htr, show ∑ i ∈ A, ∑ j ∈ Aᶜ, a i * a j * ⟪u i, u j⟫ ^ 2 * (1 - Á (z j - t)) =
            ∑ i : Fin m, if i ∈ A then ∑ j ∈ Aᶜ, a i * a j * ⟪u i, u j⟫ ^ 2 * (1 - Á (z j - t)) else 0 by
            rw [Ἕ, Ἓ]]
          refine Ê rfl λ i _ => ?_
          rw [show ∑ j ∈ Ç.erase i, f i j = ∑ j : Fin m, f i j by
            rw [← ϱ Ç (f i) (Û i), show f i i = 0 by simp [f], ἦ]]
          by_cases g : i ∈ A
          · rw [ğ g, show ∑ j ∈ Aᶜ, a i * a j * ⟪u i, u j⟫ ^ 2 * (1 - Á (z j - t)) =
              ∑ j : Fin m, if j ∈ Aᶜ then a i * a j * ⟪u i, u j⟫ ^ 2 * (1 - Á (z j - t)) else 0 by
              rw [Ἕ, Ἓ]]
            exact Ê rfl λ j _ => by simp [f, g]
          · rw [Đ g]; symm; exact ϥ λ j _ => by simp [f, g]
        rw [Y, ℿ]
        refine Ê rfl λ i _ => Ê rfl λ j _ => ?_
        dsimp only [f]; by_cases g : i ∈ A <;> by_cases o : j ∈ A
        · simp [g, o]
        · simp [g, o]
        · simp only [g, o, false_and, not_false_eq_true, and_self, ↓ė, ἦ, Ċ (u j) (u i)]; ring
        · simp [g, o]
      refine ⟨(S * (X⁻¹ - 1)).trace - (S * (1 - X)).trace, ż.mpr (Ê7 X hX a (λ i => (w.1 i).le) u A), ?_⟩
      exact ((hC.sub hJ).congr_deriv (by rw [𝖝, 𝓱, Ù.trace_sub, Ù.trace_mul_comm])).sub h8
    have I : ∀ (B : Ò ℝ) (F J : ℝ), F ≤ J → (∀ t ∈ Ĭ F J, t ∉ B → ∃ d : ℝ, 0 ≤ d ∧ Õ G d t) → G F ≤ G J := by
      intro B; induction B using Ò.strongInduction with
      | H B ih =>
        intro F J hab hU
        let S := B.filter λ x => F < x ∧ x < J
        have C : ∀ c d : ℝ, c ≤ d → (∀ t ∈ Ĭ c d, ∃ e : ℝ, 0 ≤ e ∧ Õ G e t) → G c ≤ G d := λ c d hcd ĉ =>
          ⅉ (ℎ c d) q.continuousOn
            (λ t n => by rw [ℑ] at n; obtain ⟨_, _, K⟩ := ĉ t n; exact K.differentiableAt.differentiableWithinAt)
            (λ t n => by rw [ℑ] at n; obtain ⟨e, he, K⟩ := ĉ t n; rw [K.deriv]; exact he)
            (𝓛.mpr hcd) (È6.mpr hcd) hcd
        by_cases N : S.Nonempty
        · let c := S.min' N
          have hcS := Ò.min'_mem S N
          have ⟨hcB, hac, hcb⟩ := (â.mp hcS)
          exact (C F c hac.le λ t n => hU t ⟨n.1, n.2.trans hcb⟩ λ h =>
            đ.mpr (Ò.min'_le S t (â.mpr ⟨h, n.1, n.2.trans hcb⟩)) n.2).trans
            (ih (B.erase c) (Ò.erase_ssubset hcB) c J hcb.le λ t n L =>
              hU t ⟨hac.trans n.1, n.2⟩ λ h => L (Η.mpr ⟨n.1.ne', h⟩))
        · exact C F J hab λ t n => hU t n λ h => N ⟨t, â.mpr ⟨h, n.1, n.2⟩⟩
    obtain ⟨i0, R⟩ := O
    have := I (Ç.image z) Ŵ t1 ((Ϧ z R).trans (ὶ z R))
      λ t _ L => v t λ i heq => L (Ή.mpr ⟨i, Û i, heq.symm⟩)
    rw [P, T] at this; linarith
  · rw [𝕆] at O
    have : í a u (λ i => Á (z i)) = 1 := by rw [← w.2.2]; unfold í; rw [O]; simp
    unfold ý; rw [this, ℛ, 𝓻, O]; simp
lemma Ἴ {m k:ℕ} {a:Fin m→ℝ} {u:Fin m→ E k}
  (b:Ĥ a u) (z:Fin m→ℝ) :
  0 ≤ ý a u z:=by
 refine ĸ ?_ (𝓑 b z)
 refine Ĝ λ i _=>Ĝ λ j _=>?_
 exact Ð (Ð (Ð (b.1 i).le (b.1 j).le) (Í _))
  (𝖈 (ê _))
lemma Ç7 {t:ℝ} (d:0 ≤ t) :
  (9/2:ℝ)*(1-Á (-t/3))^2 ≤  û t:=by
 let g:ℝ→ℝ:=λ s=>û s-(9/2:ℝ)*(1-Á (-s/3))^2
 have b:g 0=0:=by simp[g,û]
 have c:∀ s:ℝ,Õ g ((1-Á (-s/3))^3) s:=by
  intro s
  have k:=𝓗 s
  have h:Õ (λ x=>1-Á (-x/3)) (Á (-s/3)/3) s:=by
   have f:Õ (λ x=>-x/3) (-(1/3)) s :=
    Ņ (ņ (((ἥ s).neg).div_const 3) (by ring)) (by ext x;rfl)
   have j:=(ύ (-s/3)).comp s f
   exact Ņ (ņ ((ě s (1:ℝ)).sub j) (by ring)) (by ext x;rfl)
  have i:=(h.pow 2).const_mul (9/2:ℝ)
  refine Ņ (ņ (k.sub i) ?_) (by ext x;rfl)
  have e:Á (-s)=(Á (-s/3))^3:=by
   rw[←ὰ];congr 1;ring
  rw[e];ring
 have l:𝔲 g (Ἢ 0):=by
  refine ⅉ (Ô0 0)
   (λ s _=>(c s).continuousAt.continuousWithinAt)
   (λ s _=>(c s).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  rw[interior_Ici] at hs
  rw[(c s).deriv]
  refine ℹ ?_ 3
  have:Á (-s/3) ≤ 1:=Ζ.mpr (by linarith [𝓖.mp hs])
  linarith
 have a:=l Ö9 d d
 rw[b] at a
 dsimp only[g] at a
 linarith
lemma Ë1 {s t:ℝ} (hs:0 ≤ s) (c:0 ≤ t) :
  |Á (-s/3)-Á (-t/3)| ≤ 1-Á (-|s-t| / 3):=by
 wlog a:s ≤ t generalizing s t
 ·rw[ἣ,ἣ s t];exact this c hs (ὔ a)
 have e:Á (-t/3) ≤ Á (-s/3):=ů.mpr (by linarith)
 rw[ą (ż.mpr e),abs_of_nonpos (ᾢ.mpr a),neg_sub]
 have d:Á (-s/3)-Á (-t/3) =
   Á (-s/3)*(1-Á (-(t-s)/3)):=by
  rw[mul_sub,ç,←Ř];congr 2;ring
 rw[d]
 have b:Á (-s/3) ≤ 1:=Ζ.mpr (by linarith)
 have f:0 ≤ 1-Á (-(t-s)/3):=by
  linarith [Ζ.mpr (show -(t-s)/3 ≤ 0 by linarith)]
 nlinarith
lemma É2 (y:ℝ) :
  |-(y/3)*Á (-(y^2)/6)| ≤ 1/Ã (3*Á 1):=by
 have a:0<3*Á 1:=by positivity
 have d:(|-(y/3)*Á (-(y^2)/6)|)^2 ≤ (1/Ã (3*Á 1))^2:=by
  rw[ü,Ś,İ,ò a.le]
  have c:(-(y/3)*Á (-(y^2)/6))^2=(y^2/9)*Á (-(y^2)/3):=by
   rw[ô,←ὰ];ring_nf
  rw[c,ἆ a]
  have b:y^2/3 ≤ Á (y^2/3-1):=by
   have:=ὼ (y^2/3-1);linarith
  have f:Á (-(y^2)/3)*Á 1*(y^2/3) ≤ 1:=by
   calc
    Á (-(y^2)/3)*Á 1*(y^2/3)
     ≤ Á (-(y^2)/3)*Á 1*Á (y^2/3-1) :=
      á b (by positivity)
    _=Á (-(y^2)/3+1+(y^2/3-1)):=by rw[←Ř,←Ř]
    _=1:=by ring_nf;exact ᾓ
  linarith
 have e:0 ≤ 1/Ã (3*Á 1):=by positivity
 nlinarith [ê (-(y/3)*Á (-(y^2)/6))]
lemma Á4 (a b:ℝ) :
  |Á (-(a^2)/6)-Á (-(b^2)/6)| ≤
   (1/Ã (3*Á 1)) * |a-b|:=by
 let h:ℝ→ℝ:=λ y=>Á (-(y^2)/6)
 have f:∀ y,Õ h (-(y/3)*Á (-(y^2)/6)) y:=λ y=>by
  have j:Õ (λ x=>-(x^2)/6) (-(y/3)) y :=
   Ņ (ņ (((Χ 2 y).neg).div_const 6) (by ring)) (by ext x;rfl)
  exact Ņ (ņ ((ύ (-(y^2)/6)).comp y j) (by ring))
   (by ext x;rfl)
 wlog d:a ≤ b generalizing a b
 ·rw[ἣ,ἣ a b];exact this b a (ὔ d)
 rcases ś d with rfl | e
 ·simp
 ·obtain ⟨c,_,i⟩:=𝓐 h (λ y=>-(y/3)*Á (-(y^2)/6))
   e (λ y _=>(f y).continuousAt.continuousWithinAt) (λ y _=>f y)
  have g:h b-h a=(-(c/3)*Á (-(c^2)/6))*(b-a):=by
   rw[i,𝓉 _ (ŀ.mpr e).ne']
  rw[ἣ,ἣ a b,g,ă]
  exact ĺ (É2 c) (ê _)
def Å (y:ℝ):ℝ :=
 (Ã (2*Ä))⁻¹*Á (-(y^2)/2)
lemma å (y:ℝ):0<Å y:=by
 unfold Å;positivity
lemma Ἥ:∫ y:ℝ,Å y=1:=by
 unfold Å
 rw[ć]
 have h:∫ y:ℝ,Á (-(y^2)/2)=Ã (2*Ä):=by
  have:=𝓭 (1/2:ℝ)
  have a:(λ y:ℝ=>Á (-(y^2)/2))=λ y=>Á (-(1/2:ℝ)*y^2):=by
   ext y;congr 1;ring
  rw[a,this];congr 1;ring
 rw[h,ϒ (ä.mpr (by positivity)).ne']
lemma 𝔍 {c:ℝ} (d:0< c) :
  ∫ y:ℝ,Á (-c*y^2)*Å y=1/Ã (1+2*c):=by
 unfold Å
 have a:(λ y:ℝ=>Á (-c*y^2)*((Ã (2*Ä))⁻¹*Á (-(y^2)/2))) =
   λ y=>(Ã (2*Ä))⁻¹*Á (-((1+2*c)/2)*y^2):=by
  ext y;rw[←Ę,ú (Á (-c*y^2)),Ę,←Ř];congr 2;ring
 rw[a,ć,𝓭 ((1+2*c)/2)]
 have b:Ä/((1+2*c)/2)=(2*Ä)/(1+2*c):=by
  field_simp[(by linarith:1+2*c≠0)]
 rw[b,ἃ (by positivity),Γ]
 field_simp[(ä.mpr (by positivity:(0:ℝ)<2*Ä)).ne',
  (ä.mpr (by linarith:(0:ℝ)<1+2*c)).ne']
lemma È8 {ρ:ℝ} (q:ρ^2 ≤ 1) :
  ∫ x:ℝ,(∫ y:ℝ,Á (-(x^2+(ρ*x+Ã (1 - ρ^2)*y)^2)/6) *
   Å y)*Å x=3/Ã (16 - ρ^2):=by
 let s:ℝ:=Ã (1 - ρ^2)
 have n:s^2=1 - ρ^2:=ò (by linarith)
 have d:0<3+s^2:=by nlinarith [Í s]
 have i:∀ x:ℝ,
   ∫ y:ℝ,Á (-(x^2+(ρ*x+s*y)^2)/6)*Å y =
    (Ã (3/(3+s^2))) *
     Á (-((1/6+ρ^2/(2*(3+s^2)))*x^2)):=by
  intro x
  let a:ℝ:=(3+s^2)/6
  let b:ℝ:=ρ*s*x/(3+s^2)
  have r:0< a:=by positivity
  have h:∀ y:ℝ,
    -(x^2+(ρ*x+s*y)^2)/6-y^2/2 =
     -(a*(y+b)^2)-(1/6+ρ^2/(2*(3+s^2)))*x^2:=by
   intro y;dsimp only[a,b];field_simp[d.ne'];ring
  have m:(λ y:ℝ=>Á (-(x^2+(ρ*x+s*y)^2)/6)*Å y) =
    λ y=>(Ã (2*Ä))⁻¹*Á (-((1/6+ρ^2/(2*(3+s^2)))*x^2)) *
     Á (-a*(y+b)^2):=by
   ext y;unfold Å
   rw[show Á (-(x^2+(ρ*x+s*y)^2)/6)*((Ã (2*Ä))⁻¹*Á (-(y^2)/2)) =
     (Ã (2*Ä))⁻¹*Á (-(x^2+(ρ*x+s*y)^2)/6-y^2/2) by
      rw[←Ę,ú (Á _),Ę,←Ř];congr 2;ring]
   rw[h y,Ä7,Ř];ring
  rw[m,ć]
  have o:∫ y:ℝ,Á (-a*(y+b)^2)=Ã (Ä/a):=by
   rw[MeasureTheory.integral_add_right_eq_self (λ y=>Á (-a*y^2)) b]
   exact 𝓭 a
  rw[o]
  have l:(Ã (2*Ä))⁻¹*Ã (Ä/a)=Ã (3/(3+s^2)):=by
   have p:Ä/a=(2*Ä)*(3/(3+s^2)):=by
    dsimp only[a];field_simp[d.ne'];ring
   have f:(0:ℝ)<2*Ä:=by positivity
   conv_lhs=>arg 2;rw[p,ź f.le]
   exact inv_mul_cancel_left₀ (ä.mpr f).ne' _
  calc
   (Ã (2*Ä))⁻¹*Á (-((1/6+ρ^2/(2*(3+s^2)))*x^2))*Ã (Ä/a)
    = ((Ã (2*Ä))⁻¹*Ã (Ä/a))*Á (-((1/6+ρ^2/(2*(3+s^2)))*x^2)):=by ring
   _=_:=by rw[l]
 change ∫ x:ℝ,(∫ y:ℝ,Á (-(x^2+(ρ*x+s*y)^2)/6)*Å y)*Å x=_
 simp_rw[i]
 have g:(λ x:ℝ=>Ã (3/(3+s^2)) *
   Á (-((1/6+ρ^2/(2*(3+s^2)))*x^2))*Å x) =
   λ x=>Ã (3/(3+s^2)) *
    (Á (-(1/6+ρ^2/(2*(3+s^2)))*x^2)*Å x):=by
  ext x;ring
 rw[g,ć,𝔍 (by positivity)]
 have k:(3+s^2)*(1+2*(1/6+ρ^2/(2*(3+s^2))))=(16 - ρ^2)/3:=by
  have:3+s^2=4 - ρ^2:=by linarith
  field_simp[d.ne'];linarith
 have c:0<16 - ρ^2:=by linarith
 have t:0<1+2*(1/6+ρ^2/(2*(3+s^2))):=by positivity
 rw[ἃ (by norm_num:(0:ℝ) ≤ 3),mul_one_div,div_div,
  ←ź d.le,k,ἃ c.le]
 have j:Ã 3≠0:=(ä.mpr (by norm_num)).ne'
 have e:Ã (16 - ρ^2)≠0:=(ä.mpr c).ne'
 rw[div_div_eq_mul_div,ῠ (by norm_num:(0:ℝ) ≤ 3)]
lemma 𝕚 {k r:ℕ} (U:Ù (Fin k) (Fin r) ℝ) (V:Ù (Fin r) (Fin k) ℝ) :
  (1+U*V).det=(1+V*U).det:=by
 let b:Ù (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ:=𝓤 1 (-U) 0 1
 let a:Ù (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ:=𝓤 1 U (-V) 1
 have c:b*a=𝓤 (1+U*V) 0 (-V) 1:=by
  dsimp only[b,a]
  rw[Ñ9]
  congr 1 <;> simp[Ù.neg_mul]
 have d:a*b=𝓤 1 0 (-V) (1+V*U):=by
  dsimp only[b,a]
  rw[Ñ9]
  congr 1 <;> simp[Ù.mul_neg,𝔀]
 have e:(b*a).det=(1+U*V).det:=by
  rw[c,Ù.det_fromBlocks_zero₁₂,ℛ,ç]
 have f:(a*b).det=(1+V*U).det:=by
  rw[d,Ù.det_fromBlocks_zero₁₂,ℛ,þ]
 rw[←e,←f,ᾖ,ᾖ,ú]
lemma 𝕃 {k:ℕ} (α:ℝ) (v:E k) :
  (1+α • ß v).det=1+α*‖v‖^2:=by
 let U:Ù (Fin k) (Fin 1) ℝ:=č λ j _=>α*v j
 let V:Ù (Fin 1) (Fin k) ℝ:=č λ _ l=>v l
 have a:U*V=α • ß v:=by
  ext j l;simp[U,V,ß,Ŷ,Ę]
 have b:((1:Ù (Fin 1) (Fin 1) ℝ)+V*U) 0 0=1+α*‖v‖^2:=by
  simp only[Ἶ,𝖀,Ŷ,U,V,Ŏ]
  rw[ĕ]
  congr 1
  rw[è];refine Ê rfl λ j _=>by ring
 rw[←a,𝕚,Ù.det_fin_one,b]
lemma 𝕡 {k:ℕ} (α β:ℝ) (p q:E k) :
  (1+α • ß p+β • ß q).det =
   (1+α*‖p‖^2)*(1+β*‖q‖^2) - α*β*⟪p,q⟫^2:=by
 let U:Ù (Fin k) (Fin 2) ℝ:=č λ j r=>if r=0 then α*p j else β*q j
 let V:Ù (Fin 2) (Fin k) ℝ:=č λ r l=>if r=0 then p l else q l
 have c:U*V=α • ß p+β • ß q:=by
  ext j l
  simp only[U,V,ß,Ŷ,Fin.sum_univ_two,Ŏ,
   ↓ė,Fin.one_eq_zero_iff,Nat.succ_ne_self,Ἶ,Ι,
   ó]
  ring
 rw[add_assoc,←c,𝕚,Ù.det_fin_two]
 have d:((1:Ù (Fin 2) (Fin 2) ℝ)+V*U) 0 0=1+α*‖p‖^2:=by
  simp only[Ἶ,𝖀,Ŷ,U,V,Ŏ,↓ė]
  rw[ĕ];congr 1
  rw[è];refine Ê rfl λ j _=>by ring
 have g:((1:Ù (Fin 2) (Fin 2) ℝ)+V*U) 1 1=1+β*‖q‖^2:=by
  simp only[Ἶ,𝖀,Ŷ,U,V,Ŏ,
   Fin.one_eq_zero_iff,Nat.succ_ne_self,↓ė]
  rw[ĕ];congr 1
  rw[è];refine Ê rfl λ j _=>by ring
 have e:((1:Ù (Fin 2) (Fin 2) ℝ)+V*U) 0 1=β*⟪p,q⟫:=by
  have b:((1:Ù (Fin 2) (Fin 2) ℝ)+V*U) 0 1=∑ j:Fin k,p j*(β*q j):=by
   simp[Ŷ,U,V]
  rw[b,ŏ,è]
  refine Ê rfl λ j _=>by simp[Ō];ring
 have f:((1:Ù (Fin 2) (Fin 2) ℝ)+V*U) 1 0=α*⟪p,q⟫:=by
  have a:((1:Ù (Fin 2) (Fin 2) ℝ)+V*U) 1 0=∑ j:Fin k,q j*(α*p j):=by
   simp[Ŷ,U,V]
  rw[a,ŏ,è]
  refine Ê rfl λ j _=>by simp[Ō];ring
 rw[d,g,e,f];ring
lemma Ἤ {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) :
  ∑ i:Fin n,ß (Â f i)=1:=by
 ext j l
 simp only[ϊ,ß,Ŏ,ℐ]
 have h:=𝒽 f (õ j (1:ℝ)) (õ l (1:ℝ))
 have a:∑ i:Fin n,⟪Â f i,õ j (1:ℝ)⟫ *
   ⟪Â f i,õ l (1:ℝ)⟫ =
   ∑ i:Fin n,Â f i j*Â f i l:=by
  refine Ê rfl λ i _=>?_
  simp[EuclideanSpace.inner_single_right]
 rw[a,ϔ,õ,Ὧ] at h
 simpa[eq_comm] using h
lemma Î4 {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n) (b:Fin n) :
  ∃ g:E k →ₗᵢ[ℝ] E (n+1),
   ð g=Ë (Ã (1+‖Â f b‖^2))*ð f:=by
 let a:Fin (n+1)→ E k:=Fin.snoc (Â f) (Â f b)
 let M:Ù (Fin k) (Fin k) ℝ:=1+(1:ℝ) • ß (Â f b)
 have t:∀ j l,M j l=∑ i:Fin (n+1),a i j*a i l:=by
  intro j l
  rw[Fin.sum_univ_castSucc]
  have d:∑ i:Fin n,a i.castSucc j*a i.castSucc l=(1:Ù (Fin k) (Fin k) ℝ) j l:=by
   rw[←Ἤ f];simp[a,ß,ϊ]
  simp only[M,Ἶ,Ű,ß,Ŏ,d,a,Fin.snoc_last]
 have p:M.PosDef:=by
  rw[Έ]
  refine ⟨by simpa[M] using (𝕲).add (Ῐ (Â f b)),
   λ x s=>?_⟩
  let c:E k:=Î 2 x
  have e:c≠0:=λ h=>s (by ext j;exact ī (λ v:E k=>v j) h)
  have d:star x ⬝ᵥ (M *ᵥ x)=‖c‖^2+⟪Â f b,c⟫^2:=by
   dsimp only[M];rw[Ű,𝓥,ᾁ,𝓹]
   have q:star x ⬝ᵥ x=‖c‖^2:=by
    rw[ĕ];simp[ť,sq,c]
   rw[q];congr 1
   simpa[c] using Ἅ (Â f b) c
  rw[d]
  exact add_pos_of_pos_of_nonneg (Ŀ (Ĕ.mpr e)) (Í _)
 obtain ⟨g,_,r⟩:=ⅈ a M t p
 refine ⟨g,?_⟩
 rw[r]
 have o:M.det=1+‖Â f b‖^2:=by
  dsimp only[M];simpa using 𝕃 (1:ℝ) (Â f b)
 have m:{x:E k | ∀ i:Fin (n+1),|⟪a i,x⟫| ≤ (1/2:ℝ)}=f ⁻¹' cube n:=by
  rw[Ϙ];ext x;simp only[ŉ,Fin.forall_fin_succ',a,Fin.snoc_castSucc,Fin.snoc_last]
  exact ⟨λ h=>h.1,λ h=>⟨h,h b⟩⟩
 rw[o,m];rfl
lemma 𝕫 {n k:ℕ} (f:E k →ₗᵢ[ℝ] E (n+1)) (b:Fin (n+1))
  (A:‖Â f b‖^2<1) :
  ∃ g:E k →ₗᵢ[ℝ] E n,
   Ë (Ã (1 - ‖Â f b‖^2))*ð f ≤ ð g:=by
 let a:Fin n→ E k:=λ j=>Â f (b.succAbove j)
 let M :=1+(-1:ℝ) • ß (Â f b)
 have r:∀ j l,M j l=∑ i:Fin n,a i j*a i l:=by
  intro j l
  have y:(1:Ù (Fin k) (Fin k) ℝ) j l=∑ i:Fin (n+1),Â f i j*Â f i l:=by
   rw[←Ἤ f];simp[ß,ϊ]
  rw[Fin.sum_univ_succAbove _ b] at y
  simp only[M,Ἶ,Ι,ó,ß,Ŏ,a]
  linarith
 have q:M.PosDef:=by
  rw[Έ]
  refine ⟨by
   have:M=1-ß (Â f b):=by ext j l;simp[M];ring
   rw[this];exact (𝕲).sub (Ῐ _),λ x d=>?_⟩
  let c:E k:=Î 2 x
  have e:c≠0:=λ h=>d (by ext j;exact ī (λ v:E k=>v j) h)
  have o:star x ⬝ᵥ (M *ᵥ x)=‖c‖^2 - ⟪Â f b,c⟫^2:=by
   dsimp only[M];rw[𝓥,ᾁ,𝓡,𝓹,
    𝓴,ó]
   have s:star x ⬝ᵥ x=‖c‖^2:=by
    rw[ĕ];simp[ť,sq,c]
   rw[s];have w:=Ἅ (Â f b) c
   have m:star x ⬝ᵥ (ß (Â f b) *ᵥ x)=⟪Â f b,c⟫^2:=by simpa[c] using w
   rw[m];ring
  rw[o]
  have t:⟪Â f b,c⟫^2 ≤ ‖Â f b‖^2*‖c‖^2:=by
   have:=ϯ (Â f b) c
   rw[←ü,←ô]
   exact ᾰ (by linarith [ê ⟪Â f b,c⟫,Ð (Č (Â f b)) (Č c)]) this
  have z :=Ŀ (Ĕ.mpr e)
  nlinarith
 obtain ⟨g,_,u⟩:=ⅈ a M r q
 refine ⟨g,?_⟩
 rw[u]
 have p:M.det=1 - ‖Â f b‖^2:=by
  have:=𝕃 (-1:ℝ) (Â f b);linarith
 rw[p]
 refine á (ŵ ?_) bot_le
 intro x d
 rw[Ϙ] at d
 intro j;exact d (b.succAbove j)
lemma ϴ {n k:ℕ} (f:E k →ₗᵢ[ℝ] E n)
  (z:∀ g:E k →ₗᵢ[ℝ] E n,ð g ≤ ð f)
  (b d:Fin n) (_:b≠d) (O:‖Â f b‖^2<1) :
  ‖Â f d‖^2 - ‖Â f b‖^2 ≤
   ‖Â f b‖^2*‖Â f d‖^2 - ⟪Â f b,Â f d⟫^2:=by
 let a:Fin n→ E k:=λ i=>if i=b then Â f d else Â f i
 let M :=1+(-1:ℝ) • ß (Â f b)+(1:ℝ) • ß (Â f d)
 have t:∀ r c,M r c=∑ i:Fin n,a i r*a i c:=by
  intro r c
  have w:(1:Ù (Fin k) (Fin k) ℝ) r c=∑ i:Fin n,Â f i r*Â f i c:=by
   rw[←Ἤ f];simp[ß,ϊ]
  have u:∑ i:Fin n,a i r*a i c =
    (∑ i:Fin n,Â f i r*Â f i c)-Â f b r*Â f b c +
     Â f d r*Â f d c:=by
   have m:=ϱ Ç (λ i:Fin n=>a i r*a i c) (Û b)
   have N:=ϱ Ç (λ i:Fin n=>Â f i r*Â f i c) (Û b)
   have G:∑ i∈Ç.erase b,a i r*a i c =
     ∑ i∈Ç.erase b,Â f i r*Â f i c :=
    Ê rfl λ i q=>by simp[a,(Η.mp q).1]
   have y:a b=Â f d:=by simp[a]
   rw[y,G] at m
   linarith
  rw[u,←w]
  simp[M,ß];ring
 have s:M.PosDef:=by
  rw[Έ]
  refine ⟨by
   have:M=(1-ß (Â f b))+ß (Â f d):=by ext r c;simp[M];ring
   rw[this];exact ((𝕲).sub (Ῐ _)).add (Ῐ _),
   λ x o=>?_⟩
  let e:E k:=Î 2 x
  have p:e≠0:=λ h=>o (by ext j;exact ī (λ v:E k=>v j) h)
  have m:star x ⬝ᵥ (M *ᵥ x)=‖e‖^2 - ⟪Â f b,e⟫^2+⟪Â f d,e⟫^2:=by
   dsimp only[M]
   simp only[𝓥,ᾁ,𝓡,𝓹,
    𝓴,ó,þ,𝔶]
   have A:star x ⬝ᵥ x=‖e‖^2:=by
    rw[ĕ];simp[ť,sq,e]
   have q:star x ⬝ᵥ (ß (Â f b) *ᵥ x)=⟪Â f b,e⟫^2:=by
    simpa[e] using Ἅ (Â f b) e
   have C:star x ⬝ᵥ (ß (Â f d) *ᵥ x)=⟪Â f d,e⟫^2:=by
    simpa[e] using Ἅ (Â f d) e
   rw[A,q,C];ring
  rw[m]
  have B:⟪Â f b,e⟫^2 ≤ ‖Â f b‖^2*‖e‖^2:=by
   have:=ϯ (Â f b) e
   rw[←ü,←ô]
   exact ᾰ (by linarith [ê ⟪Â f b,e⟫,Ð (Č (Â f b)) (Č e)]) this
  have K :=Ŀ (Ĕ.mpr p)
  nlinarith [Í ⟪Â f d,e⟫]
 obtain ⟨g,_,H⟩:=ⅈ a M t s
 have F:f ⁻¹' cube n⊆{x:E k | ∀ i:Fin n,|⟪a i,x⟫| ≤ (1/2:ℝ)}:=by
  intro x o;rw[Ϙ] at o;intro i
  dsimp only[a];split_ifs <;> exact o _
 have l :=
  calc
   Ë (Ã M.det)*ð f
    ≤ Ë (Ã M.det)*É {x:E k | ∀ i:Fin n,|⟪a i,x⟫| ≤ 1/2} :=
     á (ŵ F) bot_le
   _=ð g:=H.symm
   _ ≤ ð f:=z g
 have I:Ã M.det ≤ 1:=by
  rw[←ū f,←ň (Ą _)] at l
  have m:=(𝓜 (ϻ f).le).mp l
  nlinarith [ϻ f]
 have J:M.det ≤ 1:=by
  have D:=s.det_pos.le
  nlinarith [ò D,Ą M.det]
 have L:M.det=1+‖Â f d‖^2 - ‖Â f b‖^2 -
   ‖Â f b‖^2*‖Â f d‖^2+⟪Â f b,Â f d⟫^2:=by
  have:=𝕡 (-1:ℝ) 1 (Â f b) (Â f d)
  dsimp only[M];linarith
 linarith
lemma Í8 {n:ℕ} (Y:Fin n→ℝ) (M S:ℝ) (q:ℕ)
  (D:0< M) (F:∀ j,0 ≤ Y j) (z:∀ j,Y j ≤ M)
  (h3:∑ j:Fin n,Y j=S)
  (hlo:(q:ℝ)*M ≤ S) (hhi:S ≤ ((q+1:ℕ):ℝ)*M) :
  ∑ j:Fin n,(Y j)^2 ≤ (q:ℝ)*M^2+(S-(q:ℝ)*M)^2:=by
 let P:Set (Fin n→ℝ):={y | (∀ j,0 ≤ y j∧y j ≤ M)∧∑ j,y j=S}
 have V:𝔾 P:=by
  have I:Ὃ P:=by
   have a:Ὃ {y:Fin n→ℝ | ∀ j,0 ≤ y j∧y j ≤ M}:=by
    have:{y:Fin n→ℝ | ∀ j,0 ≤ y j∧y j ≤ M}=⋂ j,{y | 0 ≤ y j}∩{y | y j ≤ M}:=by
     ext y;simp
    rw[this]
    exact 𝒱 λ j=>(ϣ Ö (ᾱ j)).inter
     (ϣ (ᾱ j) Ö)
   have b:Ὃ {y:Fin n→ℝ | ∑ j,y j=S} :=
    isClosed_eq (by fun_prop) Ö
   exact a.inter b
  have G:𝔧 P:=by
   rw[Ὲ 0]
   refine ⟨M,λ y J=>?_⟩
   rw[ἒ,Ἒ,𝕺 D.le]
   intro j;rw[ã,ą (J.1 j).1];exact (J.1 j).2
  exact 𝔛 I G
 have T:Y∈P:=⟨λ j=>⟨F j,z j⟩,h3⟩
 obtain ⟨y,o,O⟩ :=
  V.exists_isMaxOn ⟨Y,T⟩ (by fun_prop:Ó (λ y:Fin n→ℝ=>∑ j,(y j)^2)).continuousOn
 have W:∀ c d:Fin n,0< y c→ y c< M→0< y d→ y d< M→ c=d:=by
  intro c d v x C w
  by_contra i
  wlog B:y c ≤ y d generalizing c d
  ·exact this d c C w v x (ϑ i) (ὔ B)
  let ε:ℝ:=min (y c) (M-y d)
  have hε:0<ε:=Ύ v (ŀ.mpr w)
  let f:Fin n→ℝ:=Ì5 (Ì5 y c (y c - ε)) d (y d+ε)
  have hN:f∈P:=by
   refine ⟨λ j=>?_,?_⟩
   ·by_cases b:j=d
    ·rw[b];simp only[f,É3]
     exact ⟨by linarith,by linarith [Ῑ (y c) (M-y d)]⟩
    ·by_cases a:j=c
     ·rw[a];simp only[f,𝔈 i,É3]
      exact ⟨by linarith [Ϟ (y c) (M-y d)],by linarith⟩
     ·simp only[f,𝔈 b,𝔈 a];exact o.1 j
   ·have Z:∑ j:Fin n,f j=∑ j:Fin n,y j:=by
     have a:∀ j,f j=y j+(if j=d then ε else 0)-(if j=c then ε else 0):=λ j=>by
      by_cases b:j=d
      ·rw[b];simp[f,ϑ i]
      ·by_cases a:j=c
       ·rw[a];simp[f,i]
       ·simp[f,a,b]
     simp_rw[a,ũ,ę]
     simp
    rw[Z,o.2]
  have hL:∑ j:Fin n,(y j)^2<∑ j:Fin n,(f j)^2:=by
   have hX:∑ j:Fin n,((f j)^2-(y j)^2)=2*ε*(y d-y c)+2*ε^2:=by
    have a:∀ j:Fin n,(f j)^2-(y j)^2 =
      (if j=d then 2*ε*y d+ε^2 else 0) +
      (if j=c then -2*ε*y c+ε^2 else 0):=λ j=>by
     by_cases b:j=d
     ·rw[b];simp[f,ϑ i];ring
     ·by_cases a:j=c
      ·rw[a];simp[f,i];ring
      ·simp[f,a,b]
    simp_rw[a,ę];simp;ring
   rw[←ŀ,←ũ,hX]
   nlinarith
  exact đ.mpr (O hN) hL
 let e:=Ç.filter λ j:Fin n=>y j=M
 let k:=Ç.filter λ j:Fin n=>0< y j∧y j< M
 have hC:k.card ≤ 1:=Ò.card_le_one.mpr λ c a d b=>by
  have K:=(â.mp a).2;have L:=(â.mp b).2
  exact W c d K.1 K.2 L.1 L.2
 have m:∑ j:Fin n,y j=(e.card:ℝ)*M+∑ j∈k,y j:=by
  have a:∀ j:Fin n,y j=(if j∈e then M else 0)+(if j∈k then y j else 0):=λ j=>by
   have u:=(o.1 j).1;have p:=(o.1 j).2
   by_cases g:y j=M
   ·have a:j∈e:=â.mpr ⟨Û j,g⟩
    have b:j ∉ k:=λ h=>(lt_irrefl M) (g ▸ (â.mp h).2.2)
    rw[ğ a,Đ b,Ł,g]
   ·by_cases s:y j=0
    ·have a:j ∉ e:=λ h=>g (â.mp h).2
     have b:j ∉ k:=λ h=>(lt_irrefl (0:ℝ)) (s ▸ (â.mp h).2.1)
     rw[Đ a,Đ b,Ł,s]
    ·have H:0< y j:=ē u (ϑ s)
     have r:y j< M:=ē p g
     have a:j ∉ e:=λ h=>g (â.mp h).2
     have b:j∈k:=â.mpr ⟨Û j,H,r⟩
     rw[Đ a,ğ b,ἦ]
  rw[Ê rfl λ j _=>a j,ę,Ἕ,Ἓ,
   Ἕ,Ἓ,ψ,ἀ]
 have hU:∑ j:Fin n,(y j)^2=(e.card:ℝ)*M^2+∑ j∈k,(y j)^2:=by
  have a:∀ j:Fin n,(y j)^2=(if j∈e then M^2 else 0)+(if j∈k then (y j)^2 else 0):=λ j=>by
   have u:=(o.1 j).1;have p:=(o.1 j).2
   by_cases g:y j=M
   ·have a:j∈e:=â.mpr ⟨Û j,g⟩
    have b:j ∉ k:=λ h=>(lt_irrefl M) (g ▸ (â.mp h).2.2)
    rw[ğ a,Đ b,Ł,g]
   ·by_cases s:y j=0
    ·have a:j ∉ e:=λ h=>g (â.mp h).2
     have b:j ∉ k:=λ h=>(lt_irrefl (0:ℝ)) (s ▸ (â.mp h).2.1)
     rw[Đ a,Đ b,Ł,s,Τ Ν]
    ·have H:0< y j:=ē u (ϑ s)
     have r:y j< M:=ē p g
     have a:j ∉ e:=λ h=>g (â.mp h).2
     have b:j∈k:=â.mpr ⟨Û j,H,r⟩
     rw[Đ a,ğ b,ἦ]
  rw[Ê rfl λ j _=>a j,ę,Ἕ,Ἓ,
   Ἕ,Ἓ,ψ,ἀ]
 have l:∑ j:Fin n,(Y j)^2 ≤ ∑ j:Fin n,(y j)^2:=O T
 rw[hU] at l
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hC with u | a
 ·rw[Ò.card_eq_zero.mp u,Ò.sum_empty,Ł] at m l
  rw[o.2] at m
  have hQ:q ≤ e.card:=by
   have:(q:ℝ) ≤ (e.card:ℝ):=by nlinarith
   exact_mod_cast this
  have kZ:e.card ≤ q+1:=by
   have:(e.card:ℝ) ≤ ((q+1:ℕ):ℝ):=by nlinarith
   exact_mod_cast this
  rcases Nat.eq_or_lt_of_le hQ with rfl | hgt
  ·rw[←m];linarith
  ·have A:e.card=q+1:=by omega
   rw[A] at m l
   push_cast at m l
   nlinarith
 ·obtain ⟨N,t⟩:=Ò.card_eq_one.mp a
  rw[t,Ò.sum_singleton] at m l
  rw[o.2] at m
  have R :=t ▸ Ò.mem_singleton_self N
  have hT :=(â.mp R).2.1
  have hY :=(â.mp R).2.2
  have A:e.card=q:=by
   have U:(e.card:ℝ)*M<((q+1:ℕ):ℝ)*M:=by linarith
   have X:(q:ℝ)*M<((e.card+1:ℕ):ℝ)*M:=by push_cast;linarith
   have h1':e.card< q+1:=by exact_mod_cast Á7 U D.le
   have h2':q< e.card+1:=by exact_mod_cast Á7 X D.le
   omega
  rw[A] at m l
  have hK:y N=S-(q:ℝ)*M:=by linarith
  rw[hK] at l
  exact l
lemma Ï1 {n k q:ℕ} (p:1 ≤ q)
  (c:Fin n→ℝ) (P:Fin n→ Fin n→ℝ)
  (u:∀ i,1/((q+1:ℕ):ℝ) ≤ c i)
  (s:∀ i,c i ≤ 1/(q:ℝ))
  (x:∑ i:Fin n,c i=(k:ℝ))
  (D:∀ i j,P i j=P j i)
  (z:∀ i,P i i=c i)
  (I:∀ i,∑ j:Fin n,(P i j)^2=c i)
  (G:∀ i j,i≠j→|c i-c j| ≤ c i*c j-(P i j)^2) :
  ∑ i:Fin n,(1-(q:ℝ)*c i)*(((q+1:ℕ):ℝ)*c i-1) ≤
   (k:ℝ) - ∑ i:Fin n,∑ j:Fin n,(P i j)^4/(c i*c j):=by
 have t:(0:ℝ)< q:=ø.mpr p
 have b:∀ i,0< c i:=λ i=>ġ (by positivity) (u i)
 have C:∀ i,c i ≤ 1:=λ i=>ĸ (s i) (div_le_one_of_le₀ (by exact_mod_cast p) t.le)
 have y:∀ i j,(P i j)^2 ≤ (c i)^2:=by
  intro i j
  by_cases d:i=j
  ·subst d;rw[z]
  ·have r:=G i j d
   by_cases f:c i ≤ c j
   ·have:=(Ħ.mp r).1
    have:(P i j)^2 ≤ c i*c j+c i-c j:=by linarith
    nlinarith [C i]
   ·push Not at f
    have:=(Ħ.mp r).2
    have:(P i j)^2 ≤ c i*c j-c i+c j:=by linarith
    nlinarith [b i]
 have v:∀ i,∑ j:Fin n,(P i j)^4 ≤ (q:ℝ)*(c i)^4+(c i-(q:ℝ)*(c i)^2)^2:=by
  intro i
  have w:∀ j,(P i j)^4=((P i j)^2)^2:=λ j=>by ring
  simp_rw[w]
  have B:(q:ℝ)*(c i)^2 ≤ c i:=by
   have:(q:ℝ)*c i ≤ 1:=(le_div_iff₀' t).mp (s i)
   nlinarith [b i]
  have F:c i ≤ ((q+1:ℕ):ℝ)*(c i)^2:=by
   have:1 ≤ ((q+1:ℕ):ℝ)*c i:=(div_le_iff₀' (by positivity:(0:ℝ)<(q+1:ℕ))).mp (u i)
   nlinarith [b i]
  have h:=Í8 (λ j=>(P i j)^2) ((c i)^2) (c i) q
   (Ŀ (b i)) (λ j=>Í _) (λ j=>y i j) (I i) B F
  simpa[show ((c i)^2)^2=(c i)^4 by ring] using h
 have J:∑ i:Fin n,∑ j:Fin n,(P i j)^4/(c i*c j) ≤
   ∑ i:Fin n,(c i)^(-2:ℤ)*∑ j:Fin n,(P i j)^4:=by
  have l:∀ i j,(P i j)^4/(c i*c j) ≤ (1/2:ℝ)*(P i j)^4*((c i)^(-2:ℤ)+(c j)^(-2:ℤ)):=by
   intro i j
   have a:=b i;have e:=b j
   have g:0 ≤ (1/c i-1/c j)^2:=Í _
   have A:1/(c i*c j) ≤ (1/2:ℝ)*((c i)^(-2:ℤ)+(c j)^(-2:ℤ)):=by
    rw[zpow_neg,zpow_neg,zpow_two,zpow_two]
    have:1/c i-1/c j=(c j-c i)/(c i*c j):=by field_simp[a.ne',e.ne']
    field_simp[a.ne',e.ne'] at g ⊢
    nlinarith [Í (c i-c j)]
   have m:0 ≤ (P i j)^4:=by positivity
   calc
    (P i j)^4/(c i*c j)=(P i j)^4*(1/(c i*c j)):=by ring
    _ ≤ (P i j)^4*((1/2:ℝ)*((c i)^(-2:ℤ)+(c j)^(-2:ℤ))):=á A m
    _=_:=by ring
  calc
   ∑ i:Fin n,∑ j:Fin n,(P i j)^4/(c i*c j)
    ≤ ∑ i:Fin n,∑ j:Fin n,((1/2:ℝ)*(P i j)^4*(c i)^(-2:ℤ) +
      (1/2:ℝ)*(P i j)^4*(c j)^(-2:ℤ)) :=
     ċ λ i _=>ċ λ j _=>by linarith [l i j]
   _=(∑ i:Fin n,∑ j:Fin n,(1/2:ℝ)*(P i j)^4*(c i)^(-2:ℤ)) +
     (∑ i:Fin n,∑ j:Fin n,(1/2:ℝ)*(P i j)^4*(c j)^(-2:ℤ)):=by
     simp_rw[ę]
   _=∑ i:Fin n,(c i)^(-2:ℤ)*∑ j:Fin n,(P i j)^4:=by
     have H:∑ i:Fin n,∑ j:Fin n,(1/2:ℝ)*(P i j)^4*(c j)^(-2:ℤ) =
       ∑ i:Fin n,∑ j:Fin n,(1/2:ℝ)*(P i j)^4*(c i)^(-2:ℤ):=by
      rw[Κ]
      refine Ê rfl λ i _=>Ê rfl λ j _=>by rw[D j i]
     rw[H,←ę]
     refine Ê rfl λ i _=>?_
     rw[←ę,è]
     refine Ê rfl λ j _=>by ring
 rw[←x]
 calc
  ∑ i:Fin n,(1-(q:ℝ)*c i)*(((q+1:ℕ):ℝ)*c i-1)
   = ∑ i:Fin n,(c i-(c i)^(-2:ℤ)*((q:ℝ)*(c i)^4+(c i-(q:ℝ)*(c i)^2)^2)):=by
    refine Ê rfl λ i _=>?_
    have a:=(b i).ne'
    rw[zpow_neg,zpow_two];push_cast;field_simp[a];ring
  _ ≤ ∑ i:Fin n,(c i-(c i)^(-2:ℤ)*∑ j:Fin n,(P i j)^4):=by
    refine ċ λ i _=>?_
    have o:0 ≤ (c i)^(-2:ℤ):=by rw[zpow_neg,zpow_two];exact Ϯ.mpr (mul_self_nonneg (c i))
    linarith [á (v i) o]
  _=(∑ i:Fin n,c i) - ∑ i:Fin n,(c i)^(-2:ℤ)*∑ j:Fin n,(P i j)^4 :=
    ũ _ _
  _ ≤ (∑ i:Fin n,c i) - ∑ i:Fin n,∑ j:Fin n,(P i j)^4/(c i*c j):=by linarith
def ĭ (q:ℕ) (c:ℝ):ℝ :=
 -c*Æ ((q:ℝ)*c)-(1-(q:ℝ)*c)*Æ (1+1/(q:ℝ))
def ĥ (q:ℕ):ℝ :=
 ((q+1:ℕ):ℝ)*Æ (1+1/(q:ℝ))-1
lemma Ά {f f' : ℝ → ℝ} {a b : ℝ}
    (e : ∀ x ∈ ï a b, Õ f (f' x) x)
    (d : ∀ x ∈ Ĭ a b, 0 ≤ f' x) : 𝔲 f (ï a b) :=
  ⅉ (ℎ a b)
    (λ x c => (e x c).continuousAt.continuousWithinAt)
    (λ x c => (e x (Ὠ c)).differentiableAt.differentiableWithinAt)
    (λ x c => by rw [ℑ] at c; rw [(e x (ᾇ c)).deriv]; exact d x c)
lemma 𝓓 {f f' : ℝ → ℝ} {a b : ℝ}
    (e : ∀ x ∈ ï a b, Õ f (f' x) x)
    (d : ∀ x ∈ Ĭ a b, f' x ≤ 0) : 𝔷 f (ï a b) :=
  Δ (ℎ a b)
    (λ x c => (e x c).continuousAt.continuousWithinAt)
    (λ x c => (e x (Ὠ c)).differentiableAt.differentiableWithinAt)
    (λ x c => by rw [ℑ] at c; rw [(e x (ᾇ c)).deriv]; exact d x c)
lemma 𝓚 {f f' : ℝ → ℝ} {a b : ℝ}
    (l : ∀ x ∈ ï a b, Õ f (f' x) x)
    (v : 0 ≤ f a) (u : 0 ≤ f b) (j : 𝔷 f' (ï a b)) :
    ∀ x ∈ ï a b, 0 ≤ f x := by
  intro x d
  by_contra m; push Not at m
  have k  := ē d.1 λ h => by subst h; linarith
  have i  := ē d.2 λ h => by subst h; linarith
  obtain ⟨p, e, n⟩ := 𝓐 f f' k
    (λ t c => (l t ⟨c.1, c.2.trans d.2⟩).continuousAt.continuousWithinAt)
    (λ t c => l t ⟨c.1.le, c.2.le.trans d.2⟩)
  obtain ⟨o, g, s⟩ := 𝓐 f f' i
    (λ t c => (l t ⟨d.1.trans c.1, c.2⟩).continuousAt.continuousWithinAt)
    (λ t c => l t ⟨d.1.trans c.1.le, c.2.le⟩)
  have q : f' p < 0 := by rw [n]; exact div_neg_of_neg_of_pos (by linarith) (ŀ.mpr k)
  have r : 0 < f' o := by rw [s]; exact î (by linarith) (ŀ.mpr i)
  have := j ⟨e.1.le, e.2.le.trans d.2⟩ ⟨d.1.trans g.1.le, g.2.le⟩ (e.2.le.trans g.1.le)
  linarith
lemma 𝒵 {q : ℕ} (b : (0 : ℝ) < q) {x : ℝ} (a : 0 < x) :
    Õ (ĭ q) (-Æ ((q : ℝ) * x) - 1 + (q : ℝ) * Æ (1 + 1 / (q : ℝ))) x := by
  have d : Õ (λ t : ℝ => -t * Æ ((q : ℝ) * t)) (-Æ ((q : ℝ) * x) - 1) x := by
    have e : Õ (λ t : ℝ => Æ ((q : ℝ) * t)) (1 / x) x :=
      (((ÿ x).const_mul (q : ℝ)).log (Ý b a).ne').congr_deriv
        (by field_simp [b.ne', a.ne'])
    exact ((ÿ x).neg.mul e).congr_deriv (by simp; field_simp [a.ne']; ring)
  have c : Õ (λ t : ℝ => (1 - (q : ℝ) * t) * Æ (1 + 1 / (q : ℝ)))
      (-(q : ℝ) * Æ (1 + 1 / (q : ℝ))) x :=
    (((ě x (1 : ℝ)).sub ((ÿ x).const_mul (q : ℝ))).mul_const _).congr_deriv (by ring)
  exact (d.sub c).congr_deriv (by ring)
lemma 𝕎 {q : ℕ} (l : 1 ≤ q) : ĥ q < 1 / (2 * (q : ℝ)) := by
  have d : (0 : ℝ) < q := ø.mpr l
  let f : ℝ → ℝ := λ t => t * (2 + t) / (2 * (1 + t)) - Æ (1 + t)
  have h : ∀ t ∈ ï (0 : ℝ) (1 / q), Õ f (t ^ 2 / (2 * (1 + t) ^ 2)) t := λ t a => by
    have b : 0 < 1 + t := by linarith [a.1]
    have o : Õ (λ x : ℝ => x * (2 + x)) (2 + 2 * t) t :=
      ((ÿ t).mul ((ě t (2 : ℝ)).add (ÿ t))).congr_deriv (by simp; ring)
    have k : Õ (λ x : ℝ => 2 * (1 + x)) 2 t :=
      (((ě t (1 : ℝ)).add (ÿ t)).const_mul 2).congr_deriv (by ring)
    have m : Õ (λ x : ℝ => Æ (1 + x)) (1 / (1 + t)) t :=
      (((ě t (1 : ℝ)).add (ÿ t)).log b.ne').congr_deriv (by simp)
    exact ((o.div k (by positivity)).sub m).congr_deriv (by field_simp [b.ne']; ring)
  have e : 𝖂 f (ï 0 (1 / q)) :=
    strictMonoOn_of_deriv_pos (ℎ _ _)
      (λ t a => (h t a).continuousAt.continuousWithinAt)
      (λ t a => by
        rw [ℑ] at a
        rw [(h t (ᾇ a)).deriv]
        have : 0 < t := a.1; positivity)
  have c : 0 < f (1 / q) := by
    have := e (𝓛.mpr (by positivity)) (È6.mpr (by positivity)) (by positivity)
    simpa [f] using this
  have g : Æ (1 + 1 / (q : ℝ)) < (2 * (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1)) := by
    have n : (1 / (q : ℝ)) * (2 + 1 / (q : ℝ)) / (2 * (1 + 1 / (q : ℝ))) =
        (2 * (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1)) := by
      field_simp [d.ne', (by linarith : (q : ℝ) + 1 ≠ 0)]
    dsimp only [f] at c; linarith
  have i := ἱ g (by positivity : (0 : ℝ) < ((q + 1 : ℕ) : ℝ))
  have j : ((q + 1 : ℕ) : ℝ) * ((2 * (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1))) - 1 = 1 / (2 * (q : ℝ)) := by
    push_cast; field_simp [d.ne', (by linarith : (q : ℝ) + 1 ≠ 0)]; ring
  unfold ĥ; linarith
lemma Ὂ {q : ℕ} (S : 1 ≤ q) {c : ℝ}
    (G : 1 / ((q + 1 : ℕ) : ℝ) ≤ c) (A : c ≤ 1 / (q : ℝ)) :
    0 ≤ ĭ q c ∧ ĭ q c ≤ ĥ q * ((1 - (q : ℝ) * c) * (((q + 1 : ℕ) : ℝ) * c - 1)) := by
  have d : (0 : ℝ) < q := ø.mpr S
  have j : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  set a : ℝ := 1 / ((q + 1 : ℕ) : ℝ)
  set b : ℝ := 1 / (q : ℝ)
  have f : 0 < a := by positivity
  have w : (q : ℝ) * a = (1 + 1 / (q : ℝ))⁻¹ := by
    dsimp only [a]; push_cast; field_simp [d.ne', (by linarith : (q : ℝ) + 1 ≠ 0)]
  have r : 1 - (q : ℝ) * a = a := by
    dsimp only [a]; push_cast; field_simp [(by linarith : (q : ℝ) + 1 ≠ 0)]; ring
  have s : ĭ q a = 0 := by unfold ĭ; rw [r, w, Ÿ]; ring
  have D : ĭ q b = 0 := by unfold ĭ; dsimp only [b]; rw [ħ d.ne', 𝓻]; ring
  have B : 0 ≤ ĭ q c := 𝓚
    (λ x i => 𝒵 d (f.trans_le i.1))
    s.ge D.ge
    (λ x i y _ H => by
      have := 𝔤 (Ý d (f.trans_le i.1)) (á H d.le)
      linarith)
    c ⟨G, A⟩
  refine ⟨B, ?_⟩
  let h : ℝ → ℝ := λ x => ĥ q * ((1 - (q : ℝ) * x) * (((q + 1 : ℕ) : ℝ) * x - 1)) - ĭ q x
  let z : ℝ → ℝ := λ x =>
    ĥ q * (-(q : ℝ) * (((q + 1 : ℕ) : ℝ) * x - 1) + (1 - (q : ℝ) * x) * ((q + 1 : ℕ) : ℝ)) -
    (-Æ ((q : ℝ) * x) - 1 + (q : ℝ) * Æ (1 + 1 / (q : ℝ)))
  have v : ∀ x, 0 < x → Õ h (z x) x := λ x i => by
    have V : Õ (λ t : ℝ => (1 - (q : ℝ) * t) * (((q + 1 : ℕ) : ℝ) * t - 1))
        (-(q : ℝ) * (((q + 1 : ℕ) : ℝ) * x - 1) + (1 - (q : ℝ) * x) * ((q + 1 : ℕ) : ℝ)) x :=
      (((ě x (1 : ℝ)).sub ((ÿ x).const_mul (q : ℝ))).mul
        (((ÿ x).const_mul ((q + 1 : ℕ) : ℝ)).sub_const 1)).congr_deriv (by simp)
    exact (V.const_mul (ĥ q)).sub (𝒵 d i)
  have p : ∀ x, 0 < x → Õ z (1 / x - 2 * (q : ℝ) * ((q + 1 : ℕ) : ℝ) * ĥ q) x := λ x i => by
    have T : Õ (λ t : ℝ => ĥ q * (-(q : ℝ) * (((q + 1 : ℕ) : ℝ) * t - 1) + (1 - (q : ℝ) * t) * ((q + 1 : ℕ) : ℝ)))
        (-(2 * (q : ℝ) * ((q + 1 : ℕ) : ℝ) * ĥ q)) x := by
      have : (λ t : ℝ => ĥ q * (-(q : ℝ) * (((q + 1 : ℕ) : ℝ) * t - 1) + (1 - (q : ℝ) * t) * ((q + 1 : ℕ) : ℝ))) =
          λ t => -(2 * (q : ℝ) * ((q + 1 : ℕ) : ℝ) * ĥ q) * t + ĥ q * ((q : ℝ) + ((q + 1 : ℕ) : ℝ)) := by
        ext t; ring
      rw [this]; exact (((ÿ x).const_mul _).add_const _).congr_deriv (by ring)
    have W : Õ (λ t : ℝ => -Æ ((q : ℝ) * t) - 1 + (q : ℝ) * Æ (1 + 1 / (q : ℝ)))
        (-(1 / x)) x :=
      (((((ÿ x).const_mul (q : ℝ)).log (Ý d i).ne').neg.sub_const 1).add_const
        ((q : ℝ) * Æ (1 + 1 / (q : ℝ)))).congr_deriv (by field_simp [d.ne', i.ne'])
    exact (T.sub W).congr_deriv (by ring)
  have I : h a = 0 := by dsimp only [h]; rw [s, ħ j.ne']; ring
  have R : h b = 0 := by dsimp only [h]; rw [D, ħ d.ne']; ring
  have M : z a = 0 := by
    dsimp only [z, ĥ]
    rw [ħ j.ne', r, w, Ÿ,
      show a * ((q + 1 : ℕ) : ℝ) = 1 from Å7 j.ne']
    push_cast; ring
  have O : 0 < ĥ q := by
    have := Ã0 (ď.mpr (by positivity : (0 : ℝ) < 1 + 1 / (q : ℝ)))
      (𝔽 (inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) < 1 / q by positivity])))
    rw [Ÿ] at this
    have K : (1 + 1 / (q : ℝ))⁻¹ - 1 = -1 / ((q + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [d.ne', (by linarith : (q : ℝ) + 1 ≠ 0)]; ring
    rw [K] at this
    have F := ἱ (show 1 / ((q + 1 : ℕ) : ℝ) < Æ (1 + 1 / (q : ℝ)) by linarith) j
    rw [ħ j.ne'] at F; unfold ĥ; linarith
  set C : ℝ := 2 * (q : ℝ) * ((q + 1 : ℕ) : ℝ) * ĥ q
  have U : 0 < C := by positivity
  set o : ℝ := 1 / C
  have g : a < o := by
    have X := (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp (𝕎 S)
    dsimp only [a, o, C]
    exact Í4 U (by nlinarith)
  have l : ∀ x ∈ ï a (min o b), 0 ≤ h x := λ x i => by
    have J : 𝔲 z (ï a (min o b)) := Ά
      (λ t e => p t (f.trans_le e.1))
      (λ t e => by
        have P : 0 < t := f.trans e.1
        have L  := e.2.le.trans (Ϟ _ _)
        have : C ≤ 1 / t := by
          have := Ĩ P L; rwa [Å6] at this
        linarith)
    have N  := Ά
      (λ t e => v t (f.trans_le e.1))
      (λ t e => by
        have := J (𝓛.mpr (e.1.le.trans e.2.le)) (ᾇ e) e.1.le
        linarith [M])
    have := N (𝓛.mpr (i.1.trans i.2)) i i.1; linarith [I]
  suffices 0 ≤ h c by dsimp only [h] at this; linarith
  by_cases k : c ≤ min o b
  · exact l c ⟨G, k⟩
  · push Not at k
    have n : o ≤ b := by
      by_contra h; push Not at h; rw [Ţ h.le] at k; linarith
    have u : o ≤ c := by rw [Ť n] at k; exact k.le
    have m  := l o ⟨g.le, 𝔫 ĩ n⟩
    exact 𝓚
      (λ t e => v t (f.trans (g.trans_le e.1)))
      m R.ge
      (𝓓
        (λ t e => p t (f.trans (g.trans_le e.1)))
        (λ t e => by
          have := Ĩ (f.trans g) e.1.le
          rw [Å6] at this; linarith))
      c ⟨u, A⟩
lemma 𝔡 {n k q:ℕ} (_:1 ≤ k) (j:1 ≤ q)
  (p:q*k ≤ n) (t:n<(q+1)*k)
  (c:Fin n→ℝ) (e:∀ i,0< c i) (g:∑ i:Fin n,c i=(k:ℝ)) :
  ∑ i:Fin n,ĭ q (c i) =
   2*(Æ (∏ i:Fin n,(c i)^(-(c i)/2)) -
    Æ (Ã (((q:ℝ)^(k-(n-q*k)))*(((q+1:ℕ):ℝ)^(n-q*k))))):=by
 have a:(0:ℝ)< q:=ø.mpr j
 have h:(0:ℝ)<((q+1:ℕ):ℝ):=by positivity
 have l:Æ (∏ i:Fin n,(c i)^(-(c i)/2)) =
   (1/2:ℝ)*∑ i:Fin n,-(c i*Æ (c i)):=by
  rw[𝓧 (λ i _=>(Ļ (e i) _).ne')]
  rw[è]
  refine Ê rfl λ i _=>?_
  rw[𝓦 (e i)];ring
 have o:2*Æ (Ã (((q:ℝ)^(k-(n-q*k)))*(((q+1:ℕ):ℝ)^(n-q*k)))) =
   (k:ℝ)*Æ q+((n-q*k:ℕ):ℝ)*Æ (1+1/(q:ℝ)):=by
  rw[À2 (by positivity),mul_div_cancel₀ _ (by norm_num:(2:ℝ)≠0),
   ő (Ἂ a _).ne' (Ἂ h _).ne',
   Ὄ,Ὄ]
  have b:Æ (1+1/(q:ℝ))=Æ ((q+1:ℕ):ℝ)-Æ q:=by
   have:1+1/(q:ℝ)=((q+1:ℕ):ℝ)/(q:ℝ):=by push_cast;field_simp[a.ne']
   rw[this,ᾡ h.ne' a.ne']
  rw[b]
  have r:((k-(n-q*k):ℕ):ℝ)=(k:ℝ)-((n-q*k:ℕ):ℝ):=by
   have f:(q+1)*k=q*k+k:=by ring
   have:n-q*k ≤ k:=by omega
   exact Nat.cast_sub this
  rw[r];ring
 rw[mul_sub,l,o]
 unfold ĭ
 have s:∑ i:Fin n,(-c i*Æ ((q:ℝ)*c i)-(1-(q:ℝ)*c i)*Æ (1+1/(q:ℝ))) =
   (∑ i:Fin n,-(c i*Æ (c i)))-(k:ℝ)*Æ q -
    ((n:ℝ)-(q:ℝ)*(k:ℝ))*Æ (1+1/(q:ℝ)):=by
  have d:∀ i:Fin n,-c i*Æ ((q:ℝ)*c i)-(1-(q:ℝ)*c i)*Æ (1+1/(q:ℝ)) =
    -(c i*Æ (c i))-c i*Æ q-(1-(q:ℝ)*c i)*Æ (1+1/(q:ℝ)):=λ i=>by
   rw[ő a.ne' (e i).ne'];ring
  simp_rw[d,ũ,←ĳ,g]
  have b:∑ i:Fin n,(1-(q:ℝ)*c i)=(n:ℝ)-(q:ℝ)*(k:ℝ):=by
   rw[ũ,←è,g];simp
  rw[b]
 rw[s]
 have m:((n-q*k:ℕ):ℝ)=(n:ℝ)-(q:ℝ)*(k:ℝ):=by
  rw[Nat.cast_sub p,Nat.cast_mul]
 rw[m];ring
lemma Ň {k:ℕ} (t:ℝ) (x:Fin k→ℝ) :
  (ŕ (λ _:Fin (k+1)=>ℝ) 0).symm (t,x) =
   Ô (α:=λ _=>ℝ) t x:=by
 ext i;refine Ų ?_ ?_ i
 ·simp[ŕ]
 ·intro j;simp[ŕ]
lemma ℴ {α:Type*} [TopologicalSpace α] {k:ℕ}
  {f:α→ℝ} {g:α→ Fin k→ℝ} (c:Ó f) (b:Ó g) :
  Ó (λ a=>Ô (α:=λ _=>ℝ) (f a) (g a)) :=
 continuous_pi λ i=>by
  refine Ų ?_ ?_ i
  ·simpa only[ἤ] using c
  ·intro j
   have:(λ a=>Ô (α:=λ _=>ℝ) (f a) (g a) j.succ)=λ a=>g a j:=by
    ext a;simp
   rw[this];exact (ᾱ j).comp b
lemma Á2 {α:Type*} [MeasurableSpace α] {k:ℕ}
  {f:α→ℝ} {g:α→ Fin k→ℝ} (c:Į f) (b:Į g) :
  Į (λ a=>Ô (α:=λ _=>ℝ) (f a) (g a)) :=
 measurable_pi_lambda _ λ i=>by
  refine Ų ?_ ?_ i
  ·simpa only[ἤ] using c
  ·intro j
   have:(λ a=>Ô (α:=λ _=>ℝ) (f a) (g a) j.succ)=λ a=>g a j:=by
    ext a;simp
   rw[this];exact (ῇ j).comp b
lemma 𝕙 {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f:E→ F} {f' b:E →L[ℝ] F} {x:E}
  (h:Ρ f f' x) (a:f'=b):Ρ f b x:=a ▸ h
structure Ā (ρ:ℝ→ℝ):Prop where
 cont:Ó ρ
 pos:∀ x,0<ρ x
 int:Ø ρ
 mass:∫ x:ℝ,ρ x=1
def æ (ρ:ℝ→ℝ) (x:ℝ):ℝ :=
 ∫ t in ϕ x,ρ t
lemma È2 {ρ:ℝ→ℝ} (b:Ā ρ) (x:ℝ) :
  æ ρ x=æ ρ 0+∫ t in (0:ℝ)..x,ρ t:=by
 unfold æ
 by_cases a:0 ≤ x
 ·rw[Ἠ a,
   ←𝓬 (Õ5 ĩ) Ä3
    b.int.integrableOn b.int.integrableOn,Ó4 a]
 ·push Not at a
  rw[intervalIntegral.integral_symm,Ἠ a.le]
  have c:∫ t in ϕ (0:ℝ),ρ t =
    (∫ t in ϕ x,ρ t)+∫ t in Ì2 x 0,ρ t:=by
   rw[←𝓬 (Õ5 ĩ) Ä3
    b.int.integrableOn b.int.integrableOn,Ó4 a.le]
  linarith
lemma ῗ {ρ:ℝ→ℝ} (a:Ā ρ) (x:ℝ) :
  Õ (æ ρ) (ρ x) x:=by
 have b :=
  funext (È2 a)
 rw[b]
 have c:=intervalIntegral.integral_hasDerivAt_right
  (a.cont.intervalIntegrable 0 x)
  (a.cont.stronglyMeasurableAtFilter _ _)
  a.cont.continuousAt
 exact Ņ (c.const_add (æ ρ 0)) (by ext t;rfl)
lemma 𝒷 {ρ:ℝ→ℝ} (a:Ā ρ):Ó (æ ρ) :=
 Ὦ.mpr λ x=>(ῗ a x).continuousAt
lemma ϛ {ρ:ℝ→ℝ} (a:Ā ρ):StrictMono (æ ρ) :=
 strictMono_of_deriv_pos λ x=>by rw[(ῗ a x).deriv];exact a.pos x
lemma Ë8 {ρ:ℝ→ℝ} (b:Ā ρ) :
  ñ (æ ρ) atTop (𝓝 1):=by
 rw[←b.mass]
 have a:æ ρ=λ x=>∫ t:ℝ,(ϕ x).indicator ρ t:=by
  ext x;unfold æ;rw[Ϲ Ἰ]
 rw[a]
 refine Í0 (λ t=>‖ρ t‖)
  (Ú λ x=>(b.cont.measurable.indicator Ἰ).aestronglyMeasurable)
  (Ú λ x=>Ú λ t=>Â9 _ _)
  b.int.norm
  (Ú λ t=>?_)
 refine ἵ.congr' ?_
 filter_upwards [Â4 t] with x hx
 exact (Ŋ (Set.mem_Iic.mpr hx) ρ).symm
lemma Ë9 {ρ:ℝ→ℝ} (b:Ā ρ) :
  ñ (æ ρ) atBot (𝓝 0):=by
 have a:æ ρ=λ x=>∫ t:ℝ,(ϕ x).indicator ρ t:=by
  ext x;unfold æ;rw[Ϲ Ἰ]
 rw[a,←integral_zero ℝ ℝ]
 refine Í0 (λ t=>‖ρ t‖)
  (Ú λ x=>(b.cont.measurable.indicator Ἰ).aestronglyMeasurable)
  (Ú λ x=>Ú λ t=>Â9 _ _)
  b.int.norm
  (Ú λ t=>?_)
 refine ἵ.congr' ?_
 filter_upwards [Ö8 t] with x hx
 exact (ŧ (Set.mem_Iic.not.mpr (not_le.mpr hx)) ρ).symm
lemma š {ρ:ℝ→ℝ} (a:Ā ρ) (x:ℝ) :
  æ ρ x∈Ĭ (0:ℝ) 1:=by
 have e:=(ϛ a).monotone
 constructor
 ·have b:æ ρ (x-1)< æ ρ x:=(ϛ a) (by linarith)
  have d:0 ≤  æ ρ (x-1):=by
   unfold æ;exact setIntegral_nonneg Ἰ λ t _=>(a.pos t).le
  linarith
 ·have b:æ ρ x< æ ρ (x+1):=(ϛ a) (by linarith)
  have c:æ ρ (x+1) ≤ 1:=by
   rw[←a.mass];unfold æ
   exact 𝕽 a.int (Ú λ t=>(a.pos t).le)
  linarith
lemma 𝕹 {ρ:ℝ→ℝ} (c:Ā ρ) {p:ℝ} (j:p∈Ĭ (0:ℝ) 1) :
  ∃ x:ℝ,æ ρ x=p:=by
 have k:=(Ë9 c).eventually (ὑ j.1)
 have i:=(Ë8 c).eventually (Ὅ j.2)
 rw[Filter.eventually_atBot] at k
 rw[Filter.eventually_atTop] at i
 obtain ⟨a,n⟩:=k
 obtain ⟨b,l⟩:=i
 let f:=min a b
 let h:=max a b
 have g:æ ρ f< p:=n f (Ϟ _ _)
 have d:p< æ ρ h:=l h (ἢ _ _)
 have e:f ≤ h:=ĸ (Ϟ _ _) (ĵ _ _)
 obtain ⟨x,_,m⟩:=intermediate_value_Icc e (𝒷 c).continuousOn ⟨g.le,d.le⟩
 exact ⟨x,m⟩
open Classical in
def ō (ρ:ℝ→ℝ) (p:ℝ):ℝ :=
 if h:∃ x:ℝ,æ ρ x=p then ᾐ h else 0
lemma ὣ {ρ:ℝ→ℝ} (b:Ā ρ) {p:ℝ} (c:p∈Ĭ (0:ℝ) 1) :
  æ ρ (ō ρ p)=p:=by
 have a :=𝕹 b c
 unfold ō;rw[dif_pos a]
 exact Ὺ a
lemma Ἄ {ρ:ℝ→ℝ} (a:Ā ρ) (x:ℝ) :
  ō ρ (æ ρ x)=x :=
 (ϛ a).injective
  (ὣ a (š a x))
lemma Ἃ {ρ:ℝ→ℝ} (b:Ā ρ) :
  𝖂 (ō ρ) (Ĭ 0 1):=by
 intro p f q d e
 by_contra a;push Not at a
 have c :=
  (ϛ b).monotone a
 rw[ὣ b f,ὣ b d] at c
 linarith
lemma Ê5 {ρ:ℝ→ℝ} (b:Ā ρ) {p:ℝ} (j:p∈Ĭ (0:ℝ) 1) :
  ῷ (ō ρ) p:=by
 rw[𝕭]
 intro ε m
 let a:=ō ρ p
 have c:æ ρ a=p:=ὣ b j
 have f:æ ρ (a - ε)< p:=c ▸ (ϛ b) (by linarith)
 have e:p< æ ρ (a+ε):=c ▸ (ϛ b) (by linarith)
 let δ:=min (p-æ ρ (a - ε)) (æ ρ (a+ε)-p)
 have k :=Ύ (ŀ.mpr f) (ŀ.mpr e)
 refine ⟨δ,k,λ q d=>?_⟩
 rw[𝓼] at d ⊢
 have h:æ ρ (a - ε)< q:=by linarith [(ķ.mp d).1,Ϟ (p-æ ρ (a - ε)) (æ ρ (a+ε)-p)]
 have g:q< æ ρ (a+ε):=by linarith [(ķ.mp d).2,Ῑ (p-æ ρ (a - ε)) (æ ρ (a+ε)-p)]
 have i:q∈Ĭ (0:ℝ) 1 :=
  ⟨ὡ (š b (a - ε)).1 h,ὡ g (š b (a+ε)).2⟩
 have n:a - ε<ō ρ q:=by
  rw[←Ἄ b (a - ε)]
  exact Ἃ b (š b (a - ε)) i h
 have l:ō ρ q< a+ε:=by
  rw[←Ἄ b (a+ε)]
  exact Ἃ b i (š b (a+ε)) g
 rw[ķ];constructor <;> linarith
lemma 𝔜 {ρ:ℝ→ℝ} (a:Ā ρ) {p:ℝ} (b:p∈Ĭ (0:ℝ) 1) :
  Õ (ō ρ) (ρ (ō ρ p))⁻¹ p:=by
 refine (ῗ a (ō ρ p)).of_local_left_inverse
  (Ê5 a b) (a.pos _).ne' ?_
 filter_upwards [Ioo_mem_nhds b.1 b.2] with q hq
 exact ὣ a hq
lemma Ê8 {ρ:ℝ→ℝ} (b:Ā ρ) :
  ñ (ō ρ) (𝓝[<] 1) atTop:=by
 rw[tendsto_atTop]
 intro M
 have a:=š b M
 filter_upwards [Ioo_mem_nhdsLT a.2] with p hp
 have c:p∈Ĭ (0:ℝ) 1:=⟨ὡ a.1 hp.1,hp.2⟩
 rw[←Ἄ b M]
 exact (Ἃ b a c hp.1).le
lemma Ê2 {ρ:ℝ→ℝ} (b:Ā ρ) :
  ñ (ō ρ) (𝓝[>] 0) atBot:=by
 rw[tendsto_atBot]
 intro M
 have a:=š b M
 filter_upwards [ⅅ a.1] with p hp
 have c:p∈Ĭ (0:ℝ) 1:=⟨hp.1,ὡ hp.2 a.2⟩
 rw[←Ἄ b M]
 exact (Ἃ b c a hp.2).le
def œ (ρ₁ ρ₂:ℝ→ℝ) (x:ℝ):ℝ :=
 ō ρ₂ (æ ρ₁ x)
lemma Ὶ {ρ₁ ρ₂:ℝ→ℝ} (b:Ā ρ₁) (c:Ā ρ₂) :
  StrictMono (œ ρ₁ ρ₂):=λ x y a =>
 Ἃ c (š b x) (š b y)
  (ϛ b a)
lemma 𝕱 {ρ₁ ρ₂:ℝ→ℝ} (c:Ā ρ₁) (a:Ā ρ₂) :
  Set.range (œ ρ₁ ρ₂)=Ć:=by
 ext y;simp only[Set.mem_range,Á1,iff_true]
 obtain ⟨x,b⟩:=𝕹 c (š a y)
 exact ⟨x,by unfold œ;rw[b,Ἄ a]⟩
lemma ὴ {ρ₁ ρ₂:ℝ→ℝ} (a:Ā ρ₁) (c:Ā ρ₂) (x:ℝ) :
  Õ (œ ρ₁ ρ₂) (ρ₁ x / ρ₂ (œ ρ₁ ρ₂ x)) x:=by
 have d:=ῗ a x
 have b:=𝔜 c (š a x)
 exact Ņ (ņ (b.comp x d) (by unfold œ;rw[div_eq_inv_mul]))
  (by ext t;rfl)
lemma 𝔗 {ρ₁ ρ₂:ℝ→ℝ} (b:Ā ρ₁) (a:Ā ρ₂)
  (g:ℝ→ℝ≥0∞) :
  ∫⁻ y:ℝ,g y*Ë (ρ₂ y) =
   ∫⁻ x:ℝ,g (œ ρ₁ ρ₂ x)*Ë (ρ₁ x):=by
 let T:=œ ρ₁ ρ₂
 have e:T '' Ć=Ć:=by rw[Set.image_univ];exact 𝕱 b a
 have c:∀ x∈(Ć:Set ℝ),
   HasFDerivWithinAt T (τ (1:ℝ →L[ℝ] ℝ) (ρ₁ x / ρ₂ (T x))) Ć x :=
  λ x _=>(ὴ b a x).hasFDerivAt.hasFDerivWithinAt
 have d:=𝒜 É Œ.univ
  c (Ὶ b a).injective.injOn (λ y=>g y*Ë (ρ₂ y))
 rw[e,ᾀ] at d
 rw[d]
 refine ᾠ λ x=>?_
 have h:(τ (1:ℝ →L[ℝ] ℝ) (ρ₁ x / ρ₂ (T x))).det=ρ₁ x / ρ₂ (T x):=by
  have f:(τ (1:ℝ →L[ℝ] ℝ) (ρ₁ x / ρ₂ (T x))).toLinearMap =
    (ρ₁ x / ρ₂ (T x)) • ϩ.id:=by ext;simp[ú]
  change ᾳ (τ (1:ℝ →L[ℝ] ℝ) (ρ₁ x / ρ₂ (T x))).toLinearMap=_
  rw[f,À5,Module.finrank_self,pow_one,À9,ç]
 rw[h,à (î (b.pos x) (a.pos (T x)))]
 rw[ΰ,←ň (î (b.pos x) (a.pos (T x))).le,
  𝓉 _ (a.pos (T x)).ne']
lemma Î1 {ρ₁ ρ₂:ℝ→ℝ} (b:Ā ρ₁) (a:Ā ρ₂)
  (g:ℝ→ℝ) :
  ∫ y:ℝ,g y*ρ₂ y=∫ x:ℝ,g (œ ρ₁ ρ₂ x)*ρ₁ x:=by
 let T:=œ ρ₁ ρ₂
 have e:T '' Ć=Ć:=by rw[Set.image_univ];exact 𝕱 b a
 have c:∀ x∈(Ć:Set ℝ),
   HasFDerivWithinAt T (τ (1:ℝ →L[ℝ] ℝ) (ρ₁ x / ρ₂ (T x))) Ć x :=
  λ x _=>(ὴ b a x).hasFDerivAt.hasFDerivWithinAt
 have d:=Ç5 É Œ.univ
  c (Ὶ b a).injective.injOn (λ y=>g y*ρ₂ y)
 rw[e,ᾀ] at d
 rw[d]
 refine Ὀ (Ú λ x=>?_)
 have h:(τ (1:ℝ →L[ℝ] ℝ) (ρ₁ x / ρ₂ (T x))).det=ρ₁ x / ρ₂ (T x):=by
  have f:(τ (1:ℝ →L[ℝ] ℝ) (ρ₁ x / ρ₂ (T x))).toLinearMap =
    (ρ₁ x / ρ₂ (T x)) • ϩ.id:=by ext;simp[ú]
  change ᾳ (τ (1:ℝ →L[ℝ] ℝ) (ρ₁ x / ρ₂ (T x))).toLinearMap=_
  rw[f,À5,Module.finrank_self,pow_one,À9,ç]
 dsimp only
 rw[h,à (î (b.pos x) (a.pos (T x))),ó]
 dsimp only[T]
 field_simp[(a.pos (œ ρ₁ ρ₂ x)).ne']
lemma Ģ:Ó Å:=by
 unfold Å;fun_prop
lemma 𝕸 (x:ℝ):Å (-x)=Å x:=by
 unfold Å;simp
lemma 𝕊 (x:ℝ):Å x ≤ Å 0:=by
 unfold Å
 refine á ?_ (by positivity)
 rw[ů];nlinarith [Í x]
lemma 𝕍 (x:ℝ):Õ Å (-x*Å x) x:=by
 unfold Å
 have a:Õ (λ t:ℝ=>-(t^2)/2) (-x) x :=
  Ņ (ņ (((Χ 2 x).neg).div_const 2) (by ring)) (by ext t;rfl)
 have b:=(ύ (-(x^2)/2)).comp x a
 exact Ņ (ņ (b.const_mul (Ã (2*Ä))⁻¹) (by ring)) (by ext t;rfl)
lemma Ŧ:Ø Å:=by
 unfold Å
 have h:=Å (b:=(1/2:ℝ)) (by norm_num)
 have a:(λ x:ℝ=>(Ã (2*Ä))⁻¹*Á (-(x^2)/2)) =
   λ x=>(Ã (2*Ä))⁻¹*Á (-(1/2:ℝ)*x^2):=by
  ext x;congr 2;ring
 rw[a];exact h.const_mul _
lemma Ş:Ā Å :=
 ⟨Ģ,å,Ŧ,Ἥ⟩
lemma 𝒦:Ø (λ x:ℝ=>x^2*Å x):=by
 have c :=
  (Å (b:=(1/4:ℝ)) (by norm_num)).const_mul 4
 refine c.mono' ((𝔃 2).mul Ģ).aestronglyMeasurable
  (Ú λ x=>?_)
 rw[ã,ą (Ð (Í x) (å x).le)]
 unfold Å
 have g:(Ã (2*Ä))⁻¹ ≤ 1:=by
  have a:(1:ℝ) ≤ 2*Ä:=by linarith [Æ9]
  have hs:1 ≤ Ã (2*Ä):=by rw[←ᾦ];exact 𝓘 a
  exact inv_le_one_of_one_le₀ hs
 have f:x^2*Á (-(x^2)/2) ≤ 4*Á (-(1/4:ℝ)*x^2):=by
  have h:x^2/4 ≤ Á (x^2/4):=by linarith [ὼ (x^2/4)]
  have d:Á (-(x^2)/2)=Á (-(1/4:ℝ)*x^2)*Á (-(x^2/4)):=by
   rw[←Ř];congr 1;ring
  rw[d]
  have e:x^2*Á (-(x^2/4)) ≤ 4:=by
   rw[Ç3,mul_inv_le_iff₀ (ë _)];linarith
  calc
   x^2*(Á (-(1/4:ℝ)*x^2)*Á (-(x^2/4)))
    = (x^2*Á (-(x^2/4)))*Á (-(1/4:ℝ)*x^2):=by ring
   _ ≤ 4*Á (-(1/4:ℝ)*x^2):=ĺ e (ë _).le
 calc
  x^2*((Ã (2*Ä))⁻¹*Á (-(x^2)/2))
   = (Ã (2*Ä))⁻¹*(x^2*Á (-(x^2)/2)):=by ring
  _ ≤ 1*(4*Á (-(1/4:ℝ)*x^2)) :=
    Ă g f (Ð (Í x) (ë _).le) Ź
  _=4*Á (-(1/4:ℝ)*x^2):=þ _
def ŭ (x:ℝ):ℝ:=æ Å x
def ῧ (p:ℝ):ℝ:=ō Å p
lemma Ñ3 (x:ℝ):ŭ (-x)=1-ŭ x:=by
 have e:∫ t in ϕ (-x),Å t=∫ t in Ἢ x,Å t:=by
  have c:ϕ (-x)=(λ t:ℝ=>-t) ⁻¹' Ἢ x:=by ext t;simp
  rw[c,←Ϲ (measurableSet_Ici.preimage measurable_neg)]
  have a:(λ t:ℝ=>((λ s:ℝ=>-s) ⁻¹' Ἢ x).indicator Å t) =
    λ t=>(Ἢ x).indicator Å (-t):=by
   ext t;by_cases b:-t∈Ἢ x
   ·simp only[𝓂,Ϻ,b,↓ė,𝕸]
   ·simp only[𝓂,Ϻ,b,↓ė]
  rw[a,integral_neg_eq_self (λ t=>(Ἢ x).indicator Å t),
   Ϲ measurableSet_Ici]
 have d:(∫ t in ϕ x,Å t)+(∫ t in Ἢ x,Å t)=1:=by
  rw[←setIntegral_congr_set Ioi_ae_eq_Ici,
   ←𝓬 (Set.Iic_disjoint_Ioi ĩ) ἠ
    Ŧ.integrableOn Ŧ.integrableOn,
   Set.Iic_union_Ioi,setIntegral_univ,Ἥ]
 unfold ŭ æ;linarith
lemma Ð5:ŭ 0=1/2:=by
 have:=Ñ3 0;simp at this;linarith
lemma Í9:ῧ (1/2)=0:=by
 unfold ῧ;rw[←Ð5]
 exact Ἄ Ş 0
def Ï (r s:ℝ):ℝ :=
 ῧ ((s+r)/(2*r))
def ģ (r s:ℝ):ℝ :=
 (2*r*Å (Ï r s))⁻¹
lemma 𝕥 {r:ℝ} (a:0< r):Ï r 0=0:=by
 unfold Ï
 have b:(0+r)/(2*r)=1/2:=by field_simp[a.ne'];ring
 rw[b,Í9]
lemma ὢ {r:ℝ} (h:0< r) :
  𝖂 (Ï r) (Ĭ (-r) r):=by
 intro g a e b f
 have d:(g+r)/(2*r)∈Ĭ (0:ℝ) 1 :=
  ⟨î (by linarith [a.1]) (by positivity),(ϡ (by positivity)).mpr (by linarith [a.2])⟩
 have c:(e+r)/(2*r)∈Ĭ (0:ℝ) 1 :=
  ⟨î (by linarith [b.1]) (by positivity),(ϡ (by positivity)).mpr (by linarith [b.2])⟩
 exact Ἃ Ş d c
  (div_lt_div_of_pos_right (by linarith) (by positivity))
lemma 𝔔 {r s:ℝ} (b:0< r) (hs:|s| < r) :
  0 ≤ Ï r s*s:=by
 rcases ῴ 0 s with e | e
 ·rcases ś e with rfl | a
  ·simp
  ·have d:0<Ï r s:=by
    rw[←𝕥 b]
    exact ὢ b ⟨by linarith,b⟩ (ķ.mp hs) a
   exact Ð d.le a.le
 ·rcases ś e with rfl | c
  ·simp
  ·have f:Ï r s<0:=by
    rw[←𝕥 b]
    exact ὢ b (ķ.mp hs) ⟨by linarith,b⟩ c
   nlinarith
lemma 𝒯 {r s:ℝ} (c:0< r) (hs:|s| < r) :
  Õ (Ï r) (ģ r s) s:=by
 have b:(s+r)/(2*r)∈Ĭ (0:ℝ) 1:=by
  rw[ķ] at hs
  exact ⟨î (by linarith) (by positivity),(ϡ (by positivity)).mpr (by linarith)⟩
 have d :=
  Ņ (((ἥ s).add_const r).div_const (2*r)) (by ext t;rfl)
 have a:=𝔜 Ş b
 refine Ņ (ņ (a.comp s d) ?_) (by ext t;rfl)
 unfold ģ Ï ῧ
 field_simp[c.ne',(å _).ne']
lemma 𝒲 {r s:ℝ} (a:0< r):0<ģ r s:=by
 unfold ģ;exact ď.mpr (Ý (by positivity) (å _))
lemma Ç9 {r s:ℝ} (a:0< r) :
  Å (Ï r s)*ģ r s=1/(2*r):=by
 unfold ģ
 field_simp[a.ne',(å _).ne']
lemma 𝔉 {r:ℝ} (c:0< r) :
  ñ (Ï r) (𝓝[<] r) atTop:=by
 have b:ñ (λ s:ℝ=>(s+r)/(2*r)) (𝓝[<] r) (𝓝[<] 1):=by
  refine 𝓺 _ ?_ ?_
  ·have d:Ó (λ s:ℝ=>(s+r)/(2*r)):=by fun_prop
   have a:(r+r)/(2*r)=1:=by field_simp[c.ne'];ring
   exact a ▸ (d.tendsto r).mono_left ᾄ
  ·filter_upwards [Ί] with s hs
   exact (ϡ (by positivity:(0:ℝ)<2*r)).mpr (by linarith [show s< r from hs])
 exact (Ê8 Ş).comp b
lemma 𝔐 {r:ℝ} (d:0< r) :
  ñ (Ï r) (𝓝[>] (-r)) atBot:=by
 have b:ñ (λ s:ℝ=>(s+r)/(2*r)) (𝓝[>] (-r)) (𝓝[>] 0):=by
  refine 𝓺 _ ?_ ?_
  ·have c:Ó (λ s:ℝ=>(s+r)/(2*r)):=by fun_prop
   have a:(-r+r)/(2*r)=0:=by simp
   exact a ▸ (c.tendsto (-r)).mono_left ᾄ
  ·filter_upwards [Ί] with s hs
   exact î (by linarith [show -r< s from hs]) (by positivity:(0:ℝ)<2*r)
 exact (Ê2 Ş).comp b
def ĝ (r s:ℝ):ℝ :=
 2*r*(Å 0-if |s| < r then Å (Ï r s) else 0)
lemma 𝒰 {r s:ℝ} (d:0< r) (hs:|s| < r) :
  Õ (ĝ r) (Ï r s) s:=by
 have e:ĝ r =ᶠ[𝓝 s] λ t=>2*r*(Å 0-Å (Ï r t)):=by
  have f:Ὗ {t:ℝ | |t| < r}:=Ϭ ϵ Ö
  filter_upwards [f.mem_nhds hs] with t ht
  unfold ĝ;rw[ğ ht]
 have a:=(𝕍 (Ï r s)).comp s (𝒯 d hs)
 have c:=((ě s (Å 0)).sub a).const_mul (2*r)
 have b:Õ (λ t=>2*r*(Å 0-Å (Ï r t)))
   (Ï r s) s:=by
  refine Ņ (ņ c ?_) (by ext t;rfl)
  have g:=Ç9 d (s:=s)
  calc
   2*r*(0 - -(Ï r s)*Å (Ï r s)*ģ r s)
    = 2*r*Ï r s*(Å (Ï r s)*ģ r s):=by ring
   _=2*r*Ï r s*(1/(2*r)):=by rw[g]
   _=Ï r s:=by field_simp[d.ne']
 exact b.congr_of_eventuallyEq e
lemma Ì0 {r:ℝ} (c:0< r):Ó (ĝ r):=by
 have l:ñ Å atTop (𝓝 0):=by
  unfold Å
  have k:ñ (λ x:ℝ=>-(x^2)/2) atTop atBot:=by
   rw[tendsto_atBot];intro M
   filter_upwards [Â4 (max 1 (2 * |M|))] with x hx
   have k :=ĸ (ĵ _ _) hx
   have q :=ĸ (ἢ _ _) hx
   have p:x ≤ x^2:=by nlinarith
   linarith [le_abs_self M,neg_le_abs M]
  simpa using (Æ5.comp k).const_mul (Ã (2*Ä))⁻¹
 have o:ñ Å atBot (𝓝 0):=by
  have i :=funext λ x=>(𝕸 x).symm
  rw[i];exact l.comp Æ0
 rw[Ὦ]
 intro s
 by_cases d:|s| < r
 ·exact (𝒰 c d).continuousAt
 ·by_cases e:r < |s|
  ·have a:ĝ r =ᶠ[𝓝 s] λ _=>2*r*Å 0:=by
    have m:Ὗ {t:ℝ | r < |t|}:=Ϭ Ö ϵ
    filter_upwards [m.mem_nhds e] with t ht
    unfold ĝ;rw[Đ (đ.mpr ht.le),Υ]
   exact (𝖙 (y:=2*r*Å 0)).congr a.symm
  ·have n :=Ŕ (đ.mp e) (đ.mp d)
   rw[continuousAt_iff_continuous_left_right]
   rcases 𝔰 n with hs | hs
   ·rw[hs]
    constructor
    ·have g:ñ (λ t=>if |t| < r then Å (Ï r t) else 0) (𝓝[<] r) (𝓝 0):=by
      have a:(λ t=>if |t| < r then Å (Ï r t) else 0) =ᶠ[𝓝[<] r]
        λ t=>Å (Ï r t):=by
       filter_upwards [Ioo_mem_nhdsLT (show -r< r by linarith)] with t ht
       rw[ğ (ķ.mpr ht)]
      exact (l.comp (𝔉 c)).congr' a.symm
     have j:ĝ r r=2*r*(Å 0-0):=by
      unfold ĝ;rw[Đ (by simp[à c])]
     rw[ContinuousWithinAt]
     have h:ñ (ĝ r) (𝓝[<] r) (𝓝 (ĝ r r)):=by
      rw[j];exact ((ἵ.sub g).const_mul (2*r))
     have f:𝓝[≤] r=𝓝[<] r ⊔ pure r:=by
      rw[←nhdsWithin_singleton,←nhdsWithin_union]
      congr 1;ext t;simp[le_iff_lt_or_eq]
     rw[f]
     exact h.sup (tendsto_pure_nhds _ _)
    ·have a:ĝ r =ᶠ[𝓝[≥] r] λ _=>2*r*Å 0:=by
      filter_upwards [Ί] with t ht
      unfold ĝ
      have b :=ĸ (Ã4.mp ht) (le_abs_self t)
      rw[Đ (đ.mpr b),Υ]
     exact Õ2.congr_of_eventuallyEq a (by unfold ĝ;simp[à c])
   ·rw[hs]
    constructor
    ·have a:ĝ r =ᶠ[𝓝[≤] (-r)] λ _=>2*r*Å 0:=by
      filter_upwards [Ί] with t ht
      unfold ĝ
      have b:r ≤ |t|:=by have:=Set.mem_Iic.mp ht;rw[ϫ (by linarith)];linarith
      rw[Đ (đ.mpr b),Υ]
     exact Õ2.congr_of_eventuallyEq a (by unfold ĝ;simp[à c])
    ·have g:ñ (λ t=>if |t| < r then Å (Ï r t) else 0) (𝓝[>] (-r)) (𝓝 0):=by
      have a:(λ t=>if |t| < r then Å (Ï r t) else 0) =ᶠ[𝓝[>] (-r)]
        λ t=>Å (Ï r t):=by
       filter_upwards [ⅅ (show -r< r by linarith)] with t ht
       rw[ğ (ķ.mpr ht)]
      exact (o.comp (𝔐 c)).congr' a.symm
     have j:ĝ r (-r)=2*r*(Å 0-0):=by
      unfold ĝ;rw[Đ (by simp[à c])]
     rw[ContinuousWithinAt]
     have h:ñ (ĝ r) (𝓝[>] (-r)) (𝓝 (ĝ r (-r))):=by
      rw[j];exact ((ἵ.sub g).const_mul (2*r))
     have f:𝓝[≥] (-r)=𝓝[>] (-r) ⊔ pure (-r):=by
      rw[←nhdsWithin_singleton,←nhdsWithin_union]
      congr 1;ext t;simp[le_iff_lt_or_eq,eq_comm]
     rw[f]
     exact h.sup (tendsto_pure_nhds _ _)
def Ì (k:ℕ) (x:Fin k→ℝ):ℝ :=
 ∏ j:Fin k,Å (x j)
def È {k:ℕ} (x:E k):ℝ :=
 Ì k (x:Fin k→ℝ)
lemma Ė (k:ℕ) (x:Fin k→ℝ):0<Ì k x :=
 ϲ λ j _=>å (x j)
lemma Ě {k:ℕ} (x:E k):0<È x :=
 Ė k _
lemma κ (k:ℕ):Ó (Ì k) :=
 𝒸 _ λ j _=>Ģ.comp (ᾱ j)
lemma Ἣ {k:ℕ}:Ó (@È k) :=
 (κ k).comp (𝕿 2 (λ _:Fin k=>ℝ))
lemma Ï6 (k:ℕ) (x:Fin k→ℝ) :
  Ì k x=(Ã (2*Ä))⁻¹^k*Á (-(∑ j:Fin k,(x j)^2)/2):=by
 unfold Ì Å
 rw[Ì3,ᾂ,ῖ,Θ,←Real.exp_sum]
 congr 2;rw[←K,Ò.sum_div]
lemma ῡ {k:ℕ} (x:E k) :
  È x=(Ã (2*Ä))⁻¹^k*Á (-(‖x‖^2)/2):=by
 unfold È
 rw[Ï6,ĕ]
lemma 𝕒 {k:ℕ} (U:E k ≃ₗᵢ[ℝ] E k) (x:E k) :
  È (U x)=È x:=by
 rw[ῡ,ῡ,U.norm_map]
lemma Ŗ (k:ℕ) (t:ℝ) (x:Fin k→ℝ) :
  Ì (k+1) (Ô t x)=Å t*Ì k x:=by
 unfold Ì;rw[Fin.prod_univ_succ];simp
lemma Ὤ (k:ℕ):Ø (Ì k):=by
 induction k with
 | zero =>
  have:Ì 0=λ _=>1:=by ext x;simp[Ì]
  rw[this];exact integrable_const 1
 | succ k ih =>
  let e:=ŕ (λ _:Fin (k+1)=>ℝ) 0
  have a :=
   ϙ (λ _:Fin (k+1)=>ℝ) 0
  rw[←a.symm.integrable_comp_emb e.symm.measurableEmbedding]
  have b:Ì (k+1) ∘ e.symm=λ p:ℝ × (Fin k→ℝ)=>Å p.1*Ì k p.2:=by
   ext ⟨t,x⟩;dsimp only[Ϥ,e];rw[Ň];exact Ŗ k t x
  rw[b]
  exact Ŧ.mul_prod ih
lemma 𝒻 (k:ℕ):∫ x:Fin k→ℝ,Ì k x=1:=by
 induction k with
 | zero =>
  have:Ì 0=λ _=>1:=by ext x;simp[Ì]
  have c:(É:Ĉ (Fin 0→ℝ)) Ć=1:=by
   change ᾶ (λ _:Fin 0=>(É:Ĉ ℝ)) Ć=1
   rw[𝖔];simp
  rw[this,𝔪,ó,ç,ὺ,c];simp
 | succ k ih =>
  let e:=ŕ (λ _:Fin (k+1)=>ℝ) 0
  have a:ⅇ e É (É.prod É) :=
   ϙ (λ _:Fin (k+1)=>ℝ) 0
  rw[←a.symm.integral_comp e.symm.measurableEmbedding (Ì (k+1))]
  have b:(λ p:ℝ × (Fin k→ℝ)=>Ì (k+1) (e.symm p)) =
    λ p=>Å p.1*Ì k p.2:=by
   ext ⟨t,x⟩;dsimp only[e];rw[Ň];exact Ŗ k t x
  rw[b,𝖞,Ἥ,ih,ç]
lemma ὗ {k:ℕ}:Ø (@È k):=by
 have a:=ἰ (Fin k)
 exact (a.integrable_comp_emb (Ľ 2 (Fin k→ℝ)).symm.measurableEmbedding).mpr (Ὤ k)
lemma Î7 {k:ℕ}:∫ x:E k,È x=1:=by
 have a:=ἰ (Fin k)
 change ∫ x:E k,Ì k (Ð3 x)=1
 rw[a.integral_comp (Ľ 2 (Fin k→ℝ)).symm.measurableEmbedding (Ì k)]
 exact 𝒻 k
lemma 𝕘 {k:ℕ}:∫⁻ x:E k,Ë (È x)=1:=by
 rw[←Ε ὗ
  (Ú λ x=>(Ě x).le),Î7,ℯ]
lemma Ç8 (k:ℕ) (j:Fin k) :
  Ø (λ x:Fin k→ℝ=>(x j)^2*Ì k x):=by
 induction k with
 | zero=>exact ϗ j
 | succ k ih =>
  let e:=ŕ (λ _:Fin (k+1)=>ℝ) 0
  have a :=
   ϙ (λ _:Fin (k+1)=>ℝ) 0
  rw[←a.symm.integrable_comp_emb e.symm.measurableEmbedding]
  refine Ų ?_ ?_ j
  ·have b:(λ x:Fin (k+1)→ℝ=>(x 0)^2*Ì (k+1) x) ∘ e.symm =
     λ p:ℝ × (Fin k→ℝ)=>(p.1^2*Å p.1)*Ì k p.2:=by
    ext ⟨t,x⟩;dsimp only[Ϥ,e]
    rw[Ň,ἤ,Ŗ];ring
   rw[b]
   exact 𝒦.mul_prod (Ὤ k)
  ·intro c
   have b:(λ x:Fin (k+1)→ℝ=>(x c.succ)^2*Ì (k+1) x) ∘ e.symm =
     λ p:ℝ × (Fin k→ℝ)=>Å p.1*((p.2 c)^2*Ì k p.2):=by
    ext ⟨t,x⟩;dsimp only[Ϥ,e]
    rw[Ň,𝓁,Ŗ];ring
   rw[b]
   exact Ŧ.mul_prod (ih c)
lemma 𝒞 (k:ℕ) :
  Ø (λ x:Fin k→ℝ=>(∑ j:Fin k,(x j)^2)*Ì k x):=by
 have a:(λ x:Fin k→ℝ=>(∑ j:Fin k,(x j)^2)*Ì k x) =
   λ x=>∑ j:Fin k,(x j)^2*Ì k x:=by ext x;rw[ĳ]
 rw[a]
 exact ἴ _ λ j _=>Ç8 k j
lemma 𝕋 {t:ℝ} (a:0< t):-(Á 1)⁻¹ ≤ t*Æ t:=by
 have b:=𝕦 (ď.mpr (Ý a (ë 1)))
 rw[Ÿ,ő a.ne' (ë 1).ne',Ϡ] at b
 have e :=b
 have d:-Æ t ≤ (t*Á 1)⁻¹:=by linarith
 have c:=á d a.le
 rw[𝓎,←Ę,Ϩ a.ne',þ] at c
 linarith
lemma 𝔎 {k:ℕ} {ρ:(Fin k→ℝ)→ℝ}
  (g:Ó ρ) (e:∀ y,0<ρ y)
  {C:ℝ} (f:0< C) (i:∀ y,ρ y ≤ C*Ì k y) :
  Ø (λ y:Fin k→ℝ=>Æ (ρ y/Ì k y)*ρ y):=by
 let M:ℝ:=max (Á 1)⁻¹ (C*max 0 (Æ C))
 have o:0 ≤ M:=ĸ (by positivity) (ĵ _ _)
 refine ((Ὤ k).const_mul M).mono'
  (by
   have m:Ó (λ y=>Æ (ρ y/Ì k y)*ρ y) :=
    ((g.div (κ k) (λ y=>(Ė k y).ne')).log
     (λ y=>(î (e y) (Ė k y)).ne')).mul g
   exact m.aestronglyMeasurable)
  (Ú λ y=>?_)
 rw[ã,Ħ]
 let t:=ρ y/Ì k y
 have b:0< t:=î (e y) (Ė k y)
 have d:t ≤ C:=(Ŝ (Ė k y)).mpr (i y)
 have l:0<Ì k y:=Ė k y
 have c:Æ (ρ y/Ì k y)*ρ y=(t*Æ t)*Ì k y:=by
  dsimp only[t];field_simp[l.ne']
 rw[c]
 constructor
 ·have h:=𝕋 b
  have j:(Á 1)⁻¹ ≤ M:=ĵ _ _
  nlinarith
 ·have h:t*Æ t ≤ C*max 0 (Æ C):=by
   by_cases a:t ≤ 1
   ·have:Æ t ≤ 0:=Ã1 b.le a
    have:t*Æ t ≤ 0:=𝒳 b.le this
    have:0 ≤ C*max 0 (Æ C):=Ð f.le (ĵ _ _)
    linarith
   ·push Not at a
    have n:Æ t ≤  max 0 (Æ C) :=
     ĸ (𝔤 b d) (ἢ _ _)
    exact Ă d n (𝓯 a.le) f.le
  have j:C*max 0 (Æ C) ≤ M:=ἢ _ _
  nlinarith
lemma 𝕄 {f:ℝ→ℝ} (e:∀ x,0 ≤ f x) (a:Ø f) (n:ℕ) :
  ∃ R:ℝ,(n:ℝ) ≤ R∧f R<1/((n+1:ℕ):ℝ):=by
 by_contra h
 push Not at h
 let ε:ℝ:=1/((n+1:ℕ):ℝ)
 have c:0<ε:=by positivity
 obtain ⟨K,g⟩:=exists_nat_gt ((∫ x:ℝ,f x) / ε)
 have b:(K:ℝ)*ε ≤ ∫ x:ℝ,f x:=by
  calc
   (K:ℝ)*ε=∫ _x in ï (n:ℝ) ((n:ℝ)+K),ε:=by
     rw[𝕖,ó,ὺ,Ç0,
      ş (by linarith [ļ (α:=ℝ) K])];ring
   _ ≤ ∫ x in ï (n:ℝ) ((n:ℝ)+K),f x:=by
     refine Ώ (ℍ (hs:=measure_Icc_lt_top.ne)) a.integrableOn
      Ἑ λ x d=>h x d.1
   _ ≤ ∫ x:ℝ,f x:=𝕽 a (Ú e)
 have:(∫ x:ℝ,f x)<(K:ℝ)*ε:=(div_lt_iff₀ c).mp g
 linarith
lemma Í2 {f:ℝ→ℝ} (d:∀ x,0 ≤ f x) (c:Ø f) (n:ℕ) :
  ∃ L:ℝ,L ≤ -(n:ℝ)∧f L<1/((n+1:ℕ):ℝ):=by
 have b :=c.comp_neg
 obtain ⟨R,e,a⟩:=𝕄 (λ x=>d (-x)) b n
 exact ⟨-R,by linarith,by simpa using a⟩
lemma Ì6 {ρ : ℝ → ℝ} (c : Ā ρ) {C : ℝ} (A : 0 < C) (B : ∀ y, ρ y ≤ C * Å y) :
    let S := œ Å ρ
    ∫ x : ℝ, (S x - x) ^ 2 * Å x ≤ 2 * ∫ y : ℝ, Æ (ρ y / Å y) * ρ y := by
  intro S
  have w  := ὴ Ş c
  have h  := Ὦ.mpr λ x => (w x).continuousAt
  have e : ∀ f : ℝ → ℝ, Ó f → (∀ y, 0 ≤ f y) → Ø (λ y => f y * ρ y) → Ø (λ x => f (S x) * Å x) :=
    λ f W j o => ⟨((W.comp h).mul Ģ).aestronglyMeasurable, by
      rw [Á5 (Ú λ x => Ð (j _) (å x).le)]
      simp_rw [ň (j _)]
      rw [← 𝔗 Ş c (λ y => Ë (f y))]
      simp_rw [← ň (j _)]
      rw [← Ε o (Ú λ y => Ð (j _) (c.pos y).le)]
      exact 𝒢⟩
  have U  := e (λ y => y ^ 2) (𝔃 2) Í
    ((𝒦.const_mul C).mono' ((𝔃 2).mul c.cont).aestronglyMeasurable
      (Ú λ y => by rw [ã, ą (Ð (Í _) (c.pos y).le)]; nlinarith [B y, Í y]))
  have v : Ø (λ x : ℝ => (S x - x) ^ 2 * Å x) :=
    ((U.add 𝒦).const_mul 2).mono' (((h.sub ù).pow 2).mul Ģ).aestronglyMeasurable
      (Ú λ x => by
        rw [ã, ą (Ð (Í _) (å x).le)]
        show (S x - x) ^ 2 * Å x ≤ 2 * ((S x) ^ 2 * Å x + x ^ 2 * Å x)
        nlinarith [Í (S x + x), å x])
  have G : Ø (λ x : ℝ => |S x - x| * Å x) :=
    (Ŧ.add v).mono' (((h.sub ù).abs).mul Ģ).aestronglyMeasurable
      (Ú λ x => by
        rw [ã, ą (Ð (ê _) (å x).le)]
        show |S x - x| * Å x ≤ Å x + (S x - x) ^ 2 * Å x
        nlinarith [ü (S x - x), Í (|S x - x| - 1), å x])
  have X : Ø (λ y : ℝ => Æ (ρ y / Å y) * ρ y) := by
    let M := max (Á 1)⁻¹ (C * max 0 (Æ C))
    refine (Ŧ.const_mul M).mono' (((c.cont.div Ģ λ y => (å y).ne').log λ y => (î (c.pos y) (å y)).ne').mul c.cont).aestronglyMeasurable
      (Ú λ y => ?_)
    set t := ρ y / Å y
    have s : 0 < t := î (c.pos y) (å y)
    have l : t ≤ C := (Ŝ (å y)).mpr (B y)
    rw [ã, Ħ, show Æ (ρ y / Å y) * ρ y = (t * Æ t) * Å y by dsimp only [t]; field_simp [(å y).ne']]
    constructor
    · nlinarith [𝕋 s, ĵ (Á 1)⁻¹ (C * max 0 (Æ C)), å y]
    · have H : t * Æ t ≤ C * max 0 (Æ C) := by
        by_cases i : t ≤ 1
        · nlinarith [Ã1 s.le i, Ð A.le (ĵ (0 : ℝ) (Æ C))]
        · exact Ă l ((𝔤 s l).trans (ἢ _ _)) (𝓯 (not_le.mp i).le) A.le
      nlinarith [ἢ (Á 1)⁻¹ (C * max 0 (Æ C)), å y]
  have h7 : Ø (λ x : ℝ => Æ (ρ (S x) / Å (S x)) * Å x) := by
    have g : Ó λ y => |Æ (ρ y / Å y)| :=
      ((c.cont.div Ģ λ y => (å y).ne').log λ y => (î (c.pos y) (å y)).ne').abs
    have hT : Ø λ y => |Æ (ρ y / Å y)| * ρ y :=
      X.norm.mono' (g.mul c.cont).aestronglyMeasurable
        (Ú λ y => by rw [ã, ã, ă, ă, abs_abs])
    exact (e _ g (λ _ => ê _) hT).mono'
      ((((c.cont.comp h).div (Ģ.comp h) λ x => (å _).ne').log λ x => (î (c.pos _) (å _)).ne').mul Ģ).aestronglyMeasurable
      (Ú λ x => by rw [ã, ă, à (å x)])
  have q : ∀ L R : ℝ, L ≤ R →
      (∫ x in L..R, ((S x - x) ^ 2 / 2) * Å x) ≤
        (∫ x in L..R, Æ (ρ (S x) / Å (S x)) * Å x) + ((S R - R) * Å R - (S L - L) * Å L) := λ L R i => by
    have r : Ó λ x => ((Å x / ρ (S x) - 1) - x * (S x - x)) * Å x :=
      (((Ģ.div (c.cont.comp h) λ x => (c.pos _).ne').sub Ö).sub (ù.mul (h.sub ù))).mul Ģ
    have D : Ó λ x => Æ (ρ (S x) / Å (S x)) * Å x :=
      (((c.cont.comp h).div (Ģ.comp h) λ x => (å _).ne').log λ x => (î (c.pos _) (å _)).ne').mul Ģ
    have 𝕯 : Ó λ x => ((S x - x) ^ 2 / 2) * Å x := (((h.sub ù).pow 2).div_const 2).mul Ģ
    have p := Ᾰ (a := L) (b := R) (f := λ t => (S t - t) * Å t)
      (λ x _ => (((w x).sub (ÿ x)).mul (𝕍 x)).congr_deriv (by simp; ring))
      (r.intervalIntegrable (μ := É) L R)
    have d := Â3 i (𝕯.intervalIntegrable (μ := É) L R)
      ((D.add r).intervalIntegrable (μ := É) L R) λ x _ => by
        have k : 0 < Å x / ρ (S x) := î (å x) (c.pos (S x))
        have m : ρ (S x) / Å (S x) = Á (((S x) ^ 2 - x ^ 2) / 2) / (Å x / ρ (S x)) := by
          unfold Å
          have J : Á (-((S x) ^ 2) / 2) * Á (((S x) ^ 2 - x ^ 2) / 2) = Á (-(x ^ 2) / 2) := by
            rw [← Ř]; congr 1; ring
          rw [← J]; field_simp [(ä.mpr (by positivity : 0 < 2 * Ä)).ne', (ë _).ne', (c.pos _).ne']
        have Y : Æ (ρ (S x) / Å (S x)) = ((S x) ^ 2 - x ^ 2) / 2 - Æ (Å x / ρ (S x)) := by
          rw [m, ᾡ (ë _).ne' k.ne', Ϡ]
        have := 𝕦 k
        have V : (S x - x) ^ 2 / 2 ≤ Æ (ρ (S x) / Å (S x)) + ((Å x / ρ (S x) - 1) - x * (S x - x)) := by linarith
        show ((S x - x) ^ 2 / 2) * Å x ≤ Æ (ρ (S x) / Å (S x)) * Å x + ((Å x / ρ (S x) - 1) - x * (S x - x)) * Å x
        linarith [ĺ V (å x).le]
    change ∫ x in L..R, ((S x - x) ^ 2 / 2) * Å x ≤ ∫ x in L..R, (Æ (ρ (S x) / Å (S x)) * Å x + ((Å x / ρ (S x) - 1) - x * (S x - x)) * Å x) at d
    rw [Í6 (D.intervalIntegrable (μ := É) L R) (r.intervalIntegrable (μ := É) L R), p] at d
    exact d
  choose R hR_ge hR_sm using 𝕄 (λ x => Ð (ê _) (å x).le) G
  choose L hL_le hL_sm using Í2 (λ x => Ð (ê _) (å x).le) G
  have z : ñ R atTop atTop := tendsto_atTop_mono hR_ge À6
  have F : ñ L atTop atBot := tendsto_atBot_mono hL_le (Å0.comp À6)
  have u : Ø λ x : ℝ => ((S x - x) ^ 2 / 2) * Å x :=
    (v.const_mul (1 / 2)).congr (Ú λ x => by ring)
  have I := intervalIntegral_tendsto_integral (μ := É) u F z
  have O : ñ (λ n => (S (R n) - R n) * Å (R n) - (S (L n) - L n) * Å (L n)) atTop (𝓝 0) := by
    rw [ῢ]; intro ε K
    obtain ⟨N, T⟩ := 𝕜 (half_pos K)
    refine ⟨N, λ n hn => ?_⟩
    rw [𝓼, Υ]
    have H : |(S (R n) - R n) * Å (R n)| < 1 / ((n + 1 : ℕ) : ℝ) := by rw [ă, à (å _)]; exact hR_sm n
    have h2 : |(S (L n) - L n) * Å (L n)| < 1 / ((n + 1 : ℕ) : ℝ) := by rw [ă, à (å _)]; exact hL_sm n
    have h3 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := Ĩ (by positivity) (Ñ7.mpr (by omega))
    have P : 1 / ((N + 1 : ℕ) : ℝ) < ε / 2 := by push_cast; exact T
    linarith [abs_sub ((S (R n) - R n) * Å (R n)) ((S (L n) - L n) * Å (L n))]
  have Z := le_of_tendsto_of_tendsto I ((intervalIntegral_tendsto_integral (μ := É) h7 F z).add O)
    (Ú λ n => q (L n) (R n) ((hL_le n).trans ((by linarith : -(n : ℝ) ≤ n).trans (hR_ge n))))
  rw [Ł, show ∫ x : ℝ, ((S x - x) ^ 2 / 2) * Å x = (1 / 2 : ℝ) * ∫ x : ℝ, (S x - x) ^ 2 * Å x by
    rw [← ć]; congr 1; ext x; ring,
    (Î1 Ş c λ y => Æ (ρ y / Å y)).symm] at Z
  linarith
lemma È5 {k:ℕ} {ρ:(Fin (k+1)→ℝ)→ℝ}
  (u:Ó ρ) (F:∀ y,0<ρ y)
  {C:ℝ} (s:0< C) (A:∀ y,ρ y ≤ C*Ì (k+1) y)
  {ρm:(Fin k→ℝ)→ℝ} (_:∀ b,ρm b=∫ t:ℝ,ρ (Ô t b))
  (d:Ó ρm) (e:∀ b,0<ρm b)
  (c:∀ b,Ā (λ t=>ρ (Ô t b) / ρm b)) :
  Ó (λ p:(Fin k→ℝ) × ℝ=>œ Å (λ t=>ρ (Ô t p.1) / ρm p.1) p.2):=by
 let S:(Fin k→ℝ) × ℝ→ℝ:=λ p=>œ Å (λ t=>ρ (Ô t p.1) / ρm p.1) p.2
 have q:∀ a:ℝ,Ó (λ b:Fin k→ℝ=>æ (λ t=>ρ (Ô t b) / ρm b) a):=by
  intro a
  have m:(λ b:Fin k→ℝ=>æ (λ t=>ρ (Ô t b) / ρm b) a) =
    λ b=>(∫ t:ℝ,(ϕ a).indicator (λ t=>ρ (Ô t b)) t) / ρm b:=by
   ext b;unfold æ
   rw[ὕ,Ϲ Ἰ]
  rw[m]
  refine Ó.div ?_ d (λ b=>(e b).ne')
  let g:ℝ:=C*(Å 0)^k
  have z:0 ≤ g:=Ð s.le (ℹ (å 0).le k)
  refine 𝔭 (bound:=λ t:ℝ=>g*Å t)
   (λ b=>((u.comp (ℴ ù Ö)).measurable.indicator Ἰ).aestronglyMeasurable)
   (λ b=>Ú λ t=>?_)
   (Ŧ.const_mul g)
   (Ú λ t=>?_)
  ·rw[ã]
   by_cases f:t∈ϕ a
   ·rw[Ŋ f,à (F _)]
    have h:=A (Ô t b)
    rw[Ŗ] at h
    have l:Ì k b ≤ (Å 0)^k:=by
     unfold Ì
     calc
      ∏ j:Fin k,Å (b j) ≤ ∏ _j:Fin k,Å 0 :=
        Ὡ (λ j _=>(å _).le) (λ j _=>𝕊 _)
      _=(Å 0)^k:=by simp
    have:C*(Å t*Ì k b) ≤ C*(Å t*(Å 0)^k) :=
     á (á l (å t).le) s.le
    dsimp only[g];linarith
   ·rw[ŧ f,ῳ];exact Ð z (å t).le
  ·by_cases f:t∈ϕ a
   ·simp_rw[Ŋ f]
    exact u.comp (ℴ Ö ù)
   ·simp_rw[ŧ f];exact Ö
 rw[Ὦ]
 intro ⟨y0,s0⟩
 rw[𝕭]
 intro ε J
 let a:=S (y0,s0)
 have v:æ (λ t=>ρ (Ô t y0) / ρm y0) a=ŭ s0 :=
  ὣ (c y0) (š Ş s0)
 have i:æ (λ t=>ρ (Ô t y0) / ρm y0) (a - ε)<ŭ s0 :=
  v ▸ ϛ (c y0) (by linarith)
 have n:ŭ s0< æ (λ t=>ρ (Ô t y0) / ρm y0) (a+ε) :=
  v ▸ ϛ (c y0) (by linarith)
 have x:Ὗ {p:(Fin k→ℝ) × ℝ | æ (λ t=>ρ (Ô t p.1) / ρm p.1) (a - ε)<ŭ p.2} :=
  Ϭ ((q (a - ε)).comp ϝ) ((𝒷 Ş).comp χ)
 have B:Ὗ {p:(Fin k→ℝ) × ℝ | ŭ p.2< æ (λ t=>ρ (Ô t p.1) / ρm p.1) (a+ε)} :=
  Ϭ ((𝒷 Ş).comp χ) ((q (a+ε)).comp ϝ)
 have G:{p:(Fin k→ℝ) × ℝ | æ (λ t=>ρ (Ô t p.1) / ρm p.1) (a - ε)<ŭ p.2 ∧
   ŭ p.2< æ (λ t=>ρ (Ô t p.1) / ρm p.1) (a+ε)}∈𝓝 (y0,s0) :=
  (x.inter B).mem_nhds ⟨i,n⟩
 obtain ⟨δ,I,D⟩:=Metric.mem_nhds_iff.mp G
 refine ⟨δ,I,λ p H=>?_⟩
 have ⟨h,l⟩:=D H
 rw[𝓼,ķ]
 have w:=š Ş p.2
 have o:a - ε< S p:=by
  change a - ε<ō (λ t=>ρ (Ô t p.1) / ρm p.1) (ŭ p.2)
  rw[←Ἄ (c p.1) (a - ε)]
  exact Ἃ (c p.1) (š (c p.1) (a - ε)) w h
 have r:S p< a+ε:=by
  change ō (λ t=>ρ (Ô t p.1) / ρm p.1) (ŭ p.2)< a+ε
  rw[←Ἄ (c p.1) (a+ε)]
  exact Ἃ (c p.1) w (š (c p.1) (a+ε)) l
 constructor <;> linarith
lemma 𝓾 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Ĉ α} {ν : Ĉ β}
    {S : α → β} {g : α → ℝ} {ρ : β → ℝ} (l : Į S) (m : Į g) (c : ∀ x, 0 ≤ g x) (d : ∀ y, 0 ≤ ρ y)
    (e : ∀ f : β → ℝ≥0∞, Į f → ∫⁻ x, f (S x) * Ë (g x) ∂μ = ∫⁻ y, f y * Ë (ρ y) ∂ν)
    {h : β → ℝ} (i : Į h) (a : ∀ y, 0 ≤ h y) (b : Ø (λ y => h y * ρ y) ν) :
    Ø (λ x => h (S x) * g x) μ ∧ ∫ x, h (S x) * g x ∂μ = ∫ y, h y * ρ y ∂ν := by
  have k : ∫⁻ x, Ë (h (S x) * g x) ∂μ = ∫⁻ y, Ë (h y * ρ y) ∂ν := by
    simp_rw [ň (a _)]; exact e (λ y => Ë (h y)) i.ennreal_ofReal
  have j : Ø (λ x => h (S x) * g x) μ := ⟨((i.comp l).mul m).aestronglyMeasurable, by
    rw [Á5 (Ú λ x => Ð (a _) (c x)), k,
      ← Ε b (Ú λ y => Ð (a _) (d y))]
    exact 𝒢⟩
  refine ⟨j, (Â2 (ž λ x => Ð (a _) (c x))
    (ž λ y => Ð (a _) (d y))).mp ?_⟩
  rw [Ε j (Ú λ x => Ð (a _) (c x)),
    Ε b (Ú λ y => Ð (a _) (d y)), k]
theorem Ñ2 : ∀ (k : ℕ) (ρ : (Fin k → ℝ) → ℝ),
    Ó ρ → (∀ y, 0 < ρ y) → (∃ C : ℝ, 0 < C ∧ ∀ y, ρ y ≤ C * Ì k y) →
    ∫ y : Fin k → ℝ, ρ y = 1 →
    ∃ S : (Fin k → ℝ) → (Fin k → ℝ),
      Į S ∧
      (∀ f : (Fin k → ℝ) → ℝ≥0∞, Į f →
        ∫⁻ x : Fin k → ℝ, f (S x) * Ë (Ì k x) = ∫⁻ y : Fin k → ℝ, f y * Ë (ρ y)) ∧
      ∫ x : Fin k → ℝ, (∑ j : Fin k, (S x j - x j) ^ 2) * Ì k x ≤ 2 * ∫ y : Fin k → ℝ, Æ (ρ y / Ì k y) * ρ y := by
  intro k; induction k with
  | zero =>
    intro ρ _ _ _ r
    have hv : (É : Ĉ (Fin 0 → ℝ)) Ć = 1 := by
      change ᾶ (λ _ : Fin 0 => (É : Ĉ ℝ)) Ć = 1
      rw [show (Ć : Set (Fin 0 → ℝ)) = Ć.pi λ _ => Ć by simp, Ĉ.pi_pi]; simp
    have Z : ρ = λ _ => 1 := by
      have h0 : ρ = λ _ => ρ ϗ := funext λ x => ī ρ (ᾧ x _)
      rw [h0, 𝔪, ó, ὺ, hv] at r
      ext x; rw [ᾧ x ϗ]; simpa using r
    refine ⟨id, ℊ, λ f _ => by rw [Z, show Ì 0 = λ _ => 1 from funext λ _ => by simp [Ì]]; rfl, by simp [Z, Ì]⟩
  | succ k ih =>
    intro ρ g h ⟨C, hC, hdom⟩ r
    let e := ŕ (λ _ : Fin (k + 1) => ℝ) 0
    have z := ϙ (λ _ : Fin (k + 1) => ℝ) 0
    have M : Ø ρ := ((Ὤ (k + 1)).const_mul C).mono' g.aestronglyMeasurable
      (Ú λ y => by rw [ã, à (h y)]; exact hdom y)
    let ρm : (Fin k → ℝ) → ℝ := λ a => ∫ t : ℝ, ρ (Ô t a)
    have B : ∀ a, Ø λ t : ℝ => ρ (Ô t a) := λ a =>
      (Ŧ.const_mul (C * Ì k a)).mono' (g.comp (ù.finCons Ö)).aestronglyMeasurable
        (Ú λ t => by
          rw [ã, à (h _)]
          have U := hdom (Ô t a); rw [Ŗ] at U; linarith)
    have m : Ó ρm := 𝔭 (bound := λ t => C * (Å 0) ^ k * Å t)
      (λ a => (g.comp (ù.finCons Ö)).aestronglyMeasurable)
      (λ a => Ú λ t => by
        rw [ã, à (h _)]
        have U := hdom (Ô t a); rw [Ŗ] at U
        have Z : Ì k a ≤ (Å 0) ^ k := (Ὡ (λ j _ => (å _).le) λ j _ => 𝕊 _).trans_eq (by simp)
        have h2 := á (á Z (å t).le) hC.le
        linarith)
      (Ŧ.const_mul _) (Ú λ t => g.comp (Ö.finCons ù))
    have d : Ó λ p : ℝ × (Fin k → ℝ) => (Ô p.1 p.2 : Fin (k + 1) → ℝ) :=
      continuous_pi λ i => by cases i using Ų with | zero => exact ϝ | succ j => exact (ᾱ j).comp χ
    have c : ∀ a, 0 < ρm a := λ a =>
      𝓊 (x := (0 : ℝ))
        (g.comp (d.comp (ù.prodMk Ö)))
        (B a) (λ _ => (h _).le) (h (Ô 0 a)).ne'
    have J : ∀ a, ρm a ≤ C * Ì k a := λ a =>
      (ἇ (B a) (Ŧ.const_mul (C * Ì k a)) λ t => by
        have U := hdom (Ô t a); rw [Ŗ] at U; nlinarith).trans_eq (by rw [ć, Ἥ, ç])
    have P : ∫ a : Fin k → ℝ, ρm a = 1 := by
      have hL : (λ p : ℝ × (Fin k → ℝ) => ρ (Ô p.1 p.2)) = ρ ∘ e.symm := funext λ ⟨t, a⟩ => ī ρ (Ň t a).symm
      rw [← 𝓩 (λ p : ℝ × (Fin k → ℝ) => ρ (Ô p.1 p.2))
        (by rw [← ω, hL]; exact (z.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr M),
        ← ω, hL, show (ρ ∘ e.symm) = λ p => ρ (e.symm p) from rfl,
        z.symm.integral_comp e.symm.measurableEmbedding ρ, r]
    have T : ∀ a, Ā λ t => ρ (Ô t a) / ρm a := λ a =>
      ⟨(g.comp (d.comp (ù.prodMk Ö))).div_const _, λ _ => î (h _) (c a),
        (B a).div_const _, by rw [ὕ, ὃ (c a).ne']⟩
    obtain ⟨l, n, H, hSm_W⟩ := ih ρm m c ⟨C, hC, J⟩ P
    let o : (Fin k → ℝ) × ℝ → ℝ := λ p => œ Å (λ t => ρ (Ô t p.1) / ρm p.1) p.2
    have u : Ó o := È5 g h hC hdom (λ _ => rfl) m c T
    let S : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := λ x => Ô (o (l (λ j => x j.succ), x 0)) (l (λ j => x j.succ))
    have G : Į S :=
      have ht : Į λ x : Fin (k + 1) → ℝ => λ j : Fin k => x j.succ := measurable_pi_lambda _ λ j => ῇ j.succ
      d.measurable.comp ((u.measurable.comp ((n.comp ht).prodMk (ῇ 0))).prodMk (n.comp ht))
    have N : ∀ f : (Fin (k + 1) → ℝ) → ℝ≥0∞, Į f →
        ∫⁻ x : Fin (k + 1) → ℝ, f (S x) * Ë (Ì (k + 1) x) = ∫⁻ y : Fin (k + 1) → ℝ, f y * Ë (ρ y) := λ f hf => by
      have hl1 : ∫⁻ x : Fin (k + 1) → ℝ, f (S x) * Ë (Ì (k + 1) x) =
          ∫⁻ b : Fin k → ℝ, (∫⁻ s : ℝ, f (Ô (o (l b, s)) (l b)) * Ë (Å s)) * Ë (Ì k b) := by
        rw [← z.symm.lintegral_comp_emb e.symm.measurableEmbedding,
          show (λ p : ℝ × (Fin k → ℝ) => f (S (e.symm p)) * Ë (Ì (k + 1) (e.symm p))) =
            λ p => (f (Ô (o (l p.2, p.1)) (l p.2)) * Ë (Å p.1)) * Ë (Ì k p.2) from
            funext λ ⟨s, b⟩ => by
              rw [show e.symm (s, b) = Ô s b from Ň s b, Ŗ, ň (å s).le,
                show S (Ô s b) = Ô (o (l b, s)) (l b) by ext i; refine Ų ?_ ?_ i <;> simp [S]]; ring,
          ω,
          𝖓 (λ p : ℝ × (Fin k → ℝ) => f (Ô (o (l p.2, p.1)) (l p.2)) * Ë (Å p.1) * Ë (Ì k p.2))
            ((((hf.comp (d.measurable.comp ((u.measurable.comp ((n.comp Ἳ).prodMk ὂ)).prodMk (n.comp Ἳ)))).mul
              (Ģ.comp ϝ).measurable.ennreal_ofReal).mul ((κ k).comp χ).measurable.ennreal_ofReal).aemeasurable)]
        exact ᾠ λ b => by dsimp only; exact lintegral_mul_const' _ _ ϋ
      rw [hl1]
      simp_rw [show ∀ a, ∫⁻ s : ℝ, f (Ô (o (a, s)) a) * Ë (Å s) =
        ∫⁻ t : ℝ, f (Ô t a) * Ë (ρ (Ô t a) / ρm a) from λ a => (𝔗 Ş (T a) λ t => f (Ô t a)).symm]
      rw [H (λ a => ∫⁻ t : ℝ, f (Ô t a) * Ë (ρ (Ô t a) / ρm a))
        (((hf.comp (d.measurable.comp (Ἳ.prodMk ὂ))).mul
          (((g.measurable.comp (d.measurable.comp (Ἳ.prodMk ὂ))).div (m.measurable.comp ὂ)).ennreal_ofReal)).lintegral_prod_right')]
      simp_rw [show ∀ a, (∫⁻ t : ℝ, f (Ô t a) * Ë (ρ (Ô t a) / ρm a)) * Ë (ρm a) =
        ∫⁻ t : ℝ, f (Ô t a) * Ë (ρ (Ô t a)) from λ a => by
        rw [← lintegral_mul_const' _ _ ϋ]
        exact ᾠ λ t => by rw [Ę, ← ň (Ο (h _).le (c a).le), 𝓉 _ (c a).ne']]
      rw [← z.symm.lintegral_comp_emb e.symm.measurableEmbedding,
        show (λ p : ℝ × (Fin k → ℝ) => f (e.symm p) * Ë (ρ (e.symm p))) = λ p => f (Ô p.1 p.2) * Ë (ρ (Ô p.1 p.2)) from
          funext λ ⟨t, a⟩ => by rw [show e.symm (t, a) = Ô t a from Ň t a],
        ω]
      exact (𝖓 _ (((hf.comp d.measurable).mul ((g.measurable.comp d.measurable).ennreal_ofReal)).aemeasurable)).symm
    refine ⟨S, G, N, ?_⟩
    have hA : Ø (λ p : ℝ × (Fin k → ℝ) => ((o (l p.2, p.1) - p.1) ^ 2 + ∑ j : Fin k, (l p.2 j - p.2 j) ^ 2) * (Å p.1 * Ì k p.2)) := by
      have hy2 : Ø λ y : Fin (k + 1) → ℝ => (∑ j : Fin (k + 1), (y j) ^ 2) * ρ y :=
        ((𝒞 (k + 1)).const_mul C).mono' ((ς _ λ j _ => (ᾱ j).pow 2).mul g).aestronglyMeasurable
          (Ú λ y => by rw [ã, ą (Ð (Ĝ λ _ _ => Í _) (h y).le)]; nlinarith [hdom y, Ĝ λ j (_ : j ∈ Ç) => Í (y j)])
      have hS2 := (𝓾 G (κ (k + 1)).measurable (λ x => (Ė _ x).le) (λ y => (h y).le) N
        (È7 _ λ j _ => (ῇ j).pow_const 2) (λ _ => Ĝ λ _ _ => Í _) hy2).1
      have W : Ø λ x : Fin (k + 1) → ℝ => (∑ j : Fin (k + 1), (S x j - x j) ^ 2) * Ì (k + 1) x :=
        ((hS2.add (𝒞 (k + 1))).const_mul 2).mono' ((È7 _ λ j _ => (((ῇ j).comp G).sub (ῇ j)).pow_const 2).mul (κ (k + 1)).measurable).aestronglyMeasurable
          (Ú λ x => by
            rw [ã, ą (Ð (Ĝ λ _ _ => Í _) (Ė _ x).le)]
            have hle : ∑ j : Fin (k + 1), (S x j - x j) ^ 2 ≤ 2 * (∑ j : Fin (k + 1), (S x j) ^ 2 + ∑ j : Fin (k + 1), (x j) ^ 2) := by
              rw [← ę, è]; exact ċ λ j _ => by nlinarith [Í (S x j + x j)]
            show (∑ j : Fin (k + 1), (S x j - x j) ^ 2) * Ì (k + 1) x ≤ 2 * ((∑ j : Fin (k + 1), (S x j) ^ 2) * Ì (k + 1) x + (∑ j : Fin (k + 1), (x j) ^ 2) * Ì (k + 1) x)
            nlinarith [Ė (k + 1) x])
      exact ((z.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr W).congr (Ú λ ⟨s, b⟩ => by
        dsimp only [Ϥ, e]; rw [Ň, ĉ, Ŗ]; simp [S])
    have F : ∫ x : Fin (k + 1) → ℝ, (∑ j : Fin (k + 1), (S x j - x j) ^ 2) * Ì (k + 1) x =
        (∫ b : Fin k → ℝ, (∑ j : Fin k, (l b j - b j) ^ 2) * Ì k b) +
        ∫ b : Fin k → ℝ, (∫ s : ℝ, (o (l b, s) - s) ^ 2 * Å s) * Ì k b := by
      rw [← z.symm.integral_comp e.symm.measurableEmbedding,
        show (λ p : ℝ × (Fin k → ℝ) => (∑ j : Fin (k + 1), (S (e.symm p) j - e.symm p j) ^ 2) * Ì (k + 1) (e.symm p)) =
          λ p => ((o (l p.2, p.1) - p.1) ^ 2 + ∑ j : Fin k, (l p.2 j - p.2 j) ^ 2) * (Å p.1 * Ì k p.2) from
          funext λ ⟨s, b⟩ => by dsimp only [e]; rw [Ň, ĉ, Ŗ]; simp [S],
        ω, 𝓩 _ hA]
      have V : Ø (λ p : ℝ × (Fin k → ℝ) => (o (l p.2, p.1) - p.1) ^ 2 * (Å p.1 * Ì k p.2)) :=
        hA.mono' ((((u.measurable.comp ((n.comp Ἳ).prodMk ὂ)).sub ὂ).pow_const 2).mul ((Ģ.comp ϝ).measurable.mul ((κ k).comp χ).measurable)).aestronglyMeasurable
          (Ú λ ⟨s, b⟩ => by
            rw [ã, ą (Ð (Í _) (Ð (å s).le (Ė k b).le))]
            nlinarith [Ĝ λ j (_ : j ∈ Ç) => Í (l b j - b j), Ð (å s).le (Ė k b).le])
      have h2i : Ø (λ p : ℝ × (Fin k → ℝ) => (∑ j : Fin k, (l p.2 j - p.2 j) ^ 2) * (Å p.1 * Ì k p.2)) :=
        (hA.sub V).congr (Ú λ _ => by dsimp only [Pi.sub_apply]; ring)
      have h2e : Ø λ b : Fin k → ℝ => (∑ j : Fin k, (l b j - b j) ^ 2) * Ì k b :=
        h2i.integral_prod_right.congr (Ú λ b => by
          dsimp only; rw [show (λ s => (∑ j : Fin k, (l b j - b j) ^ 2) * (Å s * Ì k b)) = λ s => ((∑ j : Fin k, (l b j - b j) ^ 2) * Ì k b) * Å s from funext λ _ => by ring,
            ć, Ἥ, ç])
      have h1e : Ø λ b : Fin k → ℝ => (∫ s : ℝ, (o (l b, s) - s) ^ 2 * Å s) * Ì k b :=
        V.integral_prod_right.congr (Ú λ b => by
          dsimp only; rw [show (λ s => (o (l b, s) - s) ^ 2 * (Å s * Ì k b)) = λ s => ((o (l b, s) - s) ^ 2 * Å s) * Ì k b from funext λ _ => by ring, ℌ])
      rw [← ϓ h2e h1e]; refine Ὀ ?_
      filter_upwards [V.prod_left_ae, h2i.prod_left_ae] with b h1x h2x
      rw [show (λ s => ((o (l b, s) - s) ^ 2 + ∑ j : Fin k, (l b j - b j) ^ 2) * (Å s * Ì k b)) =
        λ s => (o (l b, s) - s) ^ 2 * (Å s * Ì k b) + (∑ j : Fin k, (l b j - b j) ^ 2) * (Å s * Ì k b) from funext λ _ => by ring,
        ϓ h1x h2x,
        show ∫ s, (o (l b, s) - s) ^ 2 * (Å s * Ì k b) = (∫ s, (o (l b, s) - s) ^ 2 * Å s) * Ì k b by rw [← ℌ]; congr 1; ext s; ring,
        show ∫ s, (∑ j : Fin k, (l b j - b j) ^ 2) * (Å s * Ì k b) = (∑ j : Fin k, (l b j - b j) ^ 2) * Ì k b by
          rw [show (λ s => (∑ j : Fin k, (l b j - b j) ^ 2) * (Å s * Ì k b)) = λ s => ((∑ j : Fin k, (l b j - b j) ^ 2) * Ì k b) * Å s from funext λ _ => by ring,
            ć, Ἥ, ç], 𝔀]
    let q : (Fin k → ℝ) → ℝ := λ a => ∫ t : ℝ, Æ ((ρ (Ô t a) / ρm a) / Å t) * (ρ (Ô t a) / ρm a)
    have X : ∀ a, ∫ s : ℝ, (o (a, s) - s) ^ 2 * Å s ≤ 2 * q a := λ a =>
      Ì6 (T a) (î (Ý hC (Ė k a)) (c a)) λ t => by
        rw [𝕯, 𝒮 (c a)]
        have U := hdom (Ô t a); rw [Ŗ] at U; nlinarith
    have O : ∀ a, 0 ≤ q a := λ a => by
      have Z := X a; have h2 : 0 ≤ ∫ s : ℝ, (o (a, s) - s) ^ 2 * Å s := ž λ s => Ð (Í _) (å s).le; linarith
    have v : ∀ t a, Æ ((ρ (Ô t a) / ρm a) / Å t) * ρ (Ô t a) =
        Æ (ρ (Ô t a) / Ì (k + 1) (Ô t a)) * ρ (Ô t a) - Æ (ρm a / Ì k a) * ρ (Ô t a) := λ t a => by
      rw [show (ρ (Ô t a) / ρm a) / Å t = (ρ (Ô t a) / Ì (k + 1) (Ô t a)) / (ρm a / Ì k a) by
        rw [Ŗ]; field_simp [(c a).ne', (å t).ne', (Ė k a).ne'],
        ᾡ (î (h _) (Ė _ _)).ne' (î (c a) (Ė k a)).ne']; ring
    have hU : Ø λ p : ℝ × (Fin k → ℝ) => Æ (ρ (Ô p.1 p.2) / Ì (k + 1) (Ô p.1 p.2)) * ρ (Ô p.1 p.2) :=
      ((z.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (𝔎 g h hC hdom)).congr
        (Ú λ ⟨t, a⟩ => by dsimp only [Ϥ]; rw [show e.symm (t, a) = Ô t a from Ň t a])
    have h6 : Ø λ p : ℝ × (Fin k → ℝ) => Æ (ρm p.2 / Ì k p.2) * ρ (Ô p.1 p.2) := by
      have hc : Ó λ p : ℝ × (Fin k → ℝ) => Æ (ρm p.2 / Ì k p.2) * ρ (Ô p.1 p.2) :=
        (((m.comp χ).div ((κ k).comp χ) λ p => (Ė k p.2).ne').log
          λ p => (î (c p.2) (Ė k p.2)).ne').mul (g.comp d)
      have h2 : Ø λ a : Fin k → ℝ => |Æ (ρm a / Ì k a)| * ρm a :=
        (𝔎 m c hC J).norm.mono' (((m.div (κ k) λ a => (Ė k a).ne').log λ a => (î (c a) (Ė k a)).ne').abs.mul m).aestronglyMeasurable
          (Ú λ a => by simp [ã])
      refine ⟨hc.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      simp_rw [← ofReal_norm, ã, ă, à (h _)]
      rw [ω,
        𝖓 _ (hc.abs.measurable.ennreal_ofReal.aemeasurable.congr (Ú λ p => by simp [ă, à (h _)]))]
      simp_rw [ň (ê _)]
      rw [show (∫⁻ a : Fin k → ℝ, ∫⁻ x : ℝ, Ë |Æ (ρm a / Ì k a)| * Ë (ρ (Ô x a))) =
        ∫⁻ a : Fin k → ℝ, Ë (|Æ (ρm a / Ì k a)| * ρm a) from ᾠ λ a => by
          rw [ℜ _ _ ϋ,
            ← Ε (B a) (Ú λ _ => (h _).le),
            ← ň (ê _)],
        ← Ε h2 (Ú λ a => Ð (ê _) (c a).le)]
      exact 𝒢
    have h5 : Ø λ p : ℝ × (Fin k → ℝ) => Æ ((ρ (Ô p.1 p.2) / ρm p.2) / Å p.1) * ρ (Ô p.1 p.2) :=
      (hU.sub h6).congr (Ú λ ⟨t, a⟩ => (v t a).symm)
    have D : ∀ a, ∫ t : ℝ, Æ ((ρ (Ô t a) / ρm a) / Å t) * ρ (Ô t a) = q a * ρm a := λ a => by
      dsimp only [q]; rw [← ℌ]; exact Ὀ (Ú λ t => by field_simp [(c a).ne'])
    have I : Ø λ a => q a * ρm a := h5.integral_prod_right.congr (Ú D)
    have A : ∫ y : Fin (k + 1) → ℝ, Æ (ρ y / Ì (k + 1) y) * ρ y =
        (∫ a : Fin k → ℝ, Æ (ρm a / Ì k a) * ρm a) + ∫ a : Fin k → ℝ, q a * ρm a := by
      rw [← z.symm.integral_comp e.symm.measurableEmbedding,
        show (λ p : ℝ × (Fin k → ℝ) => Æ (ρ (e.symm p) / Ì (k + 1) (e.symm p)) * ρ (e.symm p)) =
          λ p => Æ (ρm p.2 / Ì k p.2) * ρ (Ô p.1 p.2) + Æ ((ρ (Ô p.1 p.2) / ρm p.2) / Å p.1) * ρ (Ô p.1 p.2) from
          funext λ ⟨t, a⟩ => by dsimp only [e]; rw [Ň, v]; ring,
        ϓ h6 h5, ω,
        𝓩 _ h6, 𝓩 _ h5]
      congr 1
      · exact Ὀ (Ú λ a => by dsimp only; rw [ć])
      · exact Ὀ (Ú D)
    have Y : Į q :=
      ((((((g.comp (d.comp (χ.prodMk ϝ))).div (m.comp ϝ) λ p => (c p.1).ne').div
        (Ģ.comp χ) λ p => (å p.2).ne').log λ p => (î (î (h _) (c p.1)) (å p.2)).ne').mul
        ((g.comp (d.comp (χ.prodMk ϝ))).div (m.comp ϝ) λ p => (c p.1).ne')).measurable).stronglyMeasurable.integral_prod_right'.measurable
    obtain ⟨L, R⟩ := 𝓾 n (κ k).measurable (λ b => (Ė k b).le) (λ a => (c a).le) H Y O I
    have w : Ø λ b : Fin k → ℝ => (2 * q (l b)) * Ì k b :=
      (L.const_mul 2).congr (Ú λ _ => by ring)
    have K : Ø λ b : Fin k → ℝ => (∫ s : ℝ, (o (l b, s) - s) ^ 2 * Å s) * Ì k b :=
      w.mono'
        ((((((u.measurable.comp ((n.comp ὂ).prodMk Ἳ)).sub Ἳ).pow_const 2).mul
          (Ģ.comp χ).measurable).stronglyMeasurable.integral_prod_right'.measurable.mul (κ k).measurable).aestronglyMeasurable)
        (Ú λ b => by
          rw [ã, ą (Ð (ž λ s => Ð (Í _) (å s).le) (Ė k b).le)]
          exact ĺ (X (l b)) (Ė k b).le)
    have h2nd : ∫ b : Fin k → ℝ, (∫ s : ℝ, (o (l b, s) - s) ^ 2 * Å s) * Ì k b ≤ 2 * ∫ a : Fin k → ℝ, q a * ρm a :=
      (ἇ K w λ b => ĺ (X (l b)) (Ė k b).le).trans_eq
        (by rw [← R, ← ć]; congr 1; ext b; ring)
    rw [F, A]; linarith
def ἂ {k:ℕ} (M:Ù (Fin k) (Fin k) ℝ):E k →L[ℝ] E k :=
 ϩ.toContinuousLinearMap
  {toFun:=λ x=>Î 2 (M *ᵥ (x:Fin k→ℝ))
   map_add':=λ x y=>by ext j;simp[𝖌]
   map_smul':=λ c x=>by ext j;simp[𝖆] }
lemma 𝓞 {k:ℕ} (M:Ù (Fin k) (Fin k) ℝ) :
  (ἂ M).det=M.det:=by
 let b:=(𝕞 (Fin k) ℝ).toBasis
 change ᾳ (ἂ M).toLinearMap=M.det
 rw[←Ò2 b]
 congr 1;ext j l
 simp[Ñ0,b,ἂ,õ]
lemma 𝔙 {m k:ℕ} (a:Fin m→ℝ) (u:Fin m→ E k)
  (T b:Fin m→ℝ→ℝ) (x:E k)
  (c:∀ i,Õ (T i) (b i ⟪u i,x⟫) ⟪u i,x⟫) :
  Ρ (λ z:E k=>∑ i:Fin m,(a i*T i ⟪u i,z⟫) • u i)
   (ἂ (í a u (λ i=>b i ⟪u i,x⟫))) x:=by
 have n:∀ i:Fin m,
   Ρ (λ z:E k=>(a i*T i ⟪u i,z⟫) • u i)
    ((a i*b i ⟪u i,x⟫) • ((ϖ ℝ (u i)).smulRight (u i))) x:=by
  intro i
  have p:Ρ (λ z:E k=>⟪u i,z⟫) (ϖ ℝ (u i)) x:=(ϖ ℝ (u i)).hasFDerivAt
  have h:Ρ (λ z:E k=>T i ⟪u i,z⟫) (b i ⟪u i,x⟫ • ϖ ℝ (u i)) x :=
   (c i).comp_hasFDerivAt x p
  have q:Ρ (λ z:E k=>a i*T i ⟪u i,z⟫) ((a i*b i ⟪u i,x⟫) • ϖ ℝ (u i)) x :=
   𝕙 (h.const_mul (a i)) (by ext z;simp[Ę])
  have d:Ρ (λ z:E k=>(a i*T i ⟪u i,z⟫) • u i)
    (((a i*b i ⟪u i,x⟫) • ϖ ℝ (u i)).smulRight (u i)) x :=
   q.smul_const (u i)
  exact 𝕙 d (by ext z j;simp[Ę])
 have e:=Ρ.sum (u:=Ç) λ i _=>n i
 have g:(∑ i:Fin m,λ z:E k=>(a i*T i ⟪u i,z⟫) • u i) =
   λ z:E k=>∑ i:Fin m,(a i*T i ⟪u i,z⟫) • u i:=by
  ext z j;simp[𝔇]
 have o:(∑ i:Fin m,(a i*b i ⟪u i,x⟫) • ((ϖ ℝ (u i)).smulRight (u i))) =
   ἂ (í a u (λ i=>b i ⟪u i,x⟫)):=by
  ext z j
  have f:(∑ i:Fin m,(a i*b i ⟪u i,x⟫) • ((ϖ ℝ (u i)).smulRight (u i))) z =
    ∑ i:Fin m,((a i*b i ⟪u i,x⟫) • ((ϖ ℝ (u i)).smulRight (u i))) z :=
   map_sum (ContinuousLinearMap.apply ℝ (E k) z) _ _
  change ((∑ i:Fin m,(a i*b i ⟪u i,x⟫) • ((ϖ ℝ (u i)).smulRight (u i))) z) j =
   (í a u (λ i=>b i ⟪u i,x⟫) *ᵥ (z:Fin k→ℝ)) j
  rw[f,ℋ]
  simp only[ἁ,ť,í,ϊ,Ι,ó,
   ß,Ŏ,smul_apply,ContinuousLinearMap.smulRight_apply,
   innerSL_apply_apply,υ,ŏ,Ō,Ů]
  simp_rw[ĳ,è]
  rw[Κ]
  refine Ê rfl λ l _=>Ê rfl λ i _=>by ring
 rw[g,o] at e
 exact e
lemma 𝕏 {ι : Type*} {l : Filter ι} {r a c : ℝ} (d : 0 < r) (g : 0 < a) (m : |c| = r)
    {s : ι → ℝ} (b : ñ s l (𝓝 c)) (f : ∀ᶠ i in l, |s i| < r) :
    ñ (λ i => a * Ï r (s i) * s i) l atTop := by
  rcases 𝔰 m with rfl | rfl
  · have e := (𝔉 d).comp (𝓺 _ b (f.mono λ _ h => (ķ.mp h).2))
    exact (ñ.atTop_mul_pos (Ý g d) e (b.const_mul a)).congr λ i => by dsimp only [Ϥ]; ring
  · have e := (𝔐 d).comp (𝓺 _ b (f.mono λ _ h => (ķ.mp h).1))
    have j : ñ (λ i => -(a * s i)) l (𝓝 (a * r)) := by simpa [ῲ, neg_neg] using (b.const_mul a).neg
    have k := ñ.atTop_mul_pos (Ý g d) (Æ0.comp e) j
    exact k.congr λ i => by dsimp only [Ϥ]; ring
lemma Ë6 {m k : ℕ} {a : Fin m → ℝ} {u : Fin m → E k} (q : Ĥ a u) (r : Fin m → ℝ) (l : ∀ i, 0 < r i) :
    let K : Set (E k) := {x : E k | ∀ i : Fin m, |⟪u i, x⟫| < r i}
    let F : E k → E k := λ x => ∑ i : Fin m, (a i * Ï (r i) ⟪u i, x⟫) • u i
    let DF : E k → Ù (Fin k) (Fin k) ℝ := λ x => í a u (λ i => ģ (r i) ⟪u i, x⟫)
    Ὗ K ∧
    É K = É {x : E k | ∀ i : Fin m, |⟪u i, x⟫| ≤ r i} ∧
    0 < (É K).toReal ∧ É K < ⊤ ∧
    Set.InjOn F K ∧ F '' K = Ć ∧
    (∀ x ∈ K, Ρ F (ἂ (DF x)) x) ∧
    ∃ e : E k → E k, Ó e ∧ (∀ y, e y ∈ K) ∧ (∀ y, F (e y) = y) ∧ (∀ x ∈ K, e (F x) = x) := by
  intro K F DF
  let o : Set (E k) := {x : E k | ∀ i : Fin m, |⟪u i, x⟫| ≤ r i}
  have hL : Ὗ K := by
    rw [show K = ⋂ i : Fin m, {x : E k | |⟪u i, x⟫| < r i} by ext x; simp [K]]
    exact Å9 λ i => Ϭ (ϵ.comp (Ö.inner ù)) Ö
  have hP : Ὃ o := by
    rw [show o = ⋂ i : Fin m, {x : E k | |⟪u i, x⟫| ≤ r i} by ext x; simp [o]]
    exact 𝒱 λ i => ϣ (ϵ.comp (Ö.inner ù)) Ö
  have h8 : 𝔧 o := Ὲ 0 |>.mpr
    ⟨Ã (∑ i : Fin m, a i * (r i) ^ 2), λ x p => by
      rw [ἒ, Ἒ]
      have : ‖x‖ ^ 2 ≤ (Ã (∑ i : Fin m, a i * (r i) ^ 2)) ^ 2 := by
        rw [← q.sum_sq_inner x, ò (Ĝ λ i _ => Ð (q.1 i).le (Í _))]
        exact ċ λ i _ => á (by rw [← ü ⟪u i, x⟫]; exact ᾰ (by linarith [ê ⟪u i, x⟫, l i]) (p i)) (q.1 i).le
      nlinarith [Č x, Ą (∑ i : Fin m, a i * (r i) ^ 2)]⟩
  have h3 : 𝔾 o := 𝔛 hP h8
  have t2 : É K = É o := by
    have M : K ⊆ o := λ _ p i => (p i).le
    have V : É (o \ K) = 0 := measure_mono_null (λ x ⟨hcl, A⟩ => by
      obtain ⟨i, hi⟩ := 𝔂.mp A
      exact 𝕐.mpr ⟨i, (abs_eq (l i).le).mp (Ŕ (hcl i) (đ.mp hi))⟩)
      (𝖒 λ i => have hui : u i ≠ 0 := λ h => by have := q.2.1 i; rw [h, ὓ] at this; linarith
        𝖗 (ὥ (u i) hui (r i)) (ὥ (u i) hui (-(r i))))
    exact Ŕ (ŵ M) (by rw [← Set.union_sdiff_cancel M]; exact (Å8 _ _).trans (by rw [V, Ł]))
  have u1 : 0 < É K := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hL 0 λ i => by simp [l i]
    exact ġ (Metric.measure_ball_pos É 0 hε) (ŵ hb)
  have h9 : É K < ⊤ := by
    obtain ⟨R, hR⟩ := (Ὲ (0 : E k)).mp h8
    exact π (ŵ λ x p => hR λ i => (p i).le) ΐ
  have hQ : ∀ x ∈ K, Ρ F (ἂ (DF x)) x := λ x p => 𝔙 a u (λ i => Ï (r i)) (λ i => ģ (r i)) x λ i => 𝒯 (l i) (p i)
  have T : Set.InjOn F K := λ x p y hy hxy => by
    have h0 : ∑ i : Fin m, a i * (Ï (r i) ⟪u i, x⟫ - Ï (r i) ⟪u i, y⟫) * (⟪u i, x⟫ - ⟪u i, y⟫) = 0 := by
      rw [show ∑ i : Fin m, a i * (Ï (r i) ⟪u i, x⟫ - Ï (r i) ⟪u i, y⟫) * (⟪u i, x⟫ - ⟪u i, y⟫) = ⟪F x - F y, x - y⟫ by
        dsimp only [F]; rw [← ũ, ὒ]
        exact Ê rfl λ i _ => by rw [← 𝔵, ö, ή]; ring, hxy, Ż, À3]
    have hnn : ∀ i, 0 ≤ a i * (Ï (r i) ⟪u i, x⟫ - Ï (r i) ⟪u i, y⟫) * (⟪u i, x⟫ - ⟪u i, y⟫) := λ i => by
      rcases ῴ ⟪u i, x⟫ ⟪u i, y⟫ with h | h
      · exact Ò6 (𝒳 (q.1 i).le (ᾢ.mpr ((ὢ (l i)).monotoneOn (ķ.mp (p i)) (ķ.mp (hy i)) h))) (ᾢ.mpr h)
      · exact Ð (Ð (q.1 i).le (ż.mpr ((ὢ (l i)).monotoneOn (ķ.mp (hy i)) (ķ.mp (p i)) h))) (ż.mpr h)
    have heq : ∀ i, ⟪u i, x⟫ = ⟪u i, y⟫ := λ i => by
      have H := (ὧ λ j _ => hnn j).mp h0 i (Û i)
      by_contra hne; rcases 𝔳 hne with h | h
      · linarith [mul_pos_of_neg_of_neg (Ê6 (q.1 i) (𝓏.mpr (ὢ (l i) (ķ.mp (p i)) (ķ.mp (hy i)) h))) (𝓏.mpr h)]
      · linarith [Ý (Ý (q.1 i) (ŀ.mpr (ὢ (l i) (ķ.mp (hy i)) (ķ.mp (p i)) h))) (ŀ.mpr h)]
    have hsq : ‖x - y‖ ^ 2 = 0 := by rw [← q.sum_sq_inner (x - y)]; exact ϥ λ i _ => by rw [ή, heq i, Ż]; ring
    exact ᾲ.mp (ᾔ.mp (Ἲ.mp hsq))
  let Ψ : E k → ℝ := λ x => ∑ i : Fin m, a i * ĝ (r i) ⟪u i, x⟫
  have hΨc : Ó Ψ := ς _ λ i _ => Ö.mul ((Ì0 (l i)).comp (Ö.inner ù))
  have w : F '' K = Ć := by
    ext y; simp only [Ã5, Á1, iff_true]
    let C : E k → ℝ := λ x => Ψ x - ⟪y, x⟫
    have hAc : Ó C := hΨc.sub (Ö.inner ù)
    obtain ⟨b, B, U⟩ := h3.exists_isMinOn ⟨0, λ i => by simp [(l i).le]⟩ hAc.continuousOn
    have z : b ∈ K := by
      by_contra A; obtain ⟨d, H⟩ := 𝔂.mp A
      have hs0 : |⟪u d, b⟫| = r d := Ŕ (B d) (đ.mp H)
      let g : ℝ → ℝ := λ t => C ((1 - t) • b)
      have hT : ∀ t ∈ Ĭ (0 : ℝ) 1, (1 - t) • b ∈ K := λ t ⟨ht0, J⟩ i => by
        rw [Ē, ă, à (by linarith)]; nlinarith [B i, l i]
      have hgd : ∀ t ∈ Ĭ (0 : ℝ) 1, Õ g (-(∑ i : Fin m, a i * Ï (r i) ((1 - t) * ⟪u i, b⟫) * ⟪u i, b⟫) + ⟪y, b⟫) t := λ t P => by
        have e : Õ (λ s => Ψ ((1 - s) • b)) (-(∑ i : Fin m, a i * Ï (r i) ((1 - t) * ⟪u i, b⟫) * ⟪u i, b⟫)) t := by
          rw [show (λ s => Ψ ((1 - s) • b)) = λ s => ∑ i : Fin m, a i * ĝ (r i) ((1 - s) * ⟪u i, b⟫) from funext λ s => by simp [Ψ, Ē]]
          refine (Õ.fun_sum λ i _ =>
            ((𝒰 (l i) (by simpa [Ē] using hT t P i)).comp t
              ((((ě t (1 : ℝ)).sub (ÿ t)).mul_const ⟪u i, b⟫).congr_deriv (show (0 - 1) * ⟪u i, b⟫ = -⟪u i, b⟫ by ring))).const_mul (a i)).congr_deriv ?_
          rw [← K]; exact Ê rfl λ i _ => by simp; ring
        have G : Õ (λ s => ⟪y, (1 - s) • b⟫) (-⟪y, b⟫) t := by
          rw [show (λ s => ⟪y, (1 - s) • b⟫) = λ s => (1 - s) * ⟪y, b⟫ from funext λ s => Ē _ _ _]
          exact (((ě t (1 : ℝ)).sub (ÿ t)).mul_const _).congr_deriv (by ring)
        exact (e.sub G).congr_deriv (by ring)
      have hmT : ñ (λ t : ℝ => a d * Ï (r d) ((1 - t) * ⟪u d, b⟫) * ⟪u d, b⟫) (𝓝[>] 0) atTop := by
        have J := 𝕏 (l d) (q.1 d) hs0 (s := λ t : ℝ => (1 - t) * ⟪u d, b⟫)
          (by simpa using ((by fun_prop : Ó λ t : ℝ => (1 - t) * ⟪u d, b⟫).tendsto 0).mono_left (ᾄ (s := ł 0)))
          (by filter_upwards [Ί, ⅅ ϭ] with t ht0 J
              rw [ă, à (by linarith [J.2]), hs0]; nlinarith [ht0.out, l d])
        have ht2 : ñ (λ t : ℝ => (1 - t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
          have O : ῷ (λ t : ℝ => (1 - t)⁻¹) 0 := ((Ö.sub ù).continuousAt).inv₀ (by norm_num)
          simpa using O.tendsto.mono_left ᾄ
        exact (ñ.atTop_mul_pos ϭ J ht2).congr' (by
          filter_upwards [ⅅ ϭ] with t P
          have h1t : 1 - t ≠ 0 := by linarith [P.2]
          field_simp [h1t])
      obtain ⟨δ0, hδ0, hδs⟩ := Ø8.mp (eventually_nhdsWithin_iff.mp (hmT.eventually (Filter.eventually_gt_atTop ⟪y, b⟫)))
      set δ := min (δ0 / 2) (1 / 2)
      have W : 0 < δ := Ύ (half_pos hδ0) (by norm_num)
      have L : δ < 1 := π (Ῑ _ _) (by norm_num)
      obtain ⟨c, O, hcs⟩ := 𝓐 g _ W (hAc.comp ((Ö.sub ù).smul Ö)).continuousOn
        λ t P => hgd t ⟨P.1, P.2.trans L⟩
      have hci0 : ⟪y, b⟫ < a d * Ï (r d) ((1 - c) * ⟪u d, b⟫) * ⟪u d, b⟫ :=
        hδs (by rw [𝓼, Υ, à O.1]; linarith [O.2, Ϟ (δ0 / 2) (1 / 2)]) O.1
      have hsum_ge : a d * Ï (r d) ((1 - c) * ⟪u d, b⟫) * ⟪u d, b⟫ ≤ ∑ i : Fin m, a i * Ï (r i) ((1 - c) * ⟪u i, b⟫) * ⟪u i, b⟫ :=
        Ἧ (f := λ i => a i * Ï (r i) ((1 - c) * ⟪u i, b⟫) * ⟪u i, b⟫) (λ i _ => by
          have h1c : 0 < 1 - c := by linarith [O.2.trans L]
          rw [show a i * Ï (r i) ((1 - c) * ⟪u i, b⟫) * ⟪u i, b⟫ = (a i / (1 - c)) * (Ï (r i) ((1 - c) * ⟪u i, b⟫) * ((1 - c) * ⟪u i, b⟫)) by field_simp [h1c.ne']]
          exact Ð (Ο (q.1 i).le h1c.le) (𝔔 (l i) (by simpa [Ē] using hT c ⟨O.1, O.2.trans L⟩ i))) (Û d)
      have hlt : g δ < g 0 := by
        have hq : (g δ - g 0) / (δ - 0) < 0 := by linarith
        rw [Υ, div_lt_iff₀ W, Ϣ] at hq; linarith
      have hge : C b ≤ g δ := U λ i => (hT δ ⟨W, L⟩ i).le
      simp only [g, Υ, Ű] at hlt; linarith
    refine ⟨b, z, ?_⟩
    have X : ∀ v : E k, ⟪F b - y, v⟫ = 0 := λ v => by
      have hloc : IsLocalMin (λ t : ℝ => C (b + t • v)) 0 := by
        filter_upwards [(hL.preimage (Ö.add (ù.smul Ö))).mem_nhds (by simpa using z)] with t P
        simpa using U λ i => (P i).le
      have hd : Õ (λ t : ℝ => C (b + t • v)) ⟪F b - y, v⟫ 0 := by
        have e : Õ (λ t : ℝ => Ψ (b + t • v)) ⟪F b, v⟫ 0 := by
          rw [show (λ t : ℝ => Ψ (b + t • v)) = λ t => ∑ i : Fin m, a i * ĝ (r i) (⟪u i, b⟫ + t * ⟪u i, v⟫) from
            funext λ t => by simp [Ψ, ύ, Ē]]
          refine (Õ.fun_sum λ i _ =>
            ((𝒰 (l i) (by simpa using z i)).comp 0 (((ě (0 : ℝ) _).add ((ÿ 0).mul_const _)).congr_deriv (by ring))).const_mul (a i)).congr_deriv ?_
          dsimp only [F]; rw [ὒ]; exact Ê rfl λ i _ => by rw [ö]; simp; ring
        have G : Õ (λ t : ℝ => ⟪y, b + t • v⟫) ⟪y, v⟫ 0 := by
          rw [show (λ t : ℝ => ⟪y, b + t • v⟫) = λ t => ⟪y, b⟫ + t * ⟪y, v⟫ from funext λ t => by simp [ύ, Ē]]
          exact ((ě (0 : ℝ) _).add ((ÿ 0).mul_const _)).congr_deriv (by ring)
        exact (e.sub G).congr_deriv (ᾥ _ _ _).symm
      exact hloc.hasDerivAt_eq_zero hd
    exact ᾲ.mp (ᾔ.mp (Ἲ.mp (by simpa [Ĺ] using X (F b - y))))
  have Z : ∀ y, ∃ x ∈ K, F x = y := λ y => by rw [← Ã5, w]; trivial
  let e : E k → E k := λ y => ᾐ (Z y)
  have G : ∀ y, e y ∈ K := λ y => (Ὺ (Z y)).1
  have h6 : ∀ y, F (e y) = y := λ y => (Ὺ (Z y)).2
  have hX : ∀ x ∈ K, e (F x) = x := λ x p => T (G (F x)) p (h6 (F x))
  have hS : Ó e := Ὦ.mpr λ D => 𝕭.mpr λ ε hε => by
    by_contra hnc; push Not at hnc
    choose yn hyd hyf using λ n : ℕ => hnc (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
    have hyn : ñ yn atTop (𝓝 D) := ῢ.mpr λ η hη => by
      obtain ⟨N, hN⟩ := 𝕜 hη
      exact ⟨N, λ n hn => ġ (hyd n) ((Ĩ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ)) (Ñ7.mpr (by omega))).trans (by push_cast; exact hN.le))⟩
    obtain ⟨xL, Y, φ, hφm, I⟩ := h3.tendsto_subseq λ n => λ i => (G (yn n) i).le
    have S : xL ∈ K := by
      by_contra A; obtain ⟨d, H⟩ := 𝔂.mp A
      obtain ⟨R, hR⟩ := (Ὲ (0 : E k)).mp h8
      have hM : ∀ n, a d * Ï (r d) ⟪u d, e (yn (φ n))⟫ * ⟪u d, e (yn (φ n))⟫ ≤ (‖D‖ + 1) * max R 0 := λ n => by
        have hny : ‖yn (φ n)‖ ≤ ‖D‖ + 1 := by
          have : dist (yn (φ n)) D < 1 := ġ (hyd (φ n)) (Ὰ (by positivity) |>.mpr (by exact_mod_cast 𝓰 _))
          linarith [norm_sub_norm_le (yn (φ n)) D, dist_eq_norm (yn (φ n)) D]
        have hnx : ‖e (yn (φ n))‖ ≤ max R 0 := ĸ (by simpa [ἒ, Ἒ] using hR λ i => (G (yn (φ n)) i).le) (ĵ _ _)
        calc a d * Ï (r d) ⟪u d, e (yn (φ n))⟫ * ⟪u d, e (yn (φ n))⟫
            = ⟪(a d * Ï (r d) ⟪u d, e (yn (φ n))⟫) • u d, e (yn (φ n))⟫ := (ö _ _ _).symm
          _ ≤ ∑ i : Fin m, ⟪(a i * Ï (r i) ⟪u i, e (yn (φ n))⟫) • u i, e (yn (φ n))⟫ :=
              Ἧ (f := λ i => ⟪(a i * Ï (r i) ⟪u i, e (yn (φ n))⟫) • u i, e (yn (φ n))⟫)
                (λ i _ => by rw [ö, Ę]; exact Ð (q.1 i).le (𝔔 (l i) (G _ i))) (Û d)
          _ = ⟪yn (φ n), e (yn (φ n))⟫ := by rw [← ὒ]; exact ī (⟪·, _⟫) (h6 _)
          _ ≤ (‖D‖ + 1) * max R 0 := (real_inner_le_norm _ _).trans (Ă hny hnx (Č _) (by positivity))
      have hkZ := 𝕏 (l d) (q.1 d) (Ŕ (Y d) (đ.mp H))
        (((Ö.inner ù).tendsto xL).comp I) (Ú λ n => G (yn (φ n)) d)
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp hkZ ((‖D‖ + 1) * max R 0 + 1)).exists
      dsimp only [Ϥ, 𝓈] at hN; linarith [hM N]
    have hp2 : ñ (λ n => F (e (yn (φ n)))) atTop (𝓝 (F xL)) := ((hQ xL S).continuousAt.tendsto).comp I
    simp_rw [h6] at hp2
    have hFx : F xL = D := Å1 hp2 (hyn.comp hφm.tendsto_atTop)
    rw [show xL = e D by rw [← hFx, hX xL S]] at I
    obtain ⟨N, hN⟩ := ῢ.mp I ε hε
    exact đ.mpr (hyf (φ N)) (hN N ĩ)
  exact ⟨hL, t2, Ô4 u1.ne' h9.ne, h9, T, w, hQ, e, hS, G, h6, hX⟩
theorem ⅎ {m k : ℕ} {a : Fin m → ℝ} {u : Fin m → E k} (w : Ĥ a u) (r : Fin m → ℝ) (N : ∀ i, 0 < r i) :
    let K : Set (E k) := {x : E k | ∀ i : Fin m, |⟪u i, x⟫| < r i}
    let V : ℝ := (É K).toReal
    let B : ℝ := ∏ i : Fin m, (2 * r i) ^ (a i)
    let δ : ℝ := Æ (B / V)
    0 < V ∧ V ≤ B ∧ 0 ≤ δ ∧
    É K = É {x : E k | ∀ i : Fin m, |⟪u i, x⟫| ≤ r i} ∧
    ∃ X : E k → E k, Į X ∧ (∀ g, X g ∈ K) ∧
      Ø (λ g : E k => ý a u (λ i => Æ (ģ (r i) ⟪u i, X g⟫)) * È g) ∧
      Ø (λ g : E k => (∑ i : Fin m, a i * (Ï (r i) ⟪u i, X g⟫ - ⟪u i, g⟫) ^ 2) * È g) ∧
      (∀ i : Fin m, Ø (λ g : E k => (Ï (r i) ⟪u i, X g⟫ - ⟪u i, g⟫) ^ 2 * È g)) ∧
      (∀ i j : Fin m, Ø (λ g : E k => û |Æ (ģ (r i) ⟪u i, X g⟫) - Æ (ģ (r j) ⟪u j, X g⟫)| * È g)) ∧
      (∫ g : E k, (∑ i : Fin m, a i * (Ï (r i) ⟪u i, X g⟫ - ⟪u i, g⟫) ^ 2) * È g) +
        2 * (∫ g : E k, ý a u (λ i => Æ (ģ (r i) ⟪u i, X g⟫)) * È g) ≤ 2 * δ := by
  intro K V B δ
  obtain ⟨hM, hopen, Δ, hKfin, hInj, L, hDF, b, h0c, h0K, I, hh0F⟩ := Ë6 w r N
  have Y : 0 < B := ϲ λ i _ => Ļ (Ý ř (N i)) _
  let F : E k → E k := λ x => ∑ i : Fin m, (a i * Ï (r i) ⟪u i, x⟫) • u i
  let D : E k → Ù (Fin k) (Fin k) ℝ := λ x => í a u (λ i => ģ (r i) ⟪u i, x⟫)
  have n : ∀ x, (D x).PosDef := λ x => w.frameMat_posDef λ i => 𝒲 (N i)
  let c : E k → Fin m → ℝ := λ x i => Æ (ģ (r i) ⟪u i, x⟫)
  let o : E k → ℝ := λ x => (∑ i : Fin m, a i * (Ï (r i) ⟪u i, x⟫) ^ 2) - ‖F x‖ ^ 2
  have p : ∀ x i, c x i = -Æ (2 * r i) + Æ (Ã (2 * Ä)) + (Ï (r i) ⟪u i, x⟫) ^ 2 / 2 := λ x i => by
    dsimp only [c]; rw [ģ, Ÿ, ő (Ý ř (N i)).ne' (å _).ne']; unfold Å
    rw [ő (𝕴 (ä.mpr (by positivity)).ne') (ë _).ne', Ÿ, Ϡ]; ring
  have s : ∀ x, 0 ≤ o x := λ x => by
    have G : ‖F x‖ ^ 2 = ∑ i : Fin m, a i * Ï (r i) ⟪u i, x⟫ * ⟪u i, F x⟫ := by
      rw [← Ĺ]; change ⟪∑ i, _, F x⟫ = _; rw [ὒ]; exact Ê rfl λ i _ => ö _ _ _
    have U : 0 ≤ ∑ i : Fin m, a i * (Ï (r i) ⟪u i, x⟫ - ⟪u i, F x⟫) ^ 2 := Ĝ λ i _ => Ð (w.1 i).le (Í _)
    simp_rw [show ∀ i, a i * (Ï (r i) ⟪u i, x⟫ - ⟪u i, F x⟫) ^ 2 = a i * (Ï (r i) ⟪u i, x⟫) ^ 2 - 2 * (a i * Ï (r i) ⟪u i, x⟫ * ⟪u i, F x⟫) + a i * ⟪u i, F x⟫ ^ 2 from λ _ => by ring,
      ę, ũ, ← è] at U
    rw [← G, w.sum_sq_inner (F x)] at U; dsimp only [o]; linarith
  have hT : ∀ x, È (F x) * (D x).det = (1 / B) * Á (ý a u (c x) + o x / 2) := λ x => by
    have hdet : 0 < (D x).det := (n x).det_pos
    refine Real.log_injOn_pos (Ý (Ě _) hdet) (Ý (ᾃ.mpr Y) (ë _)) ?_
    rw [ő (Ě _).ne' hdet.ne', ő (ᾃ.mpr Y).ne' (ë _).ne', Ϡ, Γ, Ÿ,
      ῡ, ő (Ἂ (ď.mpr (ä.mpr (by positivity))) k).ne' (ë _).ne', Ὄ, Ÿ, Ϡ,
      show D x = í a u (λ i => Á (c x i)) by dsimp only [D, c]; congr 1; ext i; exact (ℭ (𝒲 (N i))).symm]
    unfold ý
    have hlogB : Æ B = ∑ i : Fin m, a i * Æ (2 * r i) := by
      dsimp only [B]; rw [𝓧 λ i _ => (Ļ (Ý ř (N i)) _).ne']
      exact Ê rfl λ i _ => 𝓦 (Ý ř (N i)) _
    have hsum : ∑ i : Fin m, a i * c x i = -Æ B + (k : ℝ) * Æ (Ã (2 * Ä)) + (1 / 2 : ℝ) * ∑ i : Fin m, a i * (Ï (r i) ⟪u i, x⟫) ^ 2 := by
      simp_rw [p, show ∀ i, a i * (-Æ (2 * r i) + Æ (Ã (2 * Ä)) + (Ï (r i) ⟪u i, x⟫) ^ 2 / 2) =
        -(a i * Æ (2 * r i)) + a i * Æ (Ã (2 * Ä)) + (1 / 2 : ℝ) * (a i * (Ï (r i) ⟪u i, x⟫) ^ 2) from λ _ => by ring,
        ę, K, ← ĳ, ← è, w.sum_weights, hlogB]
    dsimp only [o]; linarith
  have hw1 : ∀ g : E k → ℝ≥0∞, ∫⁻ y : E k, g y = ∫⁻ x in K, Ë (D x).det * g (F x) := λ g => by
    have hv := 𝒜 É hM.measurableSet (λ x hx => (hDF x hx).hasFDerivWithinAt) hInj g
    rw [L, ᾀ] at hv; rw [hv]
    exact setLIntegral_congr_fun hM.measurableSet λ x _ => by rw [𝓞, à (n x).det_pos]
  have hwA : ∀ g : E k → ℝ, ∫ y : E k, g y = ∫ x in K, (D x).det * g (F x) := λ g => by
    have hv := Ç5 É hM.measurableSet (λ x hx => (hDF x hx).hasFDerivWithinAt) hInj g
    rw [L, ᾀ] at hv; rw [hv]
    exact 𝔅 hM.measurableSet λ x _ => by rw [𝓞, à (n x).det_pos, ó]
  have hVB : V ≤ B := (𝓜 Y.le).mp <| by
    rw [Ó3 hKfin.ne]
    calc É K = ∫⁻ _ in K, (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ x in K, Ë (B * (È (F x) * (D x).det)) := setLIntegral_mono' hM.measurableSet λ x _ => by
          rw [hT x, show B * (1 / B * Á (ý a u (c x) + o x / 2)) = Á (ý a u (c x) + o x / 2) by field_simp [Y.ne'], ← ℯ]
          exact ŋ (Ç4 (ᾒ (Ἴ w _) (by linarith [s x])))
      _ = Ë B * ∫⁻ x in K, Ë (D x).det * Ë (È (F x)) := by
          simp_rw [ň Y.le, ň (Ě _).le, ú (Ë (È _)), ℜ _ _ ϋ]
      _ = Ë B := by rw [← hw1 λ y => Ë (È y), 𝕘, ç]
  have hδnn : 0 ≤ δ := 𝓯 ((Ᾱ Δ).mpr hVB)
  let ρE : E k → ℝ := λ y => (V * (D (b y)).det)⁻¹
  let ρpi : (Fin k → ℝ) → ℝ := λ y => ρE (Î 2 y)
  have H : ∀ i, Ó λ y : E k => Ï (r i) ⟪u i, b y⟫ := λ i =>
    Ὦ.mpr λ y => ῷ.comp (f := λ z : E k => ⟪u i, b z⟫) (𝒯 (N i) (h0K y i)).continuousAt (Ö.inner h0c).continuousAt
  have R : ∀ i, Ó λ y : E k => ģ (r i) ⟪u i, b y⟫ := λ i => by
    simp_rw [ģ]; exact Ó.inv₀ (Ö.mul (Ģ.comp (H i))) λ y => (Ý (Ý ř (N i)) (å _)).ne'
  have v : Ó ρE := Ó.inv₀ (Ö.mul (𝒶 λ r' c' => by
    rw [show (λ y : E k => D (b y) r' c') = λ y => ∑ i : Fin m, a i * ģ (r i) ⟪u i, b y⟫ * ß (u i) r' c' from funext λ y => by simp [D, í, ϊ, Ι]]
    exact ς _ λ i _ => (Ö.mul (R i)).mul Ö)) λ y => (Ý Δ (n (b y)).det_pos).ne'
  have d : ∀ y, 0 < ρE y := λ y => ď.mpr (Ý Δ (n (b y)).det_pos)
  have e : ∀ y, Á (ý a u (c (b y)) + o (b y) / 2) * ρE y = (B / V) * È y := λ y => by
    have G := hT (b y); rw [show F (b y) = y from I y] at G
    have U : Á (ý a u (c (b y)) + o (b y) / 2) = B * (È y * (D (b y)).det) := by rw [G]; field_simp [Y.ne']
    dsimp only [ρE]; rw [U]; field_simp [Δ.ne', (n (b y)).det_pos.ne']
  have J : ∀ y, ρE y ≤ (B / V) * È y := λ y => by
    have G : 1 ≤ Á (ý a u (c (b y)) + o (b y) / 2) := Ç4 (ᾒ (Ἴ w _) (by linarith [s (b y)]))
    nlinarith [e y, d y]
  have O : ∫ y : E k, ρE y = 1 := by
    rw [hwA, 𝔅 hM.measurableSet λ x hx => show (D x).det * ρE (F x) = V⁻¹ by
      dsimp only [ρE]; rw [hh0F x hx]; field_simp [Δ.ne', (n x).det_pos.ne'], 𝕖, ó, ὺ]
    exact Ϩ Δ.ne'
  have hlogρ : ∀ y, Æ (ρE y / È y) = δ - ý a u (c (b y)) - o (b y) / 2 := λ y => by
    rw [show ρE y / È y = (B / V) * Á (-(ý a u (c (b y)) + o (b y) / 2)) by
      rw [Ç3, div_eq_iff (Ě y).ne']
      apply mul_right_cancel₀ (ë (ý a u (c (b y)) + o (b y) / 2)).ne'
      rw [ú (ρE y), e y]; field_simp [(ë _).ne'],
      ő (î Y Δ).ne' (ë _).ne', Ϡ]; dsimp only [δ]; ring
  have hC := Ἦ (Fin k)
  obtain ⟨Spi, hSpim, hSpip, hSpiW⟩ := Ñ2 k ρpi (v.comp (ό 2 (λ _ : Fin k => ℝ))) (λ _ => d _)
    ⟨B / V, î Y Δ, λ y => J _⟩
    ((hC.integral_comp (Ľ 2 (Fin k → ℝ)).measurableEmbedding ρE).trans O)
  let S : E k → E k := λ g => Î 2 (Spi g.ofLp)
  let X : E k → E k := λ g => b (S g)
  have A : Į S := (ό 2 (λ _ : Fin k => ℝ)).measurable.comp (hSpim.comp (𝕿 2 (λ _ : Fin k => ℝ)).measurable)
  have hSp : ∀ f : E k → ℝ≥0∞, Į f → ∫⁻ g : E k, f (S g) * Ë (È g) = ∫⁻ y : E k, f y * Ë (ρE y) := λ f hf => by
    rw [← hC.lintegral_comp_emb (Ľ 2 (Fin k → ℝ)).measurableEmbedding (λ g => f (S g) * Ë (È g)),
      ← hC.lintegral_comp_emb (Ľ 2 (Fin k → ℝ)).measurableEmbedding (λ y => f y * Ë (ρE y))]
    exact hSpip (λ y => f (Î 2 y)) (hf.comp (ό 2 (λ _ : Fin k => ℝ)).measurable)
  have hQ : ∀ {h : E k → ℝ}, Į h → (∀ y, 0 ≤ h y) → Ø (λ y => h y * ρE y) →
      Ø (λ g => h (S g) * È g) ∧ ∫ g, h (S g) * È g = ∫ y, h y * ρE y :=
    λ hm hnn hi => 𝓾 A Ἣ.measurable (λ g => (Ě g).le) (λ y => (d y).le) hSp hm hnn hi
  have C : ∀ i, Ó λ y : E k => c (b y) i := λ i => (R i).log λ _ => (𝒲 (N i)).ne'
  have hu0c : Ó λ y : E k => ý a u (c (b y)) :=
    ((𝒶 λ r' c' => by
      rw [show (λ y : E k => í a u (λ i => Á (c (b y) i)) r' c') = λ y => ∑ i : Fin m, a i * Á (c (b y) i) * ß (u i) r' c' from funext λ y => by simp [í, ϊ, Ι]]
      exact ς _ λ i _ => (Ö.mul (Á0.comp (C i))).mul Ö).log
      λ _ => (w.frameMat_posDef λ _ => ë _).det_pos.ne').sub (ς _ λ i _ => Ö.mul (C i))
  have W : Ó λ y : E k => o (b y) :=
    (ς _ λ i _ => Ö.mul ((H i).pow 2)).sub (by
      rw [show (λ y : E k => ‖F (b y)‖ ^ 2) = λ y => ‖y‖ ^ 2 from funext λ y => by rw [show F (b y) = y from I y]]
      exact À4.pow 2)
  have t : ∀ y, (ý a u (c (b y)) + o (b y) / 2) * ρE y ≤ (B / V) * È y := λ y =>
    (ĺ (by linarith [ὼ (ý a u (c (b y)) + o (b y) / 2)]) (d y).le).trans_eq (e y)
  have hN : Ø λ y : E k => ý a u (c (b y)) * ρE y :=
    (ὗ.const_mul (B / V)).mono' (hu0c.mul v).aestronglyMeasurable
      (Ú λ y => by rw [ã, ą (Ð (Ἴ w _) (d y).le)]; nlinarith [t y, s (b y), d y])
  have hU : Ø λ y : E k => o (b y) * ρE y :=
    (ὗ.const_mul (2 * (B / V))).mono' (W.mul v).aestronglyMeasurable
      (Ú λ y => by rw [ã, ą (Ð (s _) (d y).le)]; nlinarith [t y, Ἴ w (c (b y)), d y])
  have P : Ø ρE := (ὗ.const_mul (B / V)).mono' v.aestronglyMeasurable
    (Ú λ y => by rw [ã, à (d y)]; exact J y)
  have hKL : ∫ y : E k, Æ (ρE y / È y) * ρE y = δ - (∫ y : E k, ý a u (c (b y)) * ρE y) - (1 / 2 : ℝ) * ∫ y : E k, o (b y) * ρE y := by
    have hsub : Ø λ y : E k => δ * ρE y - ý a u (c (b y)) * ρE y := (P.const_mul δ).sub hN
    rw [show (λ y : E k => Æ (ρE y / È y) * ρE y) = λ y => (δ * ρE y - ý a u (c (b y)) * ρE y) - (1 / 2 : ℝ) * (o (b y) * ρE y) from
      funext λ y => by rw [hlogρ y]; ring,
      𝓳 hsub (hU.const_mul (1 / 2)), 𝓳 (P.const_mul δ) hN, ć, ć, O, ç]
  have 𝓪 : ∫ g : E k, ‖S g - g‖ ^ 2 * È g ≤ 2 * ∫ y : E k, Æ (ρE y / È y) * ρE y := by
    rw [← hC.integral_comp (Ľ 2 (Fin k → ℝ)).measurableEmbedding (λ g : E k => ‖S g - g‖ ^ 2 * È g),
      ← hC.integral_comp (Ľ 2 (Fin k → ℝ)).measurableEmbedding (λ y : E k => Æ (ρE y / È y) * ρE y)]
    simpa only [ĕ, S, È, ρpi, 𝓙, MeasurableEquiv.coe_toLp, PiLp.sub_apply] using hSpiW
  have q : ∀ g, ∑ i : Fin m, a i * (Ï (r i) ⟪u i, X g⟫ - ⟪u i, g⟫) ^ 2 = o (X g) + ‖S g - g‖ ^ 2 := λ g => by
    have G : ∑ i : Fin m, a i * Ï (r i) ⟪u i, X g⟫ * ⟪u i, g⟫ = ⟪S g, g⟫ := by
      rw [← I (S g)]; dsimp only [F]; rw [ὒ]; exact Ê rfl λ i _ => (ö _ _ _).symm
    simp_rw [show ∀ i, a i * (Ï (r i) ⟪u i, X g⟫ - ⟪u i, g⟫) ^ 2 = a i * (Ï (r i) ⟪u i, X g⟫) ^ 2 - 2 * (a i * Ï (r i) ⟪u i, X g⟫ * ⟪u i, g⟫) + a i * ⟪u i, g⟫ ^ 2 from λ _ => by ring,
      ę, ũ, ← è, G, w.sum_sq_inner g]
    dsimp only [o, X]; rw [show F (b (S g)) = S g from I (S g), Ἱ]; ring
  obtain ⟨hJ_i, hJ_eq⟩ := hQ hu0c.measurable (λ _ => Ἴ w _) hN
  obtain ⟨Z, h6_eq⟩ := hQ W.measurable (λ _ => s _) hU
  have hpG : Ø λ g : E k => ‖g‖ ^ 2 * È g :=
    (((ἰ (Fin k)).integrable_comp_emb (Ľ 2 (Fin k → ℝ)).symm.measurableEmbedding).mpr (𝒞 k)).congr
      (Ú λ y => by change (∑ j : Fin k, (y j) ^ 2) * È y = ‖y‖ ^ 2 * È y; rw [ĕ])
  have M : Ø λ g : E k => ‖S g - g‖ ^ 2 * È g := by
    have G := (hQ (h := λ y : E k => ‖y‖ ^ 2) (À4.pow 2).measurable (λ _ => Í _) ((hpG.const_mul (B / V)).mono' ((À4.pow 2).mul v).aestronglyMeasurable
      (Ú λ y => by rw [ã, ą (Ð (Í _) (d y).le)]; nlinarith [J y, Í ‖y‖]))).1
    refine ((G.add hpG).const_mul 2).mono' (((A.sub ℊ).norm.pow_const 2).mul Ἣ.measurable).aestronglyMeasurable
      (Ú λ g => by
        rw [ã, ą (Ð (Í _) (Ě g).le)]
        have : ‖S g - g‖ ^ 2 ≤ 2 * (‖S g‖ ^ 2 + ‖g‖ ^ 2) := by nlinarith [norm_sub_le (S g) g, Í (‖S g‖ - ‖g‖), Č (S g - g), Č (S g), Č g]
        show ‖S g - g‖ ^ 2 * È g ≤ 2 * (‖S g‖ ^ 2 * È g + ‖g‖ ^ 2 * È g); nlinarith [Ě g])
  have T : Ø λ g : E k => (∑ i : Fin m, a i * (Ï (r i) ⟪u i, X g⟫ - ⟪u i, g⟫) ^ 2) * È g :=
    (Z.add M).congr (Ú λ g => by dsimp only [Ä1]; rw [q g, add_mul])
  have hSi : ∀ i, Ø λ g : E k => (Ï (r i) ⟪u i, X g⟫ - ⟪u i, g⟫) ^ 2 * È g := λ i =>
    (T.const_mul (a i)⁻¹).mono' (((((H i).measurable.comp A).sub (Ö.inner ù).measurable).pow_const 2).mul Ἣ.measurable).aestronglyMeasurable
      (Ú λ g => by
        rw [ã, ą (Ð (Í _) (Ě g).le)]
        have G : a i * (Ï (r i) ⟪u i, X g⟫ - ⟪u i, g⟫) ^ 2 ≤ ∑ j : Fin m, a j * (Ï (r j) ⟪u j, X g⟫ - ⟪u j, g⟫) ^ 2 :=
          Ἧ (f := λ j => a j * (Ï (r j) ⟪u j, X g⟫ - ⟪u j, g⟫) ^ 2) (λ j _ => Ð (w.1 j).le (Í _)) (Û i)
        have U := á G (ď.mpr (w.1 i)).le
        rw [← Ę, ϒ (w.1 i).ne', þ] at U
        linarith [ĺ U (Ě g).le])
  have hPij : ∀ i j, Ø λ g : E k => û |c (X g) i - c (X g) j| * È g := λ i j => by
    have ht2 : ∀ l, Ø λ g : E k => (Ï (r l) ⟪u l, X g⟫) ^ 2 * È g := λ l =>
      (((hSi l).add (hpG.mono' ((((Ö : Ó λ _ : E k => u l).inner ù).pow 2).mul Ἣ).aestronglyMeasurable
        (Ú λ g => by
          dsimp only [Pi.mul_apply, Pi.pow_apply, 𝓈]; rw [ã, ą (Ð (Í _) (Ě g).le)]
          have G := ϯ (u l) g; rw [w.2.1 l, þ] at G
          exact ĺ (by nlinarith [ü ⟪u l, g⟫, ê ⟪u l, g⟫, Č g]) (Ě g).le))).const_mul 2).mono'
        ((((H l).measurable.comp A).pow_const 2).mul Ἣ.measurable).aestronglyMeasurable
        (Ú λ g => by
          rw [ã, ą (Ð (Í _) (Ě g).le)]
          show (Ï (r l) ⟪u l, X g⟫) ^ 2 * È g ≤ 2 * ((Ï (r l) ⟪u l, X g⟫ - ⟪u l, g⟫) ^ 2 * È g + ⟪u l, g⟫ ^ 2 * È g)
          nlinarith [Í (Ï (r l) ⟪u l, X g⟫ - 2 * ⟪u l, g⟫), Ě g])
    set Cij := |Æ (2 * r j) - Æ (2 * r i)|
    refine ((ὗ.const_mul Cij).add (((ht2 i).add (ht2 j)).const_mul (1 / 2))).mono'
      ((((by unfold û; fun_prop : Ó û).measurable.comp (((C i).measurable.comp A).sub ((C j).measurable.comp A)).abs).mul Ἣ.measurable)).aestronglyMeasurable
      (Ú λ g => by
        rw [ã, ą (Ð (𝖈 (ê _)) (Ě g).le)]
        have hr6 : û |c (X g) i - c (X g) j| ≤ |c (X g) i - c (X g) j| := by unfold û; linarith [Ζ.mpr (neg_nonpos.mpr (ê (c (X g) i - c (X g) j)))]
        have hzd : c (X g) i - c (X g) j = (Æ (2 * r j) - Æ (2 * r i)) + ((Ï (r i) ⟪u i, X g⟫) ^ 2 / 2 - (Ï (r j) ⟪u j, X g⟫) ^ 2 / 2) := by
          rw [p, p]; ring
        have G := Ä4 (Æ (2 * r j) - Æ (2 * r i)) ((Ï (r i) ⟪u i, X g⟫) ^ 2 / 2 - (Ï (r j) ⟪u j, X g⟫) ^ 2 / 2)
        have U : |(Ï (r i) ⟪u i, X g⟫) ^ 2 / 2 - (Ï (r j) ⟪u j, X g⟫) ^ 2 / 2| ≤ (Ï (r i) ⟪u i, X g⟫) ^ 2 / 2 + (Ï (r j) ⟪u j, X g⟫) ^ 2 / 2 := by
          rw [Ħ]; constructor <;> nlinarith [Í (Ï (r i) ⟪u i, X g⟫), Í (Ï (r j) ⟪u j, X g⟫)]
        have h3 : |c (X g) i - c (X g) j| ≤ Cij + ((Ï (r i) ⟪u i, X g⟫) ^ 2 / 2 + (Ï (r j) ⟪u j, X g⟫) ^ 2 / 2) := by rw [hzd]; linarith
        show û |c (X g) i - c (X g) j| * È g ≤ Cij * È g + (1 / 2 : ℝ) * ((Ï (r i) ⟪u i, X g⟫) ^ 2 * È g + (Ï (r j) ⟪u j, X g⟫) ^ 2 * È g)
        nlinarith [Ě g])
  refine ⟨Δ, hVB, hδnn, hopen, X, h0c.measurable.comp A, λ g => h0K (S g), hJ_i, T, hSi, hPij, ?_⟩
  rw [show ∫ g : E k, (∑ i : Fin m, a i * (Ï (r i) ⟪u i, X g⟫ - ⟪u i, g⟫) ^ 2) * È g = (∫ g : E k, o (X g) * È g) + ∫ g : E k, ‖S g - g‖ ^ 2 * È g by
    rw [← ϓ Z M]; exact Ὀ (Ú λ g => by dsimp only; rw [q g, add_mul]),
    h6_eq, hJ_eq]
  linarith [𝓪, hKL]
lemma È1 {m d:ℕ} {b:Fin m→ℝ} {v:Fin m→ E d}
  (g:Ĥ b v) (f:Fin m→ℝ→ℝ) (l:∀ i,Ā (f i)) :
  ∫⁻ t:E d,Ë (∏ i:Fin m,(f i ⟪v i,t⟫)^(b i)) ≤ 1:=by
 let T:Fin m→ℝ→ℝ:=λ i s=>œ (f i) Å s
 let n:Fin m→ℝ→ℝ:=λ i s=>f i s/Å (T i s)
 have X:∀ i s,Õ (T i) (n i s) s:=λ i s =>
  ὴ (l i) Ş s
 have A:∀ i s,0< n i s:=λ i s=>î ((l i).pos s) (å _)
 let F:E d→ E d:=λ t=>∑ i:Fin m,(b i*T i ⟪v i,t⟫) • v i
 let k:E d→Ù (Fin d) (Fin d) ℝ:=λ t=>í b v (λ i=>n i ⟪v i,t⟫)
 have q:∀ t:E d,(k t).PosDef:=λ t=>g.frameMat_posDef λ i=>A i _
 have D:∀ t:E d,Ρ F (ἂ (k t)) t:=λ t =>
  𝔙 b v T n t (λ i=>X i ⟪v i,t⟫)
 have G:Function.Injective F:=by
  intro c a K
  have C:⟪F c-F a,c-a⟫=0:=by rw[K,Ż,À3]
  have N:⟪F c-F a,c-a⟫ =
    ∑ i:Fin m,b i*(T i ⟪v i,c⟫ - T i ⟪v i,a⟫)*(⟪v i,c⟫ - ⟪v i,a⟫):=by
   dsimp only[F];rw[←ũ,ὒ]
   refine Ê rfl λ i _=>by rw[←𝔵,ö,ή];ring
  rw[N] at C
  have h:∀ i,StrictMono (T i):=λ i=>Ὶ (l i) Ş
  have x:∀ i,0 ≤ b i*(T i ⟪v i,c⟫ - T i ⟪v i,a⟫)*(⟪v i,c⟫ - ⟪v i,a⟫):=λ i=>by
   rcases ῴ ⟪v i,c⟫ ⟪v i,a⟫ with e | e
   ·exact Ò6
     (𝒳 (g.1 i).le (ᾢ.mpr ((h i).monotone e))) (ᾢ.mpr e)
   ·exact Ð (Ð (g.1 i).le (ż.mpr ((h i).monotone e))) (ż.mpr e)
  have V:∀ i,⟪v i,c⟫=⟪v i,a⟫:=λ i=>by
   have P:=(ὧ λ j _=>x j).mp C i (Û i)
   by_contra w
   rcases 𝔳 w with o | p
   ·have:0< b i*(T i ⟪v i,c⟫ - T i ⟪v i,a⟫)*(⟪v i,c⟫ - ⟪v i,a⟫) :=
     mul_pos_of_neg_of_neg (Ê6 (g.1 i) (𝓏.mpr (h i o))) (𝓏.mpr o)
    linarith
   ·have:0< b i*(T i ⟪v i,c⟫ - T i ⟪v i,a⟫)*(⟪v i,c⟫ - ⟪v i,a⟫) :=
     Ý (Ý (g.1 i) (ŀ.mpr (h i p))) (ŀ.mpr p)
    linarith
  have M:‖c-a‖^2=0:=by
   rw[←g.sum_sq_inner (c-a)]
   refine ϥ λ i _=>by rw[ή,V i,Ż,Τ Ν,Ď]
  exact ᾲ.mp (ᾔ.mp (Ἲ.mp M))
 have u:∀ t:E d,∏ i:Fin m,(f i ⟪v i,t⟫)^(b i) ≤ È (F t)*(k t).det:=by
  intro t
  let z:Fin m→ℝ:=λ i=>Æ (n i ⟪v i,t⟫)
  have O:k t=í b v (λ i=>Á (z i)):=by
   dsimp only[k,z];congr 1;ext i;exact (ℭ (A i _)).symm
  have Z:0 ≤ (∑ i:Fin m,b i*(T i ⟪v i,t⟫)^2) - ‖F t‖^2:=by
   have H:‖F t‖^2=∑ i:Fin m,b i*T i ⟪v i,t⟫*⟪v i,F t⟫:=by
    rw[←Ĺ]
    change ⟪∑ i:Fin m,(b i*T i ⟪v i,t⟫) • v i,F t⟫=_
    rw[ὒ];refine Ê rfl λ i _=>ö _ _ _
   have U:0 ≤ ∑ i:Fin m,b i*(T i ⟪v i,t⟫ - ⟪v i,F t⟫)^2 :=
    Ĝ λ i _=>Ð (g.1 i).le (Í _)
   have S:∑ i:Fin m,b i*(T i ⟪v i,t⟫ - ⟪v i,F t⟫)^2 =
     (∑ i:Fin m,b i*(T i ⟪v i,t⟫)^2)-2*(∑ i:Fin m,b i*T i ⟪v i,t⟫*⟪v i,F t⟫) +
     ∑ i:Fin m,b i*⟪v i,F t⟫^2:=by
    have r:∀ i,b i*(T i ⟪v i,t⟫ - ⟪v i,F t⟫)^2 =
      b i*(T i ⟪v i,t⟫)^2-2*(b i*T i ⟪v i,t⟫*⟪v i,F t⟫)+b i*⟪v i,F t⟫^2:=λ i=>by ring
    simp_rw[r,ę,ũ,←è]
   rw[S,←H,g.sum_sq_inner (F t)] at U;linarith
  have I:0<∏ i:Fin m,(f i ⟪v i,t⟫)^(b i) :=
   ϲ λ i _=>Ļ ((l i).pos _) _
  have W:0<È (F t)*(k t).det:=Ý (Ě _) (q t).det_pos
  rw[←Õ6 I W]
  rw[𝓧 λ i _=>(Ļ ((l i).pos _) _).ne',
   ő (Ě _).ne' (q t).det_pos.ne',
   ῡ,ő (Ἂ (ď.mpr (ä.mpr (by positivity))) d).ne' (ë _).ne',
   Ὄ,Ÿ,Ϡ,O]
  have R:=Ἴ g z
  unfold ý at R
  have Y:∑ i:Fin m,b i*z i =
    (∑ i:Fin m,b i*Æ (f i ⟪v i,t⟫))+(d:ℝ)*Æ (Ã (2*Ä)) +
     (1/2:ℝ)*∑ i:Fin m,b i*(T i ⟪v i,t⟫)^2:=by
   have L:∀ i,z i=Æ (f i ⟪v i,t⟫)+Æ (Ã (2*Ä))+(T i ⟪v i,t⟫)^2/2:=λ i=>by
    dsimp only[z,n,Å]
    rw[ᾡ ((l i).pos _).ne' (by positivity),
     ő (𝕴 (ä.mpr (by positivity)).ne') (ë _).ne',
     Ÿ,Ϡ];ring
   simp_rw[L]
   have r:∀ i,b i*(Æ (f i ⟪v i,t⟫)+Æ (Ã (2*Ä))+(T i ⟪v i,t⟫)^2/2) =
     b i*Æ (f i ⟪v i,t⟫)+b i*Æ (Ã (2*Ä)) +
      (1/2:ℝ)*(b i*(T i ⟪v i,t⟫)^2):=λ i=>by ring
   simp_rw[r,ę,←ĳ,←è,g.sum_weights]
  have J:∑ i:Fin m,Æ ((f i ⟪v i,t⟫)^(b i))=∑ i:Fin m,b i*Æ (f i ⟪v i,t⟫) :=
   Ê rfl λ i _=>𝓦 ((l i).pos _) _
  rw[J]
  linarith
 calc
  ∫⁻ t:E d,Ë (∏ i:Fin m,(f i ⟪v i,t⟫)^(b i))
   ≤ ∫⁻ t:E d,Ë (k t).det*Ë (È (F t)):=by
    refine ι λ t=>?_
    rw[←ň (q t).det_pos.le,ú (k t).det]
    exact ŋ (u t)
  _=∫⁻ y in F '' Ć,Ë (È y):=by
    have B:=𝒜 É Œ.univ
     (λ t _=>(D t).hasFDerivWithinAt) G.injOn (λ y=>Ë (È y))
    rw[ᾀ] at B
    rw[B]
    refine ᾠ λ t=>?_
    rw[𝓞,à (q t).det_pos]
  _ ≤ ∫⁻ y:E d,Ë (È y):=Ä9 _ _
  _=1:=𝕘
theorem Ì8 {m d:ℕ} {b:Fin m→ℝ} {v:Fin m→ E d}
  (j:Ĥ b v) (f:Fin m→ℝ→ℝ)
  (u:∀ i,Ó (f i)) (a:∀ i s,0 ≤ f i s) (o:∀ i,Ø (f i)) :
  ∫⁻ t:E d,Ë (∏ i:Fin m,(f i ⟪v i,t⟫)^(b i)) ≤
   Ë (∏ i:Fin m,(∫ s:ℝ,f i s)^(b i)):=by
 have y:∀ ε:ℝ,0<ε →
   ∫⁻ t:E d,Ë (∏ i:Fin m,(f i ⟪v i,t⟫)^(b i)) ≤
    Ë (∏ i:Fin m,((∫ s:ℝ,f i s)+ε)^(b i)):=by
  intro ε e
  let I:Fin m→ℝ:=λ i=>(∫ s:ℝ,f i s)+ε
  have c:∀ i,0< I i:=λ i=>Í5 (ž (a i)) e
  let g:Fin m→ℝ→ℝ:=λ i s=>(f i s+ε*Å s)/I i
  have n:∀ i,Ā (g i):=λ i =>
   ⟨((u i).add (Ö.mul Ģ)).div_const (I i),
   λ s=>î (Í5 (a i s) (Ý e (å s))) (c i),
   ((o i).add (Ŧ.const_mul ε)).div_const (I i),
   by
      dsimp only[g,I];rw[ὕ,ϓ (o i) (Ŧ.const_mul ε),
      ć,Ἥ,ç,ὃ (c i).ne']⟩
  have l:=È1 j g n
  have w:0<∏ i:Fin m,(I i)^(b i):=ϲ λ i _=>Ļ (c i) _
  calc
   ∫⁻ t:E d,Ë (∏ i:Fin m,(f i ⟪v i,t⟫)^(b i))
    ≤ ∫⁻ t:E d,Ë ((∏ i:Fin m,(I i)^(b i))*∏ i:Fin m,(g i ⟪v i,t⟫)^(b i)):=by
     refine ι λ t=>ŋ ?_
     rw[←Ì3]
     refine Ὡ (λ i _=>Ϝ (a i _) _) λ i _=>?_
     have p:(I i)^(b i)*(g i ⟪v i,t⟫)^(b i)=(f i ⟪v i,t⟫+ε*Å ⟪v i,t⟫)^(b i):=by
      rw[←À1 (c i).le ((n i).pos _).le]
      congr 1;dsimp only[g];field_simp[(c i).ne']
     rw[p]
     exact Ϸ (a i _) (by linarith [Ý e (å ⟪v i,t⟫)]) (j.1 i).le
   _=Ë (∏ i:Fin m,(I i)^(b i))*∫⁻ t:E d,Ë (∏ i:Fin m,(g i ⟪v i,t⟫)^(b i)):=by
     have k:∀ t,Ë ((∏ i:Fin m,(I i)^(b i))*∏ i:Fin m,(g i ⟪v i,t⟫)^(b i)) =
       Ë (∏ i:Fin m,(I i)^(b i))*Ë (∏ i:Fin m,(g i ⟪v i,t⟫)^(b i)) :=
      λ t=>ň w.le
     simp_rw[k,ℜ _ _ ϋ]
   _ ≤ Ë (∏ i:Fin m,(I i)^(b i))*1:=á l bot_le
   _=Ë (∏ i:Fin m,((∫ s:ℝ,f i s)+ε)^(b i)):=by rw[ç]
 have q:ñ (λ ε:ℝ=>Ë (∏ i:Fin m,((∫ s:ℝ,f i s)+ε)^(b i)))
   (𝓝[>] 0) (𝓝 (Ë (∏ i:Fin m,(∫ s:ℝ,f i s)^(b i)))):=by
  have x:Ó (λ ε:ℝ=>∏ i:Fin m,((∫ s:ℝ,f i s)+ε)^(b i)) :=
   𝒸 _ λ i _ =>
    (Ö.add ù).rpow_const λ _=>ϐ (j.1 i).le
  have r:(∏ i:Fin m,((∫ s:ℝ,f i s)+0)^(b i))=∏ i:Fin m,(∫ s:ℝ,f i s)^(b i):=by
   simp
  have h:ñ (λ ε:ℝ=>∏ i:Fin m,((∫ s:ℝ,f i s)+ε)^(b i)) (𝓝[>] 0)
    (𝓝 (∏ i:Fin m,(∫ s:ℝ,f i s)^(b i))) :=
   r ▸ (x.tendsto 0).mono_left ᾄ
  exact (ENNReal.continuous_ofReal.tendsto _).comp h
 exact 𝔸 q (eventually_nhdsWithin_of_forall λ ε e=>y ε e)
def Ἔ {k:ℕ} (w:E k):E k →ₗ[ℝ] E k :=
 {toFun:=λ x=>x-(2*⟪w,x⟫ / ‖w‖^2) • w
  map_add':=λ x y=>by rw[ύ];module
  map_smul':=λ c x=>by
   rw[Ē];simp only[RingHom.id_apply]
   have:(2*(c*⟪w,x⟫) / ‖w‖^2) • w=c • ((2*⟪w,x⟫ / ‖w‖^2) • w):=by
    rw[Ķ];congr 1;ring
   rw[this,smul_sub] }
lemma Ë4 {k:ℕ} (w:E k) (b:w≠0):Function.Involutive (Ἔ w):=by
 intro x
 have a :=(Ŀ (Ĕ.mpr b)).ne'
 dsimp only[Ἔ,ᾅ,ᾣ]
 rw[ή,Ē,Ĺ]
 have c:2*(⟪w,x⟫ - 2*⟪w,x⟫ / ‖w‖^2*‖w‖^2) / ‖w‖^2=-(2*⟪w,x⟫ / ‖w‖^2):=by
  field_simp[a];ring
 rw[c,neg_smul,sub_neg_eq_add,sub_add_cancel]
lemma Î8 {k:ℕ} (w:E k) (b:w≠0) (x:E k):‖Ἔ w x‖=‖x‖:=by
 have a :=(Ŀ (Ĕ.mpr b)).ne'
 have c:‖Ἔ w x‖^2=‖x‖^2:=by
  dsimp only[Ἔ,ᾅ,ᾣ]
  rw[Ἱ,ţ,ô,ã,ü,
   𝒿,Ċ w x]
  field_simp[a];ring
 nlinarith [Č (Ἔ w x),Č x]
def 𝖖 {k:ℕ} (w:E k) (a:w≠0):E k ≃ₗᵢ[ℝ] E k :=
 {toLinearEquiv:=LinearEquiv.ofInvolutive (Ἔ w) (Ë4 w a)
  norm_map':=Î8 w a }
lemma 𝕪 {k:ℕ} (w:E k) (a:w≠0) (x:E k) :
  𝖖 w a x=x-(2*⟪w,x⟫ / ‖w‖^2) • w:=rfl
lemma 𝒥 {k:ℕ} {e u:E k} (g:‖e‖=1) (j:‖u‖=1) :
  ∃ U:E k ≃ₗᵢ[ℝ] E k,U e=u∧∀ z:E k,⟪e,z⟫=0→⟪u,z⟫=0→ U z=z:=by
 by_cases a:u=e
 ·subst a;exact ⟨LinearIsometryEquiv.refl ℝ (E k),rfl,λ _ _ _=>rfl⟩
 ·have h :=Ä5.mpr a
  refine ⟨𝖖 (u-e) h,?_,?_⟩
  ·rw[𝕪]
   have b:‖u-e‖^2=2-2*⟪u,e⟫:=by
    rw[Ἱ,j,g];ring
   have l :=(Ŀ (Ĕ.mpr h)).ne'
   have d:⟪u-e,e⟫=⟪u,e⟫ - 1:=by
    rw[ᾥ,Ĺ,g];ring
   have i:2*⟪u-e,e⟫ / ‖u-e‖^2=-1:=by
    rw[div_eq_iff l,d,b];ring
   rw[i,neg_one_smul,sub_neg_eq_add,𝓪]
  ·intro z c f
   rw[𝕪,ᾥ,f,c,Ż,Ď,Ἁ,zero_smul,Υ]
lemma Ð1 {k:ℕ} (u:E k) (a:‖u‖=1) (f:ℝ→ℝ) :
  ∫ g:E k,f ⟪u,g⟫*È g=∫ s:ℝ,f s*Å s:=by
 have q:1 ≤ k:=by
  by_contra n;push Not at n
  have d:k=0:=by omega
  subst d
  have:u=0:=ᾧ _ _
  rw[this,ὓ] at a;norm_num at a
 cases k with
 | zero=>omega
 | succ k' =>
  let h:E (k'+1):=õ 0 1
  have b:‖h‖=1:=by simp[h,ᾆ]
  obtain ⟨U,c,_⟩:=𝒥 b a
  have j :=ῃ U
  rw[←j.integral_comp U.toHomeomorph.measurableEmbedding (λ g:E (k'+1)=>f ⟪u,g⟫*È g)]
  have o:(λ g:E (k'+1)=>f ⟪u,U g⟫*È (U g)) =
    λ g=>f (g 0)*È g:=by
   ext g
   rw[𝕒 U g,←c,U.inner_map_map,ϔ]
   simp
  rw[o]
  have i:=Ἦ (Fin (k'+1))
  rw[←i.integral_comp (Ľ 2 (Fin (k'+1)→ℝ)).measurableEmbedding
   (λ g:E (k'+1)=>f (g 0)*È g)]
  let e:=ŕ (λ _:Fin (k'+1)=>ℝ) 0
  have m:=ϙ (λ _:Fin (k'+1)=>ℝ) 0
  rw[←m.symm.integral_comp e.symm.measurableEmbedding]
  have l:(λ p:ℝ × (Fin k'→ℝ) =>
    f ((Î 2 (e.symm p)).ofLp 0)*È (Î 2 (e.symm p))) =
    λ p=>(f p.1*Å p.1)*Ì k' p.2:=by
   ext ⟨s,x'⟩;dsimp only[e,È,𝓙]
   rw[Ň,ἤ,Ŗ];ring
  rw[l,ω,𝖞 (f:=λ s=>f s*Å s) (g:=Ì k'),𝒻 k',ç]
lemma 𝔄 {k:ℕ} (u:E k) (c:‖u‖=1) :
  ∫ g:E k,Á (-(⟪u,g⟫^2)/3)*È g=Ã (3/5):=by
 have d:=Ð1 u c (λ s=>Á (-(s^2)/3))
 rw[d]
 have a:(λ s:ℝ=>Á (-(s^2)/3)*Å s) =
   λ s=>Á (-(1/3:ℝ)*s^2)*Å s:=by ext s;congr 2;ring
 rw[a,𝔍 (by norm_num)]
 have b:1+2*(1/3:ℝ)=5/3:=by ring
 rw[b,ἃ (by norm_num:(0:ℝ) ≤ 5),ἃ (by norm_num:(0:ℝ) ≤ 3),one_div_div]
lemma 𝖟 {k : ℕ} {h c : E (k + 2)} (u : ‖h‖ = 1) (w : ‖c‖ = 1)
    (x : ⟪h, c⟫ ^ 2 < 1) :
    ∃ U : E (k + 2) ≃ₗᵢ[ℝ] E (k + 2),
      U (õ 0 1) = h ∧
      c = ⟪h, c⟫ • U (õ 0 1) +
        Ã (1 - ⟪h, c⟫ ^ 2) • U (õ 1 1) := by
  set a : E (k + 2) := õ 0 1
  set r : E (k + 2) := õ 1 1
  have g : ‖a‖ = 1 := by simp [a, ᾆ]
  have q : ‖r‖ = 1 := by simp [r, ᾆ]
  obtain ⟨e, o, _⟩ := 𝒥 g u
  set ρ := ⟪h, c⟫; set s := Ã (1 - ρ ^ 2)
  have hs : 0 < s := ä.mpr (by linarith)
  set f := e.symm c
  have j : ⟪a, f⟫ = ρ := by dsimp only [f, ρ]; rw [← e.inner_map_map, e.apply_symm_apply, o]
  set b := f - ρ • a
  have n : ⟪a, b⟫ = 0 := by simp [b, ή, Ē, g, j]
  have m : ‖b‖ = s := by
    have : ‖b‖ ^ 2 = s ^ 2 := by
      simp [b, Ἱ, ţ, g, f, w, 𝒿, Ċ a f, j,
        ò (by linarith : 0 ≤ 1 - ρ ^ 2), s]; ring
    nlinarith [Č b, hs]
  have p : ‖s⁻¹ • b‖ = 1 := by rw [ţ, ã, à (ď.mpr hs), m, ϒ hs.ne']
  obtain ⟨v, t, i⟩ := 𝒥 q p
  have d  := i a (by simp [a, r, ϔ])
    (by rw [Ċ, Ē, n, Ď])
  refine ⟨v.trans e, by simp [d, o], ?_⟩
  have l : f = ρ • a + s • (s⁻¹ • b) := by rw [Ķ, Ϩ hs.ne', Ű]; simp [b]
  calc c = e f := (e.apply_symm_apply c).symm
    _ = ρ • e a + s • e (s⁻¹ • b) := by rw [l, 𝓌, Ϫ, Ϫ]
    _ = _ := by simp [d, t]
lemma Á9 {k : ℕ} (u v : E k) (b : ‖u‖ = 1) (h : ‖v‖ = 1) :
    ∫ g : E k, Á (-(⟪u, g⟫ ^ 2 + ⟪v, g⟫ ^ 2) / 6) * È g = 3 / Ã (16 - ⟪u, v⟫ ^ 2) := by
  set ρ := ⟪u, v⟫
  have d : ρ ^ 2 ≤ 1 := by
    have := ϯ u v; rw [b, h, ç] at this; nlinarith [ü ρ, ê ρ]
  rcases ś d with c | e
  · have l : v = ρ • u := by
      have : ‖v - ρ • u‖ ^ 2 = 0 := by
        rw [Ἱ, ţ, ã, ô, ü, b, h, 𝒿, Ċ u v]
        linear_combination -c
      exact ᾲ.mp (ᾔ.mp (Ἲ.mp this))
    rw [show (λ g : E k => Á (-(⟪u, g⟫ ^ 2 + ⟪v, g⟫ ^ 2) / 6) * È g) =
      λ g => Á (-(⟪u, g⟫ ^ 2) / 3) * È g from funext λ g => by
        rw [l, ö, ô, c, þ]; congr 2; ring, 𝔄 u b, c]
    have o : Ã (16 - 1) = Ã 3 * Ã 5 := by rw [← ź (by norm_num)]; norm_num
    rw [ἃ (by norm_num), o]; field_simp [ä.mpr (by norm_num : (0:ℝ) < 3), ä.mpr (by norm_num : (0:ℝ) < 5)]
    rw [ò (by norm_num)]
  · cases k with
    | zero => exfalso; have : u = 0 := ᾧ _ _; rw [this, ὓ] at b; norm_num at b
    | succ k' => cases k' with
      | zero =>
        exfalso
        have A : u 0 ^ 2 = 1 := by have := ĕ u; rw [b, Fin.sum_univ_one] at this; linarith
        have r : v 0 ^ 2 = 1 := by have := ĕ v; rw [h, Fin.sum_univ_one] at this; linarith
        have m : ρ = u 0 * v 0 := by simp [ρ, ŏ, ú]
        have : ρ ^ 2 = u 0 ^ 2 * v 0 ^ 2 := by rw [m, ô]
        nlinarith
      | succ k'' =>
        obtain ⟨U, j, n⟩ := 𝖟 b h e
        set s := Ã (1 - ρ ^ 2)
        rw [← (ῃ U).integral_comp U.toHomeomorph.measurableEmbedding,
          show (λ g : E (k'' + 2) => Á (-(⟪u, U g⟫ ^ 2 + ⟪v, U g⟫ ^ 2) / 6) * È (U g)) =
            λ g => Á (-((g 0) ^ 2 + (ρ * g 0 + s * g 1) ^ 2) / 6) * È g from funext λ g => by
              rw [𝕒 U g, show ⟪u, U g⟫ = g 0 by rw [← j, U.inner_map_map]; simp [ϔ],
                show ⟪v, U g⟫ = ρ * g 0 + s * g 1 by rw [n, ώ, ö, ö,
                  U.inner_map_map, U.inner_map_map]; simp [ϔ, ρ]]]
        rw [← (Ἦ (Fin (k'' + 2))).integral_comp (Ľ 2 (Fin (k'' + 2) → ℝ)).measurableEmbedding]
        let a := ŕ (λ _ : Fin (k'' + 2) => ℝ) 0
        let i := ŕ (λ _ : Fin (k'' + 1) => ℝ) 0
        rw [← (ϙ (λ _ : Fin (k'' + 2) => ℝ) 0).symm.integral_comp a.symm.measurableEmbedding]
        have w : (λ p : ℝ × (Fin (k'' + 1) → ℝ) =>
            Á (-(((Î 2 (a.symm p)).ofLp 0) ^ 2 +
              (ρ * (Î 2 (a.symm p)).ofLp 0 + s * (Î 2 (a.symm p)).ofLp 1) ^ 2) / 6) *
              È (Î 2 (a.symm p))) =
            λ p => Á (-(p.1 ^ 2 + (ρ * p.1 + s * p.2 0) ^ 2) / 6) * (Å p.1 * Ì (k'' + 1) p.2) := by
          ext ⟨x, z⟩; dsimp only [a, È]; rw [Ň, ἤ, show (1 : Fin (k'' + 2)) = Fin.succ 0 from rfl, 𝓁, Ŗ]
        change ∫ p : ℝ × (Fin (k'' + 1) → ℝ),
            Á (-(((Î 2 (a.symm p)).ofLp 0) ^ 2 +
              (ρ * (Î 2 (a.symm p)).ofLp 0 + s * (Î 2 (a.symm p)).ofLp 1) ^ 2) / 6) *
              È (Î 2 (a.symm p)) = _
        have B : Ø (λ p : ℝ × (Fin (k'' + 1) → ℝ) => Á (-(p.1 ^ 2 + (ρ * p.1 + s * p.2 0) ^ 2) / 6) * (Å p.1 * Ì (k'' + 1) p.2)) :=
          (Ŧ.mul_prod (Ὤ (k'' + 1))).mono'
            (((by fun_prop : Ó λ p : ℝ × (Fin (k'' + 1) → ℝ) => Á (-(p.1 ^ 2 + (ρ * p.1 + s * p.2 0) ^ 2) / 6)).mul
              ((Ģ.comp ϝ).mul ((κ (k'' + 1)).comp χ))).aestronglyMeasurable)
            (Ú λ ⟨x, z⟩ => by
              dsimp only; rw [ã, à (Ý (ë _) (Ý (å x) (Ė _ z)))]
              exact Å3 (Ý (å x) (Ė _ z)).le (Ζ.mpr (by nlinarith [Í x, Í (ρ * x + s * z 0)])))
        rw [w, show (É : Ĉ (ℝ × (Fin (k'' + 1) → ℝ))) = É.prod É from rfl, 𝔬 _ B]
        have t : ∀ x : ℝ, ∫ z : Fin (k'' + 1) → ℝ, Á (-(x ^ 2 + (ρ * x + s * z 0) ^ 2) / 6) * (Å x * Ì (k'' + 1) z) =
            (∫ y : ℝ, Á (-(x ^ 2 + (ρ * x + s * y) ^ 2) / 6) * Å y) * Å x := λ x => by
          rw [← (ϙ (λ _ : Fin (k'' + 1) => ℝ) 0).symm.integral_comp i.symm.measurableEmbedding,
            show (λ q : ℝ × (Fin k'' → ℝ) => Á (-(x ^ 2 + (ρ * x + s * i.symm q 0) ^ 2) / 6) * (Å x * Ì (k'' + 1) (i.symm q))) =
              λ q => (Á (-(x ^ 2 + (ρ * x + s * q.1) ^ 2) / 6) * Å q.1 * Å x) * Ì k'' q.2 from
              funext λ ⟨y, z'⟩ => by dsimp only [i]; rw [Ň, ἤ, Ŗ]; ring,
            show (É : Ĉ (ℝ × (Fin k'' → ℝ))) = É.prod É from rfl,
            𝖞 (f := λ y => Á (-(x ^ 2 + (ρ * x + s * y) ^ 2) / 6) * Å y * Å x) (g := Ì k''), 𝒻 k'', ç, ℌ]
        simp_rw [t]; exact È8 d
def é:ℝ:=Ã (3/5)
def ń (A B s:ℝ):ℝ :=
 é*(1-s)/((16-s)*(2/9+2/(3*Á 1)*(2-A - B)))
lemma Ŵ {m k:ℕ} {a:Fin m→ℝ} {u:Fin m→ E k}
  (b:Ĥ a u) (i:Fin m) :
  ∑ j∈Ç.erase i,a i*a j*⟪u i,u j⟫^2=a i*(1-a i):=by
 have d:=b.sum_sq_inner (u i)
 rw[b.2.1 i,İ,←ϱ _ _ (Û i),
  Ĺ,b.2.1 i,İ,İ,ç] at d
 have c:∑ j∈Ç.erase i,a j*⟪u j,u i⟫^2=1-a i:=by linarith
 calc
  ∑ j∈Ç.erase i,a i*a j*⟪u i,u j⟫^2
   = a i*∑ j∈Ç.erase i,a j*⟪u j,u i⟫^2:=by
    rw[è];refine Ê rfl λ j _=>by rw[Ċ (u i) (u j)];ring
  _=a i*(1-a i):=by rw[c]
lemma Î9 {m k:ℕ} {a:Fin m→ℝ} {u:Fin m→ E k}
  (b:Ĥ a u) (i:Fin m):a i ≤ 1:=by
 have h:=Ŵ b i
 have c:0 ≤ ∑ j∈Ç.erase i,a i*a j*⟪u i,u j⟫^2 :=
  Ĝ λ j _=>Ð (Ð (b.1 i).le (b.1 j).le) (Í _)
 nlinarith [b.1 i]
lemma Ð2 {m k:ℕ} {a:Fin m→ℝ} {u:Fin m→ E k}
  (b:Ĥ a u) (v:Fin m→ℝ) :
  ∑ i:Fin m,∑ j∈Ç.filter (λ j:Fin m=>i< j),
   a i*a j*⟪u i,u j⟫^2*(v i-v j)^2 ≤ ∑ i:Fin m,a i*(v i)^2:=by
 have B:2*∑ i:Fin m,∑ j∈Ç.filter (λ j:Fin m=>i< j),
    a i*a j*⟪u i,u j⟫^2*(v i-v j)^2 =
   ∑ i:Fin m,∑ j:Fin m,a i*a j*⟪u i,u j⟫^2*(v i-v j)^2:=by
  let f:Fin m→ Fin m→ℝ:=λ i j=>a i*a j*⟪u i,u j⟫^2*(v i-v j)^2
  have n:∀ i,f i i=0:=λ i=>by simp[f]
  have w:∀ i j,f j i=f i j:=λ i j=>by dsimp only[f];rw[Ċ];ring
  have p:∀ i:Fin m,∑ j:Fin m,f i j =
    (∑ j∈Ç.filter (λ j:Fin m=>i< j),f i j) +
    (∑ j∈Ç.filter (λ j:Fin m=>j< i),f i j):=by
   intro i
   have z:ά (Ç.filter λ j:Fin m=>i< j)
     (Ç.filter λ j:Fin m=>j< i):=by
    rw[Â1];intro j _ d x;exact lt_asymm d x
   rw[←É4 z]
   have o:(Ç.filter λ j:Fin m=>i< j) ∪
     (Ç.filter λ j:Fin m=>j< i)=Ç.erase i:=by
    ext j;simp only[𝔟,â,Û,ᾴ,
     Η,and_true,Ë2,or_comm]
   rw[o,←ϱ _ _ (Û i),n,ἦ]
  have y:∑ i:Fin m,∑ j∈Ç.filter (λ j:Fin m=>j< i),f i j =
    ∑ i:Fin m,∑ j∈Ç.filter (λ j:Fin m=>i< j),f i j:=by
   simp_rw[Á8];rw[Κ]
   refine Ê rfl λ i _=>Ê rfl λ j _=>by
    by_cases h:i< j <;> simp[h,w]
  change 2*∑ i:Fin m,∑ j∈Ç.filter (λ j:Fin m=>i< j),f i j=∑ i:Fin m,∑ j:Fin m,f i j
  simp_rw[p,ę,y];ring
 have g:∑ i:Fin m,∑ j:Fin m,a i*a j*⟪u i,u j⟫^2*(v i-v j)^2 =
   2*(∑ i:Fin m,a i*(v i)^2) -
   2*∑ r:Fin k,∑ c:Fin k,(∑ i:Fin m,a i*v i*(u i r*u i c))^2:=by
  have d:∀ i j:Fin m,a i*a j*⟪u i,u j⟫^2*(v i-v j)^2 =
    a i*(v i)^2*(a j*⟪u j,u i⟫^2)+a j*(v j)^2*(a i*⟪u i,u j⟫^2) -
    2*(a i*v i*(a j*v j)*⟪u i,u j⟫^2):=λ i j=>by rw[Ċ (u j) (u i)];ring
  simp_rw[d,ũ,ę,←è]
  have l:∑ i:Fin m,a i*(v i)^2*∑ j:Fin m,a j*⟪u j,u i⟫^2=∑ i:Fin m,a i*(v i)^2 :=
   Ê rfl λ i _=>by rw[b.sum_sq_inner (u i),b.2.1 i,İ,ç]
  have s:∑ i:Fin m,∑ j:Fin m,a j*(v j)^2*(a i*⟪u i,u j⟫^2)=∑ j:Fin m,a j*(v j)^2:=by
   rw[Κ];refine Ê rfl λ j _=>?_
   rw[←è,b.sum_sq_inner (u j),b.2.1 j,İ,ç]
  have t:∑ i:Fin m,∑ j:Fin m,a i*v i*(a j*v j)*⟪u i,u j⟫^2 =
    ∑ r:Fin k,∑ c:Fin k,(∑ i:Fin m,a i*v i*(u i r*u i c))^2:=by
   have e:∀ i j:Fin m,⟪u i,u j⟫^2=∑ r:Fin k,∑ c:Fin k,(u i r*u i c)*(u j r*u j c):=λ i j=>by
    rw[ŏ,sq]
    simp only[Ō,Ů]
    rw[ĳ]
    refine Ê rfl λ r _=>?_
    rw[è];refine Ê rfl λ c _=>by ring
   calc
    ∑ i:Fin m,∑ j:Fin m,a i*v i*(a j*v j)*⟪u i,u j⟫^2
     = ∑ i:Fin m,∑ j:Fin m,∑ r:Fin k,∑ c:Fin k,
       (a i*v i*(u i r*u i c))*(a j*v j*(u j r*u j c)):=by
      refine Ê rfl λ i _=>Ê rfl λ j _=>?_
      rw[e i j,è];refine Ê rfl λ r _=>?_
      rw[è];refine Ê rfl λ c _=>by ring
    _=∑ r:Fin k,∑ c:Fin k,∑ i:Fin m,∑ j:Fin m,
       (a i*v i*(u i r*u i c))*(a j*v j*(u j r*u j c)):=by
      have q:∀ i:Fin m,∑ j:Fin m,∑ r:Fin k,∑ c:Fin k,
        (a i*v i*(u i r*u i c))*(a j*v j*(u j r*u j c)) =
        ∑ r:Fin k,∑ c:Fin k,∑ j:Fin m,
         (a i*v i*(u i r*u i c))*(a j*v j*(u j r*u j c)):=λ i=>by
       rw[Κ];refine Ê rfl λ r _=>Κ
      simp_rw[q]
      rw[Κ];refine Ê rfl λ r _=>Κ
    _=_:=by
      refine Ê rfl λ r _=>Ê rfl λ c _=>?_
      rw[sq,ĳ];refine Ê rfl λ i _=>(è _ _ _).symm
  rw[l,s,t];ring
 have A:0 ≤ ∑ r:Fin k,∑ c:Fin k,(∑ i:Fin m,a i*v i*(u i r*u i c))^2 :=
  Ĝ λ _ _=>Ĝ λ _ _=>Í _
 linarith
lemma Ê4 {m k : ℕ} {a : Fin m → ℝ} {u : Fin m → E k}
    (C : Ĥ a u) (b : Fin m → ℝ) (t : ∀ i, 0 < b i) (v : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j),
      a i * a j * ⟪u i, u j⟫ ^ 2 *
        (Ã (min (b i) (b j) / b i) * v i - Ã (min (b i) (b j) / b j) * v j) ^ 2 ≤
      ∑ i : Fin m, a i * (v i) ^ 2 := by
  suffices h : ∀ n (b : Fin m → ℝ) (w : Fin m → ℝ), (∀ i, 0 ≤ b i) →
      (Ç.filter λ i : Fin m => 0 < b i).card ≤ n →
      ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j),
        a i * a j * ⟪u i, u j⟫ ^ 2 * min (b i) (b j) * (w i - w j) ^ 2 ≤
        ∑ i : Fin m, a i * b i * (w i) ^ 2 by
    have := h m b (λ i => v i / Ã (b i)) (λ i => (t i).le)
      (by simpa using Ò.card_le_univ (Ç.filter λ i : Fin m => 0 < b i))
    refine (Ê rfl λ i _ => Ê rfl λ j _ => ?_).trans_le
      (this.trans_eq (Ê rfl λ i _ => ?_))
    · have B  := 𝔫 (t i).le (t j).le
      rw [ἃ B, ἃ B]
      linear_combination (a i * a j * ⟪u i, u j⟫ ^ 2 * (v i / Ã (b i) - v j / Ã (b j)) ^ 2) * ò B
    · rw [Ś, ò (t i).le]; field_simp [(t i).ne']
  intro n; induction n with
  | zero =>
    intro b w e J
    have r : ∀ i, b i = 0 := λ i => Ŕ (đ.mp λ h => by
      have : 0 < (Ç.filter λ i : Fin m => 0 < b i).card := Ò.card_pos.mpr ⟨i, â.mpr ⟨Û _, h⟩⟩
      omega) (e i)
    simp [r]
  | succ n ih =>
    intro b w e J
    set S := Ç.filter λ i : Fin m => 0 < b i
    by_cases g : S.Nonempty
    · set c := S.inf' g b
      obtain ⟨I, z, l⟩ := Ò.exists_mem_eq_inf' g b
      have p : 0 < c := by dsimp only [c]; rw [l]; exact (â.mp z).2
      let d : Fin m → ℝ := λ i => if i ∈ S then b i - c else 0
      let o : Fin m → ℝ := λ i => if i ∈ S then w i else 0
      have s : ∀ i, 0 ≤ d i := λ i => by
        dsimp only [d]; split_ifs with f
        · exact ż.mpr (Ϧ b f)
        · exact ĩ
      have y : (Ç.filter λ i : Fin m => 0 < d i) ⊆ S.erase I := λ i f => by
        have A  := (â.mp f).2
        have x : i ∈ S := by by_contra h; simp [d, h] at A
        exact Η.mpr ⟨λ h => by subst h; dsimp only [d, c] at A; rw [ğ x, l, Ż] at A; linarith, x⟩
      have q : (Ç.filter λ i : Fin m => 0 < d i).card ≤ n := by
        have := (Ò.card_le_card y).trans (by rw [Ò.card_erase_of_mem z])
        omega
      have A := á (Ð2 C o) p.le
      have K := ih d w s q
      have D : ∀ i j, min (b i) (b j) * (w i - w j) ^ 2 ≤ c * (o i - o j) ^ 2 + min (d i) (d j) * (w i - w j) ^ 2 := λ i j => by
        dsimp only [d, o]
        by_cases f : i ∈ S <;> by_cases F : j ∈ S <;> simp only [f, F, ↓ė]
        · rw [min_sub_sub_right]; ring_nf; rfl
        · have : b j = 0 := Ŕ (đ.mp λ h => F (â.mpr ⟨Û _, h⟩)) (e j)
          rw [this, Ţ (e i), Ţ (ż.mpr (Ϧ b f))]; nlinarith [Í (w i), p]
        · have : b i = 0 := Ŕ (đ.mp λ h => f (â.mpr ⟨Û _, h⟩)) (e i)
          rw [this, Ť (e j), Ť (ż.mpr (Ϧ b F))]; nlinarith [Í (w j), p]
        · have : b i = 0 := Ŕ (đ.mp λ h => f (â.mpr ⟨Û _, h⟩)) (e i)
          rw [this, Ť (e j)]; simp
      have H : ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j),
          a i * a j * ⟪u i, u j⟫ ^ 2 * min (b i) (b j) * (w i - w j) ^ 2 ≤
          c * (∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), a i * a j * ⟪u i, u j⟫ ^ 2 * (o i - o j) ^ 2) +
          ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), a i * a j * ⟪u i, u j⟫ ^ 2 * min (d i) (d j) * (w i - w j) ^ 2 := by
        rw [è, ← ę]
        refine ċ λ i _ => ?_
        rw [è, ← ę]
        refine ċ λ j _ => ?_
        have := á (D i j) (Ð (Ð (C.1 i).le (C.1 j).le) (Í ⟪u i, u j⟫))
        linarith
      have G : c * (∑ i : Fin m, a i * (o i) ^ 2) + ∑ i : Fin m, a i * d i * (w i) ^ 2 = ∑ i : Fin m, a i * b i * (w i) ^ 2 := by
        rw [è, ← ę]
        refine Ê rfl λ i _ => ?_
        dsimp only [d, o]; split_ifs with f
        · ring
        · have : b i = 0 := Ŕ (đ.mp λ h => f (â.mpr ⟨Û _, h⟩)) (e i)
          simp [this]
      linarith
    · rw [𝕆] at g
      have r : ∀ i, b i = 0 := λ i => Ŕ (đ.mp λ h => by
        have : i ∈ S := â.mpr ⟨Û _, h⟩; rw [g] at this; exact Ò.notMem_empty _ this) (e i)
      simp [r]
lemma Â0 {b a s:ℝ} (_:0 ≤ s) (h:s ≤ 1)
  (k:b=1∨a=1) :
  é*(1-s)/(16-s) ≤ é*(b^2+a^2)-2*(3/Ã (16-s))*b*a:=by
 have c:0<16-s:=by linarith
 have d:0<é:=ä.mpr (by norm_num)
 have f:é^2=3/5:=ò (by norm_num:(0:ℝ) ≤ 3/5)
 let D:ℝ:=3/Ã (16-s)
 have j:D^2=9/(16-s):=by
  dsimp only[D];rw[Ś,ò c.le];norm_num
 have g:é-D^2/é=é*(1-s)/(16-s):=by
  have l:é-D^2/é=(é^2-D^2)/é:=by field_simp[d.ne']
  rw[l,f,j]
  have i:3/5-9/(16-s)=(3/5)*((1-s)/(16-s)):=by field_simp[c.ne'];ring
  rw[i,←f];field_simp[d.ne']
 rcases k with rfl | rfl
 ·have e:é*(1^2+a^2)-2*D*1*a=é*(a-D/é)^2+(é-D^2/é):=by
   field_simp[d.ne'];ring
  rw[e,g]
  nlinarith [Í (a-D/é)]
 ·have e:é*(b^2+1^2)-2*D*b*1=é*(b-D/é)^2+(é-D^2/é):=by
   field_simp[d.ne'];ring
  rw[e,g]
  nlinarith [Í (b-D/é)]
set_option maxHeartbeats 800000 in
theorem 𝒬 {m k : ℕ} {a : Fin m → ℝ} {u : Fin m → E k} (J : Ĥ a u) (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) :
    let V : ℝ := (É {x : E k | ∀ i : Fin m, |⟪u i, x⟫| ≤ r i}).toReal
    let B : ℝ := ∏ i : Fin m, (2 * r i) ^ (a i)
    let δ : ℝ := Æ (B / V)
    (∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j),
      (a i * a j * ⟪u i, u j⟫ ^ 2) * ń (a i) (a j) (⟪u i, u j⟫ ^ 2)) ≤ δ ∧
    (∑ i : Fin m, ∑ j : Fin m, a i * a j * ⟪u i, u j⟫ ^ 2 * (1 - ⟪u i, u j⟫ ^ 2)) ≤ 20 * δ := by
  intro V B δ
  obtain ⟨_, _, hδ_nn, hopen, X, _, _, G, D, wP, xP, R⟩ := ⅎ J r hr
  have hδ_eq : δ = Æ (B / (É {x : E k | ∀ i : Fin m, |⟪u i, x⟫| < r i}).toReal) := by dsimp only [δ, V]; rw [← hopen]
  rw [hδ_eq]; set δ' := Æ (B / (É {x : E k | ∀ i : Fin m, |⟪u i, x⟫| < r i}).toReal)
  let n : Fin m → E k → ℝ := λ i g => Ï (r i) ⟪u i, X g⟫
  let d : Fin m → E k → ℝ := λ i g => ⟪u i, g⟫
  let z : Fin m → E k → ℝ := λ i g => n i g - d i g
  let e : E k → Fin m → ℝ := λ g i => Æ (ģ (r i) ⟪u i, X g⟫)
  let β : Fin m → ℝ := λ i => -Æ (r i)
  let b : Fin m → ℝ := λ i => (r i) ^ (-(2 / 3 : ℝ))
  let c : Fin m → Fin m → ℝ := λ i j => Á (-(β i - min (β i) (β j)) / 3)
  let w : Fin m → Fin m → ℝ := λ i j => a i * a j * ⟪u i, u j⟫ ^ 2
  have o : ∀ i j, 0 ≤ w i j := λ i j => Ð (Ð (J.1 i).le (J.1 j).le) (Í _)
  have hs1 : ∀ i j, ⟪u i, u j⟫ ^ 2 ≤ 1 := λ i j => by
    have := ϯ (u i) (u j); rw [J.2.1 i, J.2.1 j, ç] at this; nlinarith [ü ⟪u i, u j⟫, ê ⟪u i, u j⟫]
  have hzd : ∀ g i j, e g i - e g j = (β i + (n i g) ^ 2 / 2) - (β j + (n j g) ^ 2 / 2) := λ g i j => by
    have hz : ∀ l, e g l = -Æ 2 + β l + Æ (Ã (2 * Ä)) + (n l g) ^ 2 / 2 := λ l => by
      dsimp only [e, β, n]; rw [ģ, Ÿ, ő (Ý ř (hr l)).ne' (å _).ne',
        ő (by norm_num) (hr l).ne']; unfold Å
      rw [ő (𝕴 (ä.mpr (by positivity)).ne') (ë _).ne', Ÿ, Ϡ]; ring
    rw [hz i, hz j]; ring
  have xG : ∀ i j, c i j = Ã (min (b i) (b j) / b i) := λ i j => by
    have hb : ∀ l, b l = Á (2 * β l / 3) := λ l => by dsimp only [b, β]; rw [Â8 (hr l)]; congr 1; ring
    have hmin : min (b i) (b j) = Á (2 * min (β i) (β j) / 3) := by
      rw [hb i, hb j]; rcases ῴ (β i) (β j) with h | h
      · rw [Ť h, Ť (ů.mpr (by linarith))]
      · rw [Ţ h, Ţ (ů.mpr (by linarith))]
    rw [hmin, hb i, ← Real.exp_sub, show Á (2 * min (β i) (β j) / 3 - 2 * β i / 3) = (c i j) ^ 2 by
      dsimp only [c]; rw [← ὰ]; congr 1; ring, ἕ (ë _).le]
  have wL : ∀ i j, c i j ≤ 1 := λ i j => Ζ.mpr (by linarith [Ϟ (β i) (β j)])
  have y : ∀ g i j, (c i j * Á (-((n i g) ^ 2) / 6) - c j i * Á (-((n j g) ^ 2) / 6)) ^ 2 ≤ (2 / 9 : ℝ) * û |e g i - e g j| := λ g i j => by
    set s1 := (β i - min (β i) (β j)) + (n i g) ^ 2 / 2
    set s2 := (β j - min (β i) (β j)) + (n j g) ^ 2 / 2
    rw [show c i j * Á (-((n i g) ^ 2) / 6) = Á (-s1 / 3) by dsimp only [c, s1]; rw [← Ř]; congr 1; ring,
      show c j i * Á (-((n j g) ^ 2) / 6) = Á (-s2 / 3) by dsimp only [c, s2]; rw [min_comm, ← Ř]; congr 1; ring]
    have S := Ë1 (s := s1) (t := s2) (ᾒ (ż.mpr (Ϟ (β i) (β j))) (by positivity))
      (ᾒ (ż.mpr (Ῑ (β i) (β j))) (by positivity))
    rw [show s1 - s2 = e g i - e g j by dsimp only [s1, s2]; rw [hzd]; ring] at S
    have h2 : (Á (-s1 / 3) - Á (-s2 / 3)) ^ 2 ≤ (1 - Á (-|e g i - e g j| / 3)) ^ 2 := by
      rw [← ü (Á (-s1 / 3) - Á (-s2 / 3))]
      exact ᾰ (by linarith [ê (Á (-s1 / 3) - Á (-s2 / 3)), Ζ.mpr (show -|e g i - e g j| / 3 ≤ 0 by linarith [ê (e g i - e g j)])]) S
    linarith [Ç7 (ê (e g i - e g j))]
  have H : ∀ f : E k → ℝ, Ó f → (∀ g, 0 ≤ f g ∧ f g ≤ 4) → Ø (λ g => f g * È g) := λ f hf hbd =>
    (ὗ.const_mul 4).mono' (hf.mul Ἣ).aestronglyMeasurable
      (Ú λ g => by rw [ã, ą (Ð (hbd g).1 (Ě g).le)]; nlinarith [Ě g, (hbd g).2])
  have yI : ∀ i j, é * (1 - ⟪u i, u j⟫ ^ 2) / (16 - ⟪u i, u j⟫ ^ 2) ≤
      ∫ g : E k, (c i j * Á (-((d i g) ^ 2) / 6) - c j i * Á (-((d j g) ^ 2) / 6)) ^ 2 * È g := λ i j => by
    have S : ∀ l, Ø (λ g : E k => Á (-((d l g) ^ 2) / 3) * È g) := λ l =>
      H _ (by fun_prop) λ g => ⟨(ë _).le, (Ζ.mpr (by nlinarith [Í (d l g)])).trans (by norm_num)⟩
    have h3 : Ø (λ g : E k => Á (-((d i g) ^ 2 + (d j g) ^ 2) / 6) * È g) :=
      H _ (by fun_prop) λ g => ⟨(ë _).le, (Ζ.mpr (by nlinarith [Í (d i g), Í (d j g)])).trans (by norm_num)⟩
    have h12 : Ø (λ g : E k => (c i j) ^ 2 * (Á (-((d i g) ^ 2) / 3) * È g) + (c j i) ^ 2 * (Á (-((d j g) ^ 2) / 3) * È g)) :=
      ((S i).const_mul _).add ((S j).const_mul _)
    rw [show (λ g : E k => (c i j * Á (-((d i g) ^ 2) / 6) - c j i * Á (-((d j g) ^ 2) / 6)) ^ 2 * È g) =
      λ g => ((c i j) ^ 2 * (Á (-((d i g) ^ 2) / 3) * È g) + (c j i) ^ 2 * (Á (-((d j g) ^ 2) / 3) * È g)) -
        (2 * c i j * c j i) * (Á (-((d i g) ^ 2 + (d j g) ^ 2) / 6) * È g) from funext λ g => by
      have s1 : Á (-((d i g) ^ 2) / 6) ^ 2 = Á (-((d i g) ^ 2) / 3) := by rw [← ὰ]; congr 1; ring
      have s2 : Á (-((d j g) ^ 2) / 6) ^ 2 = Á (-((d j g) ^ 2) / 3) := by rw [← ὰ]; congr 1; ring
      have Ĵ : Á (-((d i g) ^ 2) / 6) * Á (-((d j g) ^ 2) / 6) = Á (-((d i g) ^ 2 + (d j g) ^ 2) / 6) := by rw [← Ř]; congr 1; ring
      linear_combination (c i j ^ 2 * È g) * s1 + (c j i ^ 2 * È g) * s2 - (2 * c i j * c j i * È g) * Ĵ,
      𝓳 h12 (h3.const_mul _),
      ϓ ((S i).const_mul _) ((S j).const_mul _), ć, ć, ć,
      𝔄 (u i) (J.2.1 i), 𝔄 (u j) (J.2.1 j), Á9 (u i) (u j) (J.2.1 i) (J.2.1 j)]
    have h1eq : c i j = 1 ∨ c j i = 1 := by
      rcases ῴ (β i) (β j) with h | h
      · left; dsimp only [c]; rw [Ť h, Ż, 𝓲, Ἁ, ᾓ]
      · right; dsimp only [c]; rw [min_comm, Ţ h, Ż, 𝓲, Ἁ, ᾓ]
    have := Â0 (Í ⟪u i, u j⟫) (hs1 i j) h1eq; unfold é at this ⊢; linarith only [this]
  have xF : ∀ i j, Ø (λ g : E k => (c i j * Á (-((d i g) ^ 2) / 6) - c j i * Á (-((d j g) ^ 2) / 6)) ^ 2 * È g) := λ i j =>
    H _ (by fun_prop) λ g => ⟨Í _, by
      have S : 0 ≤ c i j * Á (-((d i g) ^ 2) / 6) ∧ c i j * Á (-((d i g) ^ 2) / 6) ≤ 1 :=
        ⟨by positivity, mul_le_one₀ (wL i j) (ë _).le (Ζ.mpr (by nlinarith [Í (d i g)]))⟩
      have h2 : 0 ≤ c j i * Á (-((d j g) ^ 2) / 6) ∧ c j i * Á (-((d j g) ^ 2) / 6) ≤ 1 :=
        ⟨by positivity, mul_le_one₀ (wL j i) (ë _).le (Ζ.mpr (by nlinarith [Í (d j g)]))⟩
      nlinarith only [S, h2]⟩
  have q : ∀ i g, (Á (-((d i g) ^ 2) / 6) - Á (-((n i g) ^ 2) / 6)) ^ 2 ≤ (1 / (3 * Á 1)) * (z i g) ^ 2 := λ i g => by
    rw [← ü (Á _ - Á _)]
    have h := Ὣ (ê _) (Á4 (d i g) (n i g))
    simp only [← sq] at h; refine h.trans_eq ?_
    rw [ô, Ś, İ, ò (by positivity), ü]; dsimp only [z]; ring
  have p : ∀ i j, i ≠ j → 0 < w i j → a i < 1 := λ i j M hw => by
    have := Ŵ J i
    have hle : w i j ≤ ∑ l ∈ Ç.erase i, w i l := Ἧ (λ l _ => o i l) (Η.mpr ⟨M.symm, Û j⟩)
    nlinarith only [this, hle, hw, J.1 i]
  constructor
  · let P : Fin m → Fin m → ℝ := λ i j => ∫ g : E k, û |e g i - e g j| * È g
    let Ee : Fin m → ℝ := λ i => ∫ g : E k, (z i g) ^ 2 * È g
    let xR : Fin m → Fin m → ℝ := λ i j => if a i < 1 then w i j * Ee i / (2 * (1 - a i)) else 0
    have hL : ∀ i j, i < j → 0 < w i j → ń (a i) (a j) (⟪u i, u j⟫ ^ 2) ≤ P i j + Ee i / (2 * (1 - a i)) + Ee j / (2 * (1 - a j)) := λ i j M O => by
      have L := p i j M.ne O
      have haj := p j i M.ne' (by dsimp only [w] at O ⊢; rw [Ċ]; linarith only [O])
      set K := 2 / 9 + 2 / (3 * Á 1) * (2 - a i - a j)
      have hK : 0 < K := add_pos (by norm_num) (Ý (by positivity) (by linarith only [L, haj]))
      have hpt : ∀ g, (c i j * Á (-((d i g) ^ 2) / 6) - c j i * Á (-((d j g) ^ 2) / 6)) ^ 2 ≤
          K * (û |e g i - e g j| + (z i g) ^ 2 / (2 * (1 - a i)) + (z j g) ^ 2 / (2 * (1 - a j))) := λ g => by
        set Y := c i j * Á (-((n i g) ^ 2) / 6) - c j i * Á (-((n j g) ^ 2) / 6)
        set U := c i j * (Á (-((d i g) ^ 2) / 6) - Á (-((n i g) ^ 2) / 6))
        set W := -c j i * (Á (-((d j g) ^ 2) / 6) - Á (-((n j g) ^ 2) / 6))
        set α0 : ℝ := 2 / 9; set α1 : ℝ := 2 / (3 * Á 1) * (1 - a i); set α2 : ℝ := 2 / (3 * Á 1) * (1 - a j)
        have hα0 : 0 < α0 := by positivity
        have hα1 : 0 < α1 := Ý (by positivity) (by linarith only [L])
        have hα2 : 0 < α2 := Ý (by positivity) (by linarith only [haj])
        have hcs : (Y + U + W) ^ 2 ≤ (α0 + α1 + α2) * (Y ^ 2 / α0 + U ^ 2 / α1 + W ^ 2 / α2) := by
          have hd : (α0 + α1 + α2) * (Y ^ 2 / α0 + U ^ 2 / α1 + W ^ 2 / α2) - (Y + U + W) ^ 2 =
            (α0 * U - α1 * Y) ^ 2 / (α0 * α1) + (α0 * W - α2 * Y) ^ 2 / (α0 * α2) + (α1 * W - α2 * U) ^ 2 / (α1 * α2) := by
            field_simp [hα0.ne', hα1.ne', hα2.ne']; ring
          have hnn : 0 ≤ (α0 * U - α1 * Y) ^ 2 / (α0 * α1) + (α0 * W - α2 * Y) ^ 2 / (α0 * α2) + (α1 * W - α2 * U) ^ 2 / (α1 * α2) := by positivity
          linarith only [hd, hnn]
        have hu0 : Y ^ 2 / α0 ≤ û |e g i - e g j| := by rw [Ŝ hα0]; dsimp only [α0]; linarith only [y g i j]
        have hu1 : U ^ 2 / α1 ≤ (z i g) ^ 2 / (2 * (1 - a i)) := by
          rw [Α hα1 (by linarith only [L])]; dsimp only [U, α1]; rw [ô]
          have hj1 : (c i j) ^ 2 ≤ 1 := by nlinarith only [wL i j, ë (-(β i - min (β i) (β j)) / 3)]
          have hsq : (c i j) ^ 2 * (Á (-((d i g) ^ 2) / 6) - Á (-((n i g) ^ 2) / 6)) ^ 2 ≤ 1 / (3 * Á 1) * (z i g) ^ 2 := by
            nlinarith only [hj1, q i g, Í (Á (-((d i g) ^ 2) / 6) - Á (-((n i g) ^ 2) / 6))]
          exact (ĺ hsq (by linarith only [L] : (0 : ℝ) ≤ 2 * (1 - a i))).trans_eq (by ring)
        have hu2 : W ^ 2 / α2 ≤ (z j g) ^ 2 / (2 * (1 - a j)) := by
          rw [Α hα2 (by linarith only [haj])]; dsimp only [W, α2]; rw [ô, neg_sq]
          have hj2 : (c j i) ^ 2 ≤ 1 := by nlinarith only [wL j i, ë (-(β j - min (β j) (β i)) / 3)]
          have hsq : (c j i) ^ 2 * (Á (-((d j g) ^ 2) / 6) - Á (-((n j g) ^ 2) / 6)) ^ 2 ≤ 1 / (3 * Á 1) * (z j g) ^ 2 := by
            nlinarith only [hj2, q j g, Í (Á (-((d j g) ^ 2) / 6) - Á (-((n j g) ^ 2) / 6))]
          exact (ĺ hsq (by linarith only [haj] : (0 : ℝ) ≤ 2 * (1 - a j))).trans_eq (by ring)
        rw [show c i j * Á (-((d i g) ^ 2) / 6) - c j i * Á (-((d j g) ^ 2) / 6) = Y + U + W by dsimp only [Y, U, W]; ring,
          show K = α0 + α1 + α2 by dsimp only [K, α0, α1, α2]; ring]
        exact hcs.trans (á (by linarith only [hu0, hu1, hu2]) (by linarith only [hα0, hα1, hα2]))
      have F : Ø (λ g : E k => K * (û |e g i - e g j| * È g + ((z i g) ^ 2 * È g) / (2 * (1 - a i)) + ((z j g) ^ 2 * È g) / (2 * (1 - a j)))) :=
        (((xP i j).add ((wP i).div_const _)).add ((wP j).div_const _)).const_mul K
      have hm := (yI i j).trans (ἇ (xF i j) F λ g =>
        (ĺ (hpt g) (Ě g).le).trans_eq (by ring))
      have h12 : Ø (λ g : E k => û |e g i - e g j| * È g + ((z i g) ^ 2 * È g) / (2 * (1 - a i))) :=
        (xP i j).add ((wP i).div_const _)
      rw [ć, ϓ h12 ((wP j).div_const _),
        ϓ (xP i j) ((wP i).div_const _), ὕ, ὕ] at hm
      unfold ń
      have h16 : 0 < 16 - ⟪u i, u j⟫ ^ 2 := by linarith only [hs1 i j]
      rw [Ŝ (Ý h16 hK)]
      have hmul := ĺ hm h16.le
      rw [𝓉 _ h16.ne'] at hmul; linarith only [hmul]
    have C : ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), (xR i j + xR j i) ≤ (1 / 2 : ℝ) * ∑ i : Fin m, a i * Ee i := by
      rw [← ℿ xR, è]
      refine ċ λ i _ => ?_
      dsimp only [xR]; by_cases L : a i < 1
      · simp only [L, ↓ė]
        rw [show ∑ j ∈ Ç.erase i, w i j * Ee i / (2 * (1 - a i)) = (∑ j ∈ Ç.erase i, w i j) * (Ee i / (2 * (1 - a i))) by
          rw [ĳ]; refine Ê rfl λ j _ => by ring, Ŵ J i]
        field_simp [(ŀ.mpr L).ne']; linarith
      · simp only [L, ↓ė, 𝕷]
        exact Ð (by positivity) (Ð (J.1 i).le (ž λ g => Ð (Í _) (Ě g).le))
    have hsum_L : ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * ń (a i) (a j) (⟪u i, u j⟫ ^ 2) ≤
        (∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * P i j) + (1 / 2 : ℝ) * ∑ i : Fin m, a i * Ee i := by
      refine (ċ λ i _ => ċ λ j hj => show w i j * ń (a i) (a j) (⟪u i, u j⟫ ^ 2) ≤ w i j * P i j + (xR i j + xR j i) by
        have M := (â.mp hj).2
        rcases ś (o i j) with hw0 | O
        · have hji : w j i = 0 := by dsimp only [w] at hw0 ⊢; rw [Ċ]; linarith only [hw0]
          dsimp only [xR]; rw [← hw0, hji]; simp
        · have hsym : w j i = w i j := by dsimp only [w]; rw [Ċ]; ring
          dsimp only [xR]; rw [ğ (p i j M.ne O), ğ (p j i M.ne' (hsym.symm ▸ O)), hsym]
          exact (á (hL i j M O) O.le).trans_eq (by ring)).trans ?_
      simp only [ę] at C ⊢; linarith only [C]
    have T : ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * P i j ≤ ∫ g : E k, ý a u (e g) * È g := by
      have hi : Ø (λ g : E k => ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * (û |e g i - e g j| * È g)) :=
        ἴ _ λ i _ => ἴ _ λ j _ => (xP i j).const_mul _
      rw [show ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * P i j =
        ∫ g : E k, ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * (û |e g i - e g j| * È g) by
        rw [ῶ _ λ i _ => ἴ _ λ j _ => (xP i j).const_mul _]
        refine Ê rfl λ i _ => ?_
        rw [ῶ _ λ j _ => (xP i j).const_mul _]
        refine Ê rfl λ j _ => (ć _ _).symm]
      exact ἇ hi G λ g => by
        have := ĺ (𝓑 J (e g)) (Ě g).le
        dsimp only [w]; simpa only [ĳ, Ę] using this
    have Z : ∑ i : Fin m, a i * Ee i = ∫ g : E k, (∑ i : Fin m, a i * (z i g) ^ 2) * È g := by
      rw [show (λ g : E k => (∑ i : Fin m, a i * (z i g) ^ 2) * È g) = λ g => ∑ i : Fin m, a i * ((z i g) ^ 2 * È g) from
        funext λ g => by simp_rw [ĳ, Ę],
        ῶ _ λ i _ => (wP i).const_mul _]
      exact Ê rfl λ i _ => (ć _ _).symm
    linarith only [hsum_L, T, Z, R]
  · set α : ℝ := 2 / 9; set β0 : ℝ := 2 / (3 * Á 1)
    have hα : 0 < α := by positivity
    have hβ : 0 < β0 := by positivity
    have hpt : ∀ g, ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j),
        w i j * (c i j * Á (-((d i g) ^ 2) / 6) - c j i * Á (-((d j g) ^ 2) / 6)) ^ 2 ≤
        (α + β0) * (ý a u (e g) + (1 / 2 : ℝ) * ∑ i : Fin m, a i * (z i g) ^ 2) := λ g => by
      let v : Fin m → ℝ := λ i => Á (-((d i g) ^ 2) / 6) - Á (-((n i g) ^ 2) / 6)
      have S : ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j),
          w i j * ((c i j * Á (-((n i g) ^ 2) / 6) - c j i * Á (-((n j g) ^ 2) / 6)) ^ 2 / α) ≤ ý a u (e g) :=
        (ċ λ i _ => ċ λ j _ => á
          ((Ŝ hα).mpr (by dsimp only [α]; linarith only [y g i j])) (o i j)).trans (𝓑 J (e g))
      have h2 : ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j),
          w i j * ((c i j * v i - c j i * v j) ^ 2 / β0) ≤ (1 / 2 : ℝ) * ∑ i : Fin m, a i * (z i g) ^ 2 := by
        rw [show ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * ((c i j * v i - c j i * v j) ^ 2 / β0) =
          β0⁻¹ * ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j),
            a i * a j * ⟪u i, u j⟫ ^ 2 * (Ã (min (b i) (b j) / b i) * v i - Ã (min (b i) (b j) / b j) * v j) ^ 2 by
          rw [è]; refine Ê rfl λ i _ => ?_
          rw [è]; refine Ê rfl λ j _ => by rw [xG i j, xG j i, min_comm (b j) (b i)]; ring]
        have hfc := (Ê4 J b (λ i => Ļ (hr i) _) v).trans
          (by rw [è]; exact ċ λ i _ => by nlinarith only [q i g, J.1 i] :
            ∑ i : Fin m, a i * (v i) ^ 2 ≤ (1 / (3 * Á 1)) * ∑ i : Fin m, a i * (z i g) ^ 2)
        exact (á hfc (ď.mpr hβ).le).trans_eq (by dsimp only [β0]; field_simp [(ë 1).ne'])
      have hterm : ∀ i j, (c i j * Á (-((d i g) ^ 2) / 6) - c j i * Á (-((d j g) ^ 2) / 6)) ^ 2 ≤
          (α + β0) * ((c i j * Á (-((n i g) ^ 2) / 6) - c j i * Á (-((n j g) ^ 2) / 6)) ^ 2 / α +
            (c i j * v i - c j i * v j) ^ 2 / β0) := λ i j => by
        set A := c i j * Á (-((n i g) ^ 2) / 6) - c j i * Á (-((n j g) ^ 2) / 6)
        set B := c i j * v i - c j i * v j
        rw [show c i j * Á (-((d i g) ^ 2) / 6) - c j i * Á (-((d j g) ^ 2) / 6) = A + B by dsimp only [A, B, v]; ring]
        have hd : (α + β0) * (A ^ 2 / α + B ^ 2 / β0) - (A + B) ^ 2 = (α * B - β0 * A) ^ 2 / (α * β0) := by field_simp [hα.ne', hβ.ne']; ring
        have hnn : 0 ≤ (α * B - β0 * A) ^ 2 / (α * β0) := by positivity
        linarith only [hd, hnn]
      have hsum : ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j),
          w i j * (c i j * Á (-((d i g) ^ 2) / 6) - c j i * Á (-((d j g) ^ 2) / 6)) ^ 2 ≤
          ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * ((α + β0) *
            ((c i j * Á (-((n i g) ^ 2) / 6) - c j i * Á (-((n j g) ^ 2) / 6)) ^ 2 / α + (c i j * v i - c j i * v j) ^ 2 / β0)) :=
        ċ λ i _ => ċ λ j _ => á (hterm i j) (o i j)
      have hrew : ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * ((α + β0) *
          ((c i j * Á (-((n i g) ^ 2) / 6) - c j i * Á (-((n j g) ^ 2) / 6)) ^ 2 / α + (c i j * v i - c j i * v j) ^ 2 / β0)) =
          (α + β0) * ((∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * ((c i j * Á (-((n i g) ^ 2) / 6) - c j i * Á (-((n j g) ^ 2) / 6)) ^ 2 / α)) +
            ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * ((c i j * v i - c j i * v j) ^ 2 / β0)) := by
        rw [mul_add, è, è, ← ę]
        refine Ê rfl λ i _ => by rw [è, è, ← ę]; exact Ê rfl λ j _ => by ring
      rw [hrew] at hsum; exact hsum.trans (á (by linarith only [S, h2]) (by linarith only [hα, hβ]))
    have hint_l : Ø (λ g : E k => ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j),
        w i j * ((c i j * Á (-((d i g) ^ 2) / 6) - c j i * Á (-((d j g) ^ 2) / 6)) ^ 2 * È g)) :=
      ἴ _ λ i _ => ἴ _ λ j _ => (xF i j).const_mul _
    have F : Ø (λ g : E k => (α + β0) * (ý a u (e g) * È g + (1 / 2 : ℝ) * ((∑ i : Fin m, a i * (z i g) ^ 2) * È g))) :=
      (G.add (D.const_mul (1 / 2))).const_mul (α + β0)
    have N := ἇ hint_l F λ g => by
      have := (ĺ (hpt g) (Ě g).le).trans_eq (by ring :
        (α + β0) * (ý a u (e g) + 1 / 2 * ∑ i : Fin m, a i * (z i g) ^ 2) * È g =
        (α + β0) * (ý a u (e g) * È g + 1 / 2 * ((∑ i : Fin m, a i * (z i g) ^ 2) * È g)))
      simpa only [ĳ, Ę] using this
    rw [ῶ _ λ i _ => ἴ _ λ j _ => (xF i j).const_mul _,
      ć, ϓ G (D.const_mul (1 / 2)), ć] at N
    have hlhs : ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * (é * (1 - ⟪u i, u j⟫ ^ 2) / (16 - ⟪u i, u j⟫ ^ 2)) ≤ (α + β0) * δ' := by
      have S : ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * (é * (1 - ⟪u i, u j⟫ ^ 2) / (16 - ⟪u i, u j⟫ ^ 2)) ≤
          ∑ i : Fin m, ∫ g : E k, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * ((c i j * Á (-((d i g) ^ 2) / 6) - c j i * Á (-((d j g) ^ 2) / 6)) ^ 2 * È g) :=
        ċ λ i _ => by
          rw [ῶ _ λ j _ => (xF i j).const_mul _]
          exact ċ λ j _ => by rw [ć]; exact á (yI i j) (o i j)
      have h2 : (α + β0) * ((∫ g : E k, ý a u (e g) * È g) + 1 / 2 * ∫ g : E k, (∑ i : Fin m, a i * (z i g) ^ 2) * È g) ≤ (α + β0) * δ' :=
        á (by linarith only [R]) (by linarith only [hα, hβ])
      exact (S.trans N).trans h2
    set I := ∑ i : Fin m, ∑ j : Fin m, a i * a j * ⟪u i, u j⟫ ^ 2 * (1 - ⟪u i, u j⟫ ^ 2)
    have hE_symm : I = 2 * ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * (1 - ⟪u i, u j⟫ ^ 2) := by
      let f : Fin m → Fin m → ℝ := λ i j => w i j * (1 - ⟪u i, u j⟫ ^ 2)
      have S : I = ∑ i : Fin m, ∑ j ∈ Ç.erase i, f i j := Ê rfl λ i _ => by
        change ∑ j : Fin m, f i j = _
        rw [← ϱ _ _ (Û i), show f i i = 0 by dsimp only [f]; rw [Ĺ, J.2.1 i]; ring, ἦ]
      rw [S, ℿ, è]
      refine Ê rfl λ i _ => by
        rw [è]; refine Ê rfl λ j _ => by dsimp only [f, w]; rw [Ċ]; ring
    have hE_lo : (é / 32) * I ≤ (α + β0) * δ' := by
      refine (ĸ ?_ hlhs)
      rw [hE_symm, show é / 32 * (2 * ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * (1 - ⟪u i, u j⟫ ^ 2)) =
        ∑ i : Fin m, ∑ j ∈ Ç.filter (λ j : Fin m => i < j), w i j * (é * (1 - ⟪u i, u j⟫ ^ 2) / 16) by
          rw [← Ę, è]; exact Ê rfl λ i _ => by rw [è]; exact Ê rfl λ j _ => by ring]
      exact ċ λ i _ => ċ λ j _ => á
        (ἐ (Ð (Ą _) (by linarith only [hs1 i j])) (by linarith only [hs1 i j]) (by linarith only [Í ⟪u i, u j⟫])) (o i j)
    have hconst : α + β0 ≤ 20 * (é / 32) := by
      have he : (8 / 3 : ℝ) < Á 1 := by linarith only [Æ4]
      have hMG : (77 / 100 : ℝ) < é := by unfold é; rw [𝕀 (by norm_num)]; norm_num
      have hβlt : β0 < 1 / 4 := by dsimp only [β0]; rw [div_lt_iff₀ (by positivity)]; linarith only [he]
      dsimp only [α]; linarith only [hMG, hβlt]
    have hMG0 : 0 < é := ä.mpr (by norm_num)
    exact le_of_mul_le_mul_left (by nlinarith only [hE_lo, hconst, hδ_nn] : (é / 32) * I ≤ (é / 32) * (20 * δ')) (by positivity)
lemma 𝓠 {ι : Type*} [DecidableEq ι] {s : Ò ι} {f g : ι → ℝ}
    (e : ∀ i ∈ s, 0 ≤ f i) (k : ∀ i ∈ s, 0 < g i) (b : ∀ i ∈ s, f i ≤ g i)
    (n : ∏ i ∈ s, f i = ∏ i ∈ s, g i) : ∀ i ∈ s, f i = g i := λ i c => by
  by_contra d
  have m := Ὡ (s := s.erase i) (λ j a => e j (Ò.mem_of_mem_erase a)) λ j a => b j (Ò.mem_of_mem_erase a)
  have h := 𝔊 (ē (b i c) d) (ϲ (s := s.erase i) λ j a => k j (Ò.mem_of_mem_erase a))
  have l := á m (e i c)
  rw [Á6 s f c] at l; rw [Á6 s g c] at h; linarith
lemma ⅆ {k : ℕ} {u v : E k} (b : ‖u‖ = 1) (a : ‖v‖ = 1) (h : ⟪u, v⟫ ^ 2 = 1) : v = ⟪u, v⟫ • u := by
  have : ‖v - ⟪u, v⟫ • u‖ ^ 2 = 0 := by rw [Ἱ, a, ţ, ô, ã, ü, b, 𝒿, Ċ u v]; linear_combination -h
  exact ᾲ.mp (ᾔ.mp (Ἲ.mp this))
lemma 𝕧 {n k : ℕ} (f : E k →ₗᵢ[ℝ] E n) :
    let b := Ç.filter λ i : Fin n => Â f i ≠ 0
    let e  := (b.equivFinOfCardEq rfl).symm
    let c : Fin b.card → ℝ := λ j => ‖Â f (e j).1‖ ^ 2
    let u : Fin b.card → E k := λ j => ‖Â f (e j).1‖⁻¹ • Â f (e j).1
    let r : Fin b.card → ℝ := λ j => 1 / (2 * Ã (c j))
    Ĥ c u ∧ (∀ j, 0 < r j) ∧ {x : E k | ∀ j, |⟪u j, x⟫| ≤ r j} = f ⁻¹' cube n ∧
    ∏ j, (2 * r j) ^ c j = ∏ j, c j ^ (-c j / 2) ∧ ∑ j, c j = (k : ℝ) := by
  intro b e c u r
  have a : ∀ j, Â f (e j).1 ≠ 0 := λ j => (â.mp (e j).2).2
  have l : ∀ j, 0 < c j := λ j => Ŀ (Ĕ.mpr (a j))
  have p : ∀ j, ‖u j‖ = 1 := λ j => by
    dsimp only [u]; rw [ţ, ã, à (ď.mpr (Ĕ.mpr (a j))), ϒ (Ĕ.mpr (a j)).ne']
  have o : Ĥ c u := ⟨l, p, by
    rw [← Ἤ f]; unfold í
    rw [← 𝒩 (ὤ b) λ i _ d => by ext r' s'; simp [ß, show Â f i = 0 by simpa [b] using d]]
    exact 𝔏 (λ j _ => (e j).1) (λ j _ => (e j).2) (λ _ _ _ _ h => e.injective (ᾕ.ext h))
      (λ i d => ⟨e.symm ⟨i, d⟩, Û _, by simp⟩) λ j _ => by
        ext r' s'; simp only [Ι, ó, ß, Ŏ, ç, u, c, υ]
        have := (Ĕ.mpr (a j)).ne'; field_simp⟩
  refine ⟨o, λ j => î 𝓋 (Ý ř (ä.mpr (l j))), ?_, ?_, o.sum_weights⟩
  · rw [Ϙ]; ext x; simp only [ŉ]
    have g : ∀ i (d : Â f i ≠ 0), (|⟪‖Â f i‖⁻¹ • Â f i, x⟫| ≤ 1 / (2 * Ã (‖Â f i‖ ^ 2))) ↔ |⟪Â f i, x⟫| ≤ 1 / 2 := λ i d => by
      have m := Ĕ.mpr d
      rw [ö, ă, ἕ (Č _), à (ď.mpr m), Ῥ m,
        show ‖Â f i‖ * (1 / (2 * ‖Â f i‖)) = 1 / 2 by field_simp [m.ne']]
    exact ⟨λ h i => if h0 : Â f i = 0 then by rw [h0, À3, ῳ]; norm_num
      else (g i h0).mp (by simpa [u, r, c] using h (e.symm ⟨i, â.mpr ⟨Û i, h0⟩⟩)),
      λ h j => (g (e j).1 (a j)).mpr (h (e j).1)⟩
  · refine ἑ rfl λ j _ => ?_
    rw [show 2 * r j = c j ^ (-(1 / 2 : ℝ)) by
      dsimp only [r]; rw [show 2 * (1 / (2 * Ã (c j))) = (Ã (c j))⁻¹ by field_simp [(ä.mpr (l j)).ne'],
        Ἐ, ← Ξ (l j).le], ← Ŭ (l j).le]; congr 1; ring
lemma 𝕨 {n k : ℕ} (f : E k →ₗᵢ[ℝ] E n) (b : ∀ i, 0 < ‖Â f i‖ ^ 2) :
    let c : Fin n → ℝ := λ i => ‖Â f i‖ ^ 2
    let u : Fin n → E k := λ i => ‖Â f i‖⁻¹ • Â f i
    let r : Fin n → ℝ := λ i => 1 / (2 * Ã (c i))
    Ĥ c u ∧ (∀ i, 0 < r i) ∧ {x : E k | ∀ i, |⟪u i, x⟫| ≤ r i} = f ⁻¹' cube n ∧
    ∏ i, (2 * r i) ^ c i = ∏ i, c i ^ (-c i / 2) := by
  intro c u r
  have a : ∀ i, Â f i ≠ 0 := λ i h => by have := b i; rw [h, ὓ, Τ Ν] at this; linarith
  have e : ∀ i, ‖u i‖ = 1 := λ i => by
    dsimp only [u]; rw [ţ, ã, à (ď.mpr (Ĕ.mpr (a i))), ϒ (Ĕ.mpr (a i)).ne']
  refine ⟨⟨b, e, by
    rw [← Ἤ f]; unfold í; refine Ê rfl λ i _ => ?_
    ext r' s'; simp only [Ι, ó, ß, Ŏ, ç, u, c, υ]
    have := (Ĕ.mpr (a i)).ne'; field_simp⟩,
    λ i => î 𝓋 (Ý ř (ä.mpr (b i))), ?_, ?_⟩
  · rw [Ϙ]; ext x; simp only [ŉ, u, r, c, ö, ă, ἕ (Č _)]
    refine forall_congr' λ i => ?_
    have d := Ĕ.mpr (a i)
    rw [à (ď.mpr d), Ῥ d, show ‖Â f i‖ * (1 / (2 * ‖Â f i‖)) = 1 / 2 by field_simp [d.ne']]
  · refine ἑ rfl λ i _ => ?_
    rw [show 2 * r i = c i ^ (-(1 / 2 : ℝ)) by
      dsimp only [r]; rw [show 2 * (1 / (2 * Ã (c i))) = (Ã (c i))⁻¹ by field_simp [(ä.mpr (b i)).ne'],
        Ἐ, ← Ξ (b i).le], ← Ŭ (b i).le]; congr 1; ring
lemma 𝕕 {n k : ℕ} (u : Fin n → E k) (s : ∀ i, ‖u i‖ = 1) :
    ∃ (M : ℕ) (C : Fin M → Ò (Fin n)) (c : Fin M → Fin n) (b : Fin n → Fin M),
      (∀ α, (C α).Nonempty ∧ c α ∈ C α) ∧
      Õ4 ((Ç : Ò (Fin M)) : Set (Fin M)) C ∧
      Ç.biUnion C = Ç ∧
      (∀ i α, b i = α ↔ i ∈ C α) ∧
      (∀ α i, i ∈ C α ↔ ⟪u (c α), u i⟫ ^ 2 = 1) := by
  let a : Fin n → Ò (Fin n) := λ i => Ç.filter λ j => ⟪u i, u j⟫ ^ 2 = 1
  have d : ∀ i, i ∈ a i := λ i => â.mpr ⟨Û _, by rw [Ĺ, s i]; norm_num⟩
  have o : ∀ i j, a i = a j ∨ ά (a i) (a j) := λ i j => by
    by_cases y : ⟪u i, u j⟫ ^ 2 = 1
    · left; ext l; have G := ⅆ (s i) (s j) y
      have z : ⟪u j, u l⟫ ^ 2 = ⟪u i, u l⟫ ^ 2 := by conv_lhs => rw [G]; rw [ö, ô, y, þ]
      simp only [a, â, Û, ᾴ, z]
    · right; rw [𝒹]; intro l A x
      have v := (â.mp A).2; have t := (â.mp x).2
      have D : ⟪u i, u l⟫ ^ 2 = ⟪u j, u l⟫ ^ 2 * ⟪u i, u j⟫ ^ 2 := by conv_lhs => rw [ⅆ (s j) (s l) t]; rw [Ē, ô]
      rw [v, t, þ] at D; exact y D.symm
  let f := Ç.image a
  let m : f ≃ Fin f.card := f.equivFinOfCardEq rfl
  let C : Fin f.card → Ò (Fin n) := λ α => (m.symm α).1
  have p : ∀ α, (C α).Nonempty := λ α => by obtain ⟨i, _, q⟩ := Ή.mp (m.symm α).2; exact ⟨i, by dsimp only [C]; rw [← q]; exact d i⟩
  let c : Fin f.card → Fin n := λ α => ᾐ (p α)
  have g : ∀ α, c α ∈ C α := λ α => Ὺ (p α)
  have e : ∀ α, C α = a (c α) := λ α => by
    obtain ⟨i, _, q⟩ := Ή.mp (m.symm α).2
    dsimp only [C]; rw [← q]; exact (o i (c α)).resolve_right (Ì4.mpr ⟨c α, q.symm ▸ g α, d _⟩)
  have ĉ : Õ4 ((Ç : Ò (Fin f.card)) : Set (Fin f.card)) C := λ α _ β _ r => by
    obtain ⟨H, _, v⟩ := Ή.mp (m.symm α).2; obtain ⟨F, _, t⟩ := Ή.mp (m.symm β).2
    change ά (C α) (C β); dsimp only [C]; rw [← v, ← t]
    exact (o H F).resolve_left λ w => r (m.symm.injective (ᾕ.ext (by rw [← v, ← t, w])))
  let b : Fin n → Fin f.card := λ i => m ⟨a i, Á3 a (Û i)⟩
  have B : ∀ i α, b i = α ↔ i ∈ C α := λ i α =>
    ⟨λ h => h ▸ by dsimp only [C, b]; simp [d i], λ q => by
      have w : C α = a i := by rw [e α] at q ⊢; exact (o (c α) i).resolve_right (Ì4.mpr ⟨i, q, d i⟩)
      dsimp only [b]; rw [show (⟨a i, Á3 a (Û i)⟩ : f) = m.symm α from ᾕ.ext w.symm, Equiv.apply_symm_apply]⟩
  exact ⟨f.card, C, c, b, λ α => ⟨p α, g α⟩, ĉ,
    by ext i; simp only [Ù1, Û, ᾴ, iff_true]; exact ⟨b i, (B i (b i)).mp rfl⟩,
    B, λ α i => by rw [e α]; simp [a]⟩
theorem ℽ {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (f : E k →ₗᵢ[ℝ] E n)
    (yF : ∀ i : Fin n, ‖Â f i‖ ^ 2 = 1 / ((n / k : ℕ) : ℝ) ∨ ‖Â f i‖ ^ 2 = 1 / ((n / k + 1 : ℕ) : ℝ))
    (yO : sectionVolume f = Ë (∏ i : Fin n, (‖Â f i‖ ^ 2) ^ (-(‖Â f i‖ ^ 2) / 2))) :
    IsBalanced k f.toLinearMap.range := by
  let q := n / k; have hQ : (0 : ℝ) < q := ø.mpr (𝓨 hkn (by omega))
  let c : Fin n → ℝ := λ i => ‖Â f i‖ ^ 2
  have m : ∀ i, 0 < c i := λ i => by rcases yF i with h | h <;> dsimp only [c] <;> rw [h] <;> positivity
  let u : Fin n → E k := λ i => ‖Â f i‖⁻¹ • Â f i
  let r : Fin n → ℝ := λ i => 1 / (2 * Ã (c i))
  obtain ⟨z, yJ, yL, l⟩ := 𝕨 f m
  have wS : 0 < ∏ i : Fin n, c i ^ (-c i / 2) := ϲ λ i _ => Ļ (m i) _
  have hE0 : ∑ i : Fin n, ∑ j : Fin n, c i * c j * ⟪u i, u j⟫ ^ 2 * (1 - ⟪u i, u j⟫ ^ 2) = 0 := by
    have X := (𝒬 z r yJ).2
    have hVB : (É {x : E k | ∀ i, |⟪u i, x⟫| ≤ r i}).toReal = ∏ i : Fin n, (2 * r i) ^ c i := by
      rw [yL, l]; change (sectionVolume f).toReal = _; rw [yO, ş wS.le]
    rw [hVB, ὃ (l ▸ wS).ne', 𝓻, Ď] at X
    refine Ŕ X (Ĝ λ i _ => Ĝ λ j _ => ?_)
    have h := ϯ (u i) (u j); rw [z.2.1 i, z.2.1 j, ç] at h
    exact Ð (Ð (Ð (m i).le (m j).le) (Í _)) (by nlinarith [ü ⟪u i, u j⟫, ê ⟪u i, u j⟫])
  have x0 : ∀ i j, ⟪u i, u j⟫ = 0 ∨ ⟪u i, u j⟫ ^ 2 = 1 := λ i j => by
    have Y : ∀ H B, 0 ≤ c H * c B * ⟪u H, u B⟫ ^ 2 * (1 - ⟪u H, u B⟫ ^ 2) := λ H B => by
      have h := ϯ (u H) (u B); rw [z.2.1 H, z.2.1 B, ç] at h
      exact Ð (Ð (Ð (m H).le (m B).le) (Í _)) (by nlinarith [ü ⟪u H, u B⟫, ê ⟪u H, u B⟫])
    have o := (ὧ λ H _ => Ĝ λ B _ => Y H B).mp hE0 i (Û i)
    have T := (ὧ λ B _ => Y i B).mp o j (Û j)
    have h3 : ⟪u i, u j⟫ ^ 2 * (1 - ⟪u i, u j⟫ ^ 2) = 0 := (𝓍.mp (by linarith : c i * c j * (⟪u i, u j⟫ ^ 2 * (1 - ⟪u i, u j⟫ ^ 2)) = 0)).resolve_left (Ý (m i) (m j)).ne'
    rcases 𝓍.mp h3 with h | h
    · exact Ž (Ἲ.mp h)
    · exact ϐ (by linarith)
  obtain ⟨M, C, rep, b0, hCne, ĉ, hU, hb0, hCiff⟩ := 𝕕 u z.2.1
  have zI : ∀ α, ∑ j ∈ C α, c j = 1 := λ α => by
    have o := z.sum_sq_inner (u (rep α)); rw [z.2.1, İ, ← hU, 𝓶 ĉ] at o
    rw [← o, Ò.sum_eq_single α]
    · exact Ê rfl λ j N => by rw [Ċ, (hCiff α j).mp N, ç]
    · intro β _ K; exact ϥ λ j N => by
        have P : j ∉ C α := Ò.disjoint_right.mp (ĉ (Û α) (Û β) K.symm) N
        rw [Ċ, (x0 (rep α) j).resolve_right λ h => P ((hCiff α j).mpr h), Τ Ν, Ď]
    · simp
  have hMk : M = k := by
    have o : (M : ℝ) = (k : ℝ) := by
      symm; rw [← z.sum_weights, ← hU, 𝓶 ĉ]; simp_rw [show ∀ α, ∑ j ∈ C α, (λ i => ‖Â f i‖ ^ 2) j = 1 from zI]; simp
    exact_mod_cast o
  subst hMk
  let v : Fin M → E M := λ t => u (rep t)
  have a : Orthonormal ℝ v := Æ2.mpr λ t1 L => by
    by_cases J : t1 = L
    · subst J; rw [ğ rfl, Ĺ, z.2.1, İ]
    · rw [Đ J]
      exact (x0 (rep t1) (rep L)).resolve_right λ h =>
        Ò.disjoint_right.mp (ĉ (Û t1) (Û L) J) (hCne L).2 ((hCiff t1 (rep L)).mpr h)
  let e : Ὼ (Fin M) ℝ (E M) := Ὼ.mkOfOrthogonalEqBot a (Submodule.orthogonal_eq_bot_iff.mpr
    (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card a.linearIndependent, Θ, 𝕮])))
  let b : Fin n → ℝ := λ i => ⟪v (b0 i), u i⟫
  have zW : ∀ i, b i = 1 ∨ b i = -1 := λ i => Å4.mp ((hCiff (b0 i) i).mp ((hb0 i (b0 i)).mp rfl))
  have yX : ∀ i, u i = b i • v (b0 i) := λ i => ⅆ (z.2.1 _) (z.2.1 _) ((hCiff (b0 i) i).mp ((hb0 i (b0 i)).mp rfl))
  let p : Fin M → ℝ := λ t => (C t).inf' (hCne t).1 r
  have G : ∀ t, 0 < p t := λ t => (Ô9 (hCne t).1).mpr λ i _ => yJ i
  have A : e.repr '' (f ⁻¹' cube n) = {y : E M | ∀ t, |y t| ≤ p t} := by
    rw [← yL]; ext y; constructor
    · rintro ⟨x, hx, rfl⟩ t; rw [Ò.le_inf'_iff (hCne t).1]; intro i I
      have V : |⟪u i, x⟫| ≤ r i := hx i
      rw [yX i, (hb0 i t).mpr I, ö, ă, show |b i| = 1 by rcases zW i with h | h <;> rw [h] <;> norm_num, þ] at V
      simpa [Ὼ.repr_apply_apply, e, v] using V
    · intro hy; refine ⟨e.repr.symm y, λ i => ?_, e.repr.apply_symm_apply y⟩
      change |⟪u i, e.repr.symm y⟫| ≤ r i
      rw [yX i, ö, ă, show |b i| = 1 by rcases zW i with h | h <;> rw [h] <;> norm_num, þ,
        show ⟪v (b0 i), e.repr.symm y⟫ = y (b0 i) by simpa [e, v] using (e.repr_apply_apply (e.repr.symm y) (b0 i)).symm]
      exact (hy (b0 i)).trans (Ϧ r ((hb0 i (b0 i)).mp rfl))
  have w : Þ f = ∏ t : Fin M, (2 * p t) := by
    have R : f ⁻¹' cube n = e.repr ⁻¹' {y : E M | ∀ t, |y t| ≤ p t} := by rw [← A, Set.preimage_image_eq _ e.repr.injective]
    have hcl : Ὃ {y : E M | ∀ t, |y t| ≤ p t} := by
      rw [show {y : E M | ∀ t, |y t| ≤ p t} = ⋂ t, {y : E M | |y t| ≤ p t} by ext y; simp]
      exact 𝒱 λ t => ϣ (ϵ.comp (ἓ t).continuous) Ö
    unfold Þ sectionVolume
    rw [R, e.measurePreserving_repr.measure_preimage hcl.measurableSet.nullMeasurableSet, ℙ p λ t => (G t).le,
      ← É7 λ t _ => by linarith [G t], ş (Ï2 λ t _ => by linarith [G t])]
  have g : ∀ t, 2 * p t ≤ ∏ i ∈ C t, (2 * r i) ^ c i := λ t => by
    rw [show 2 * p t = ∏ i ∈ C t, (2 * p t) ^ c i by rw [← 𝕛 (by linarith [G t]), zI t, À0]]
    exact Ὡ (λ _ _ => (Ļ (by linarith [G t]) _).le) λ i I =>
      Ϸ (by linarith [G t]) (by linarith [Ϧ r I]) (m i).le
  have yD : ∏ t : Fin M, (2 * p t) = ∏ t : Fin M, ∏ i ∈ C t, (2 * r i) ^ c i := by
    rw [← w, ← Ô3 ĉ, hU, l]; unfold Þ; rw [yO, ş wS.le]
  have d : ∀ t i, i ∈ C t → r i = p t := λ t i I => by
    have J := 𝓠 (λ s _ => by linarith [G s]) (λ s _ => ϲ λ j _ => Ļ (by linarith [yJ j]) _)
      (λ s _ => g s) yD t (Û t)
    have o : ∏ j ∈ C t, (2 * p t) ^ c j = ∏ j ∈ C t, (2 * r j) ^ c j := by
      rwa [← 𝕛 (by linarith [G t]), zI t, À0]
    have T := 𝓠 (λ j _ => (Ļ (by linarith [G t]) _).le)
      (λ j _ => Ļ (by linarith [yJ j]) _)
      (λ j N => Ϸ (by linarith [G t]) (by linarith [Ϧ r N]) (m j).le) o i I
    by_contra K
    exact (Ã2 (by linarith [G t]) (by linarith [ē (Ϧ r I) (ϑ K)]) (m i)).ne T
  have D : ∀ t i, i ∈ C t → c i = c (rep t) := λ t i I => by
    have o : r i = r (rep t) := by rw [d t i I, d t (rep t) (hCne t).2]
    dsimp only [r] at o
    have T : Ã (c i) = Ã (c (rep t)) := by have := ī Inv.inv o; simp only [Γ, 𝔻] at this; linarith
    have h3 := ī (· ^ 2) T; rwa [ò (m i).le, ò (m _).le] at h3
  have U : ∀ t, blockSize b0 t = (C t).card := λ t => by rw [Ἇ]; congr 1; ext i; simp [hb0]
  have Z : ∀ t, blockSize b0 t = n / M ∨ blockSize b0 t = n / M + 1 := λ t => by
    rw [U t]
    have hm : ((C t).card : ℝ) * c (rep t) = 1 := by
      have o := zI t; rwa [Ê rfl λ i I => D t i I, ψ, ἀ] at o
    rcases yF (rep t) with h | h
    · left; change c (rep t) = 1 / (q : ℝ) at h; rw [h] at hm
      exact_mod_cast (show ((C t).card : ℝ) = (q : ℝ) by field_simp [hQ.ne'] at hm; linarith)
    · right; change c (rep t) = 1 / ((q + 1 : ℕ) : ℝ) at h; rw [h] at hm
      have hqp : (0 : ℝ) < (q + 1 : ℕ) := by positivity
      exact_mod_cast (show ((C t).card : ℝ) = ((q + 1 : ℕ) : ℝ) by field_simp [hqp.ne'] at hm; linarith)
  have O : Nat.card {t : Fin M // blockSize b0 t = n / M + 1} = n % M := by
    rw [ὲ, ί]
    let S := Ç.filter λ t : Fin M => blockSize b0 t = n / M + 1
    have hsum : ∑ t : Fin M, blockSize b0 t = n := by
      simp_rw [U]; rw [← Ò.card_biUnion ĉ, hU, ῖ, Θ]
    have hw : ∑ t : Fin M, blockSize b0 t = (M - S.card) * (n / M) + S.card * (n / M + 1) := by
      rw [← Ò.sum_compl_add_sum S]; congr 1
      · rw [Ê rfl λ t J => (Z t).resolve_right (by simpa [S] using J), ψ, ó, 𝖎, Θ]
      · rw [Ê rfl λ t J => by simpa [S] using J, ψ, ó]
    have hle : S.card ≤ M := by simpa [Θ] using Ò.card_le_univ S
    have o := Μ n M
    have T : (M - S.card) * (n / M) + S.card * (n / M) = M * (n / M) := by rw [← Nat.add_mul, 𝖏 hle]
    change S.card = n % M; nlinarith
  refine ⟨b0, b, zW, Z, O, ?_⟩
  have W : ∀ t, f (v t) = Ã (c (rep t)) • (Î 2 λ i : Fin n => if b0 i = t then b i else 0 : E n) := λ t => by
    ext i; rw [← ŗ f i (v t)]
    change ⟪Â f i, v t⟫ = Ã (c (rep t)) * (if b0 i = t then b i else 0)
    have hr : Â f i = Ã (c i) • u i := by
      dsimp only [u, c]; rw [ἕ (Č _), Ķ, Ϩ (Ĕ.mpr (λ h => by have := m i; dsimp only [c] at this; rw [h, ὓ, Τ Ν] at this; linarith)).ne', Ű]
    rw [hr, ö, yX i, ö]
    by_cases F : b0 i = t
    · rw [ğ F, F, Ĺ, z.2.1, İ, ç, D t i ((hb0 i t).mp F)]
    · rw [Đ F, Ď, show ⟪v (b0 i), v t⟫ = 0 by simpa [F] using Æ2.mp a (b0 i) t, Ď, Ď]
  refine Ŕ ?_ (𝖄.mpr ?_)
  · rintro _ ⟨x, rfl⟩
    rw [show x = ∑ t, (e.repr x t) • v t by simpa [e] using (e.sum_repr x).symm, map_sum]
    exact 𝖃 _ λ t _ => by rw [Ϫ]; change (e.repr x t) • f (v t) ∈ _; rw [W t, Ķ]; exact Ῡ _ _ (𝓔 ⟨t, rfl⟩)
  · rintro _ ⟨t, rfl⟩
    refine ⟨(Ã (c (rep t)))⁻¹ • v t, ?_⟩
    rw [Ϫ]; change (Ã (c (rep t)))⁻¹ • f (v t) = _
    rw [W t, Ķ, ϒ (ä.mpr (m _)).ne', Ű]
theorem 𝒟 {k q : ℕ} (J : 1 ≤ k) (P : 1 ≤ q) (f : E k →ₗᵢ[ℝ] E (q * k)) :
    sectionVolume f ≤ balancedVolume (q * k) k ∧
    (sectionVolume f = balancedVolume (q * k) k ↔ IsBalanced k f.toLinearMap.range) := by
  have w : k ≤ q * k := Nat.le_mul_of_pos_left k (by omega)
  have g : (0 : ℝ) < q := ø.mpr (by omega)
  have l : balancedVolume (q * k) k = Ë (Ã ((q : ℝ) ^ k)) := by
    unfold balancedVolume; rw [𝖐 q (by omega), 𝖛]; simp
  obtain ⟨H, L, M, p, _⟩ := 𝕧 f
  let B := Ç.filter λ i : Fin (q * k) => Â f i ≠ 0
  let e  := (B.equivFinOfCardEq rfl).symm
  let c : Fin B.card → ℝ := λ j => ‖Â f (e j).1‖ ^ 2
  have D  := H.1
  obtain ⟨_, G, _, r, _⟩ := ⅎ H _ L
  have d : Þ f ≤ ∏ j, c j ^ (-c j / 2) := by
    change (É (f ⁻¹' cube (q * k))).toReal ≤ _; rw [← M, ← r]; exact G.trans_eq p
  have v : ∀ x : ℝ, 0 ≤ x → (if x = 0 then 0 else -x * Æ x) ≤ (1 / (q : ℝ)) * Æ q + (Æ q - 1) * (x - 1 / (q : ℝ)) := λ x N => by
    rcases ś N with rfl | a
    · simp only [↓ė]; rw [show (1 / (q : ℝ)) * Æ q + (Æ q - 1) * (0 - 1 / (q : ℝ)) = 1 / (q : ℝ) by ring]; positivity
    · rw [Đ a.ne']
      have o := á (𝕦 (ď.mpr (Ý g a))) a.le
      rw [Ÿ, ő g.ne' a.ne', mul_sub, 𝓎, ú (q : ℝ)⁻¹, ← Ę, Ϩ a.ne', þ, ç, ← Γ] at o
      linarith
  have b : ∑ i : Fin (q * k), (if ‖Â f i‖ ^ 2 = 0 then 0 else -(‖Â f i‖ ^ 2) * Æ (‖Â f i‖ ^ 2)) =
      2 * Æ (∏ j, c j ^ (-c j / 2)) := by
    have o : ∑ i : Fin (q * k), (if ‖Â f i‖ ^ 2 = 0 then 0 else -(‖Â f i‖ ^ 2) * Æ (‖Â f i‖ ^ 2)) = ∑ j, -(c j) * Æ (c j) := by
      rw [← 𝒩 (ὤ B) λ i _ z => by simp [show Â f i = 0 by simpa [B] using z],
        Ê rfl λ i z => by rw [Đ (Ŀ (Ĕ.mpr (â.mp z).2)).ne']]
      exact (𝔏 (λ j _ => (e j).1) (λ j _ => (e j).2) (λ _ _ _ _ h => e.injective (ᾕ.ext h))
        (λ i z => ⟨e.symm ⟨i, z⟩, Û _, by simp⟩) λ _ _ => rfl).symm
    rw [o, 𝓧 λ j _ => (Ļ (D j) _).ne', è]
    exact Ê rfl λ j _ => by rw [𝓦 (D j)]; ring
  have n : ∑ i : Fin (q * k), ((1 / (q : ℝ)) * Æ q + (Æ q - 1) * (‖Â f i‖ ^ 2 - 1 / (q : ℝ))) = (k : ℝ) * Æ q := by
    rw [ę, ψ, ἀ, ῖ, Θ,
      ← è, ũ, ψ, ἀ, ῖ, Θ, Ὥ f]
    push_cast; field_simp [g.ne']; ring
  have s : Æ (∏ j, c j ^ (-c j / 2)) ≤ Æ (Ã ((q : ℝ) ^ k)) := by
    rw [À2 (ℹ g.le k), Ὄ]
    have O := ċ λ i (_ : i ∈ Ç) => v (‖Â f i‖ ^ 2) (Í _)
    rw [b, n] at O; linarith
  have m  :=
    (Õ6 (ϲ λ j _ => Ļ (D j) _) (by positivity)).mp s
  refine ⟨by rw [← ū f, l]; exact ŋ (d.trans m), ⟨λ y => ?_, ὖ J w f⟩⟩
  have A : Þ f = Ã ((q : ℝ) ^ k) := by unfold Þ; rw [y, l, ş (by positivity)]
  have u : ∑ i : Fin (q * k), (((1 / (q : ℝ)) * Æ q + (Æ q - 1) * (‖Â f i‖ ^ 2 - 1 / (q : ℝ))) -
      (if ‖Â f i‖ ^ 2 = 0 then 0 else -(‖Â f i‖ ^ 2) * Æ (‖Â f i‖ ^ 2))) = 0 := by
    rw [ũ, n, b, Ŕ m (A ▸ d), À2 (ℹ g.le k), Ὄ]; ring
  have t : ∀ i : Fin (q * k), ‖Â f i‖ ^ 2 = 1 / (q : ℝ) := λ i => by
    have I := (ὧ λ j _ => ż.mpr (v _ (Í _))).mp u i (Û i)
    by_cases C : ‖Â f i‖ ^ 2 = 0
    · rw [C, ğ rfl] at I; have : (1 / (q : ℝ)) * Æ q + (Æ q - 1) * (0 - 1 / (q : ℝ)) - 0 = 1 / (q : ℝ) := by ring
      linarith [ᾃ.mpr g]
    · rw [Đ C] at I
      have a  := ē (Í _) (ϑ C)
      have K : Æ ((q : ℝ) * ‖Â f i‖ ^ 2)⁻¹ = ((q : ℝ) * ‖Â f i‖ ^ 2)⁻¹ - 1 := by
        rw [Ÿ, ő g.ne' a.ne', inv_eq_one_div, div_sub_one (Ý g a).ne', eq_div_iff (Ý g a).ne']
        have o : ‖Â f i‖ ^ 2 * (Æ q + Æ (‖Â f i‖ ^ 2)) = ‖Â f i‖ ^ 2 - 1 / (q : ℝ) := by linarith
        have := ī ((q : ℝ) * ·) o; rw [show (q : ℝ) * (‖Â f i‖ ^ 2 - 1 / (q : ℝ)) = (q : ℝ) * ‖Â f i‖ ^ 2 - 1 by field_simp [g.ne']] at this; linarith
      have o : ((q : ℝ) * ‖Â f i‖ ^ 2)⁻¹ = 1 := by by_contra F; linarith [Ã0 (ď.mpr (Ý g a)) F]
      have := inv_eq_one.mp o; field_simp [g.ne']; linarith
  refine ℽ J w f (λ i => Ž (by rw [𝖐 q (by omega)]; exact t i)) ?_
  rw [y, l]; congr 1; symm; simp_rw [t]
  rw [ᾂ, ῖ, Θ, ← ἶ, ← Ŭ (by positivity),
    show -(1 / (q : ℝ)) / 2 * ((q * k : ℕ) : ℝ) = -((k : ℝ) / 2) by push_cast; field_simp [g.ne'],
    Γ, Ὁ g.le, Ξ g.le, 𝔻, Ἐ, ← ἶ, ← Ŭ g.le]
  congr 1; ring
def Ü (n k:ℕ):ℝ :=
 Ã (((n/k:ℕ):ℝ)^(k-n % k)*(((n/k+1:ℕ):ℝ)^(n % k)))
lemma Ũ (n k:ℕ) :
  ŝ n k=Ë (Ü n k):=rfl
lemma Š {n k:ℕ} (d:1 ≤ k) (b:k ≤ n):0<Ü n k:=by
 unfold Ü
 have c:0< n/k:=𝓨 b (by omega)
 have a:(0:ℝ)<(n/k:ℕ):=ø.mpr c
 exact ä.mpr (Ý (Ἂ a _) (Ἂ (by positivity) _))
lemma 𝔚 {n k q:ℕ} (x:1 ≤ k) (u:1 ≤ q)
  (j:q*k ≤ n) (m:n<(q+1)*k) :
  Ü (n+1) k/Ü n k =
   Ã (((q+1:ℕ):ℝ)/(q:ℝ)):=by
 have a:0< k:=by omega
 have p:(0:ℝ)<(q:ℕ):=ø.mpr u
 have s:(0:ℝ)<((q+1:ℕ):ℝ):=by positivity
 have o:n/k=q:=by
  have v:q ≤ n/k:=(ϳ a).mpr j
  have w:n/k< q+1:=(ἳ a).mpr m
  omega
 set r:=n % k
 have i:r< k:=Ⅎ n a
 have l:n=q*k+r:=by
  have:=Μ n k;rw[o,ú k q] at this;omega
 have b:((n/k:ℕ):ℝ)^(k-n % k)*(((n/k+1:ℕ):ℝ)^(n % k)) =
   (q:ℝ)^(k-r)*((q+1:ℕ):ℝ)^r:=by rw[o]
 have c:(((n+1)/k:ℕ):ℝ)^(k-(n+1) % k)*((((n+1)/k+1:ℕ):ℝ)^((n+1) % k)) =
   (q:ℝ)^(k-r - 1)*((q+1:ℕ):ℝ)^(r+1):=by
  by_cases t:r+1< k
  ·have e:(n+1)/k=q:=by
    have v:q ≤ (n+1)/k:=(ϳ a).mpr (by omega)
    have w:(n+1)/k< q+1:=(ἳ a).mpr (by nlinarith)
    omega
   have g:(n+1) % k=r+1:=by
    have:=Μ (n+1) k;rw[e,ú k q] at this;omega
   rw[e,g,show k-(r+1)=k-r - 1 by omega]
  ·have h:r+1=k:=by omega
   have f:n+1=(q+1)*k:=by nlinarith
   rw[f,𝖐 (q+1) a,𝖛]
   simp[show k-r - 1=0 by omega,h]
 unfold Ü
 rw[b,c,←ἃ (by positivity)]
 congr 1
 have d:(q:ℝ)^(k-r)=(q:ℝ)^(k-r - 1)*(q:ℝ):=by
  rw[←ὄ,show k-r - 1+1=k-r by omega]
 rw[d,ὄ]
 field_simp[p.ne',s.ne',(Ἂ p (k-r - 1)).ne',(Ἂ s r).ne']
lemma 𝔘 {n k q:ℕ} (s:1 ≤ k) (B:2 ≤ q)
  (x:q*k< n) (A:n<(q+1)*k)
  (f:E k →ₗᵢ[ℝ] E n)
  (h:∀ (m:ℕ),q*k ≤  m→ m ≤ (q+1)*k→∀ g:E k →ₗᵢ[ℝ] E m,
   Þ g/Ü m k ≤ Þ f/Ü n k) :
  ∀ i:Fin n,1/((q+1:ℕ):ℝ) ≤ ‖Â f i‖^2∧‖Â f i‖^2 ≤ 1/(q:ℝ):=by
 have r:1 ≤ q:=by omega
 have F:(0:ℝ)<(q:ℕ):=ø.mpr (by omega)
 have I:(0:ℝ)<((q+1:ℕ):ℝ):=by positivity
 have z:k ≤ n:=by nlinarith
 have t:0<Ü n k:=Š s z
 have J:0<Þ f:=ϻ f
 intro i
 have l:‖Â f i‖^2 ≤ 1/(q:ℝ):=by
  obtain ⟨g,w⟩:=Î4 f i
  have d:0<Ü (n+1) k:=Š s (by omega)
  have c:=𝔚 s r x.le A
  have o:Þ g=Ã (1+‖Â f i‖^2)*Þ f:=by
   unfold Þ
   rw[w,Ὸ,ş (Ą _)]
  have y:=h (n+1) (by omega) (by omega) g
  rw[o,Α d t] at y
  have a:Ã (1+‖Â f i‖^2) ≤ Ã (((q+1:ℕ):ℝ)/(q:ℝ)):=by
   rw[←c,ἆ t]
   nlinarith
  have v:1+‖Â f i‖^2 ≤ ((q+1:ℕ):ℝ)/(q:ℝ):=by
   have p:=Ὣ (Ą _) a
   rwa[ῠ (by positivity),ῠ (by positivity)] at p
  have C:((q+1:ℕ):ℝ)/(q:ℝ)=1+1/(q:ℝ):=by push_cast;field_simp[F.ne']
  linarith
 have j:1/((q+1:ℕ):ℝ) ≤ ‖Â f i‖^2:=by
  have e:‖Â f i‖^2<1:=by
   have D:1/(q:ℝ) ≤ 1/2:=Ĩ (by norm_num) (by exact_mod_cast B)
   linarith
  have u:1 ≤ n:=by nlinarith
  obtain ⟨n',hn'⟩:∃ n',n=n'+1:=⟨n-1,by omega⟩
  subst hn'
  obtain ⟨g,w⟩:=𝕫 f i e
  have b:0<Ü n' k:=Š s (by nlinarith)
  have c:=𝔚 s r (by omega:q*k ≤ n') (by omega:n'<(q+1)*k)
  have o:Ã (1 - ‖Â f i‖^2)*Þ f ≤ Þ g:=by
   unfold Þ
   have p:=ἷ (ἔ g).ne w
   rwa[Ὸ,ş (Ą _)] at p
  have y:=h n' (by omega) (by omega) g
  have p:Ã (1 - ‖Â f i‖^2)*Þ f/Ü n' k ≤
    Þ f/Ü (n'+1) k :=
   ĸ (ϰ o b.le) y
  rw[Α b t] at p
  have a:Ã (1 - ‖Â f i‖^2) ≤ Ã ((q:ℝ)/((q+1:ℕ):ℝ)):=by
   have H:Ü n' k/Ü (n'+1) k =
     Ã ((q:ℝ)/((q+1:ℕ):ℝ)):=by
    rw[←inv_div,c,←Real.sqrt_inv,inv_div]
   rw[←H,ἆ t]
   nlinarith
  have v:1 - ‖Â f i‖^2 ≤ (q:ℝ)/((q+1:ℕ):ℝ):=by
   have G:=Ὣ (Ą _) a
   rwa[ῠ (by linarith),ῠ (by positivity)] at G
  have C:1-(q:ℝ)/((q+1:ℕ):ℝ)=1/((q+1:ℕ):ℝ):=by
   push_cast;field_simp[I.ne'];ring
  linarith
 exact ⟨j,l⟩
lemma 𝔣 {n k q : ℕ} (P : 1 ≤ k) (hq : 5 ≤ q) (d : q * k < n) (l : n < (q + 1) * k)
    (f : E k →ₗᵢ[ℝ] E n)
    (t : ∀ m, q * k ≤ m → m ≤ (q + 1) * k → ∀ g : E k →ₗᵢ[ℝ] E m, Þ g / Ü m k ≤ Þ f / Ü n k) :
    Þ f ≤ Ü n k ∧ (Þ f = Ü n k → IsBalanced k f.toLinearMap.range) := by
  have F : k ≤ n := by nlinarith
  have a : 1 ≤ q := by omega
  have C : (0 : ℝ) < (q : ℕ) := ø.mpr a
  have M : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have s := 𝔘 P (by omega) d l f t
  let c : Fin n → ℝ := λ i => ‖Â f i‖ ^ 2
  have I : ∀ i, 0 < c i := λ i => ġ (by positivity) (s i).1
  have zB : ∀ i, c i < 1 := λ i => π (s i).2 (by linarith [Ĩ (by norm_num : (0 : ℝ) < 5) (by exact_mod_cast hq : (5 : ℝ) ≤ q)])
  let u : Fin n → E k := λ i => ‖Â f i‖⁻¹ • Â f i
  let r : Fin n → ℝ := λ i => 1 / (2 * Ã (c i))
  obtain ⟨hF, yJ, yL, b⟩ := 𝕨 f I
  let B := ∏ i : Fin n, c i ^ (-c i / 2)
  have W : 0 < B := ϲ λ i _ => Ļ (I i) _
  have A := ϻ f; have w := Š P F
  have v : (k : ℝ) - ∑ i : Fin n, ∑ j : Fin n, ⟪Â f i, Â f j⟫ ^ 4 / (c i * c j) ≤ 20 * Æ (B / Þ f) := by
    have L := (𝒬 hF r yJ).2; rw [yL, b] at L
    have H : ∑ i : Fin n, ∑ j : Fin n, c i * c j * ⟪u i, u j⟫ ^ 2 * (1 - ⟪u i, u j⟫ ^ 2) = (k : ℝ) - ∑ i : Fin n, ∑ j : Fin n, ⟪Â f i, Â f j⟫ ^ 4 / (c i * c j) := by
      simp_rw [show ∀ i j, c i * c j * ⟪u i, u j⟫ ^ 2 * (1 - ⟪u i, u j⟫ ^ 2) = ⟪Â f i, Â f j⟫ ^ 2 - ⟪Â f i, Â f j⟫ ^ 4 / (c i * c j) from λ i j => by
        have T : ‖Â f i‖ ≠ 0 := (sq_pos_iff.mp (I i))
        have S : ‖Â f j‖ ≠ 0 := (sq_pos_iff.mp (I j))
        dsimp only [u, c]; rw [ö, Ē]; field_simp [T, S],
        ũ, show ∀ i, ∑ j : Fin n, ⟪Â f i, Â f j⟫ ^ 2 = ‖Â f i‖ ^ 2 from λ i => by simpa only [Ċ (Â f i)] using ἲ f (Â f i), Ὥ f]
    rwa [H] at L
  have wW : ∀ g : E k →ₗᵢ[ℝ] E n, sectionVolume g ≤ sectionVolume f := λ g => by
    rw [← ū g, ← ū f]; exact ŋ ((𝒮 w).mp (t n d.le l.le g))
  have O : ∑ i : Fin n, (1 - (q : ℝ) * c i) * (((q + 1 : ℕ) : ℝ) * c i - 1) ≤ 20 * Æ (B / Þ f) :=
    (Ï1 a c (λ i j => ⟪Â f i, Â f j⟫) (λ i => (s i).1) (λ i => (s i).2) (Ὥ f)
      (λ _ _ => Ċ _ _) (λ _ => Ĺ _)
      (λ i => by simpa only [Ċ (Â f i)] using ἲ f (Â f i))
      (λ i j K => Ħ.mpr ⟨by linarith [ϴ f wW i j K (zB i)], by have h := ϴ f wW j i K.symm (zB j); rw [Ċ (Â f i)] at h; linarith⟩)).trans v
  have U : n / k = q := by have := (ϳ (by omega)).mpr d.le; have := (ἳ (by omega)).mpr l; omega
  have D : n % k = n - q * k := by have := Μ n k; rw [U, ú k q] at this; omega
  have J : 2 * Æ (B / Ü n k) ≤ ĥ q * ∑ i : Fin n, (1 - (q : ℝ) * c i) * (((q + 1 : ℕ) : ℝ) * c i - 1) := by
    rw [ᾡ W.ne' w.ne', show Ü n k = Ã (((q : ℝ) ^ (k - (n - q * k))) * (((q + 1 : ℕ) : ℝ) ^ (n - q * k))) by unfold Ü; rw [U, D],
      ← 𝔡 P a d.le l c I (Ὥ f), è]
    exact ċ λ i _ => (Ὂ a (s i).1 (s i).2).2
  have y : 0 ≤ Æ (B / Þ f) := 𝓯 ((Ᾱ A).mpr (by
    obtain ⟨_, Z, _, z, _⟩ := ⅎ hF r yJ; change (É (f ⁻¹' cube n)).toReal ≤ B; rw [← yL, ← z]; exact Z.trans_eq b))
  have R : ĥ q < 1 / 10 := by linarith [𝕎 a, Ĩ (by norm_num : (0 : ℝ) < 10) (by linarith [show (5 : ℝ) ≤ q by exact_mod_cast hq] : (10 : ℝ) ≤ 2 * q)]
  have N : 0 ≤ ĥ q := by
    let e := (1 / ((q + 1 : ℕ) : ℝ) + 1 / (q : ℝ)) / 2
    have hlt : 1 / ((q + 1 : ℕ) : ℝ) < 1 / (q : ℝ) := Í4 C (by push_cast; linarith)
    have h0 := Ὂ a (c := e) (by dsimp only [e]; linarith) (by dsimp only [e]; linarith)
    have V : 0 < 1 - (q : ℝ) * e := by have := ἱ (show e < 1 / (q : ℝ) by dsimp only [e]; linarith) C; rw [ħ C.ne'] at this; linarith
    have Y : 0 < ((q + 1 : ℕ) : ℝ) * e - 1 := by have := ἱ (show 1 / ((q + 1 : ℕ) : ℝ) < e by dsimp only [e]; linarith) M; rw [ħ M.ne'] at this; linarith
    nlinarith [h0.1, h0.2, Ý V Y]
  have o : Æ (B / Þ f) = Æ (B / Ü n k) + Æ (Ü n k / Þ f) := by
    rw [← ő (î W w).ne' (î w A).ne']; congr 1; field_simp [w.ne', A.ne']
  have x : (1 - 10 * ĥ q) * Æ (B / Þ f) ≤ Æ (Ü n k / Þ f) := by nlinarith
  refine ⟨(Ᾱ A).mp ((Real.log_nonneg_iff (î w A)).mp (by nlinarith)), λ heq => ?_⟩
  have X : Æ (B / Þ f) = 0 := by
    rw [show Æ (Ü n k / Þ f) = 0 by rw [heq, ὃ w.ne', 𝓻]] at x
    have : 0 < 1 - 10 * ĥ q := by linarith
    nlinarith [y]
  have p : ∀ j : Fin n, 0 ≤ (1 - (q : ℝ) * c j) * (((q + 1 : ℕ) : ℝ) * c j - 1) := λ j =>
    Ð (by have := á (s j).2 C.le; rw [ħ C.ne'] at this; linarith)
      (by have := á (s j).1 M.le; rw [ħ M.ne'] at this; linarith)
  have G : ∑ i : Fin n, (1 - (q : ℝ) * c i) * (((q + 1 : ℕ) : ℝ) * c i - 1) = 0 :=
    Ŕ (by linarith) (Ĝ λ i _ => p i)
  refine ℽ P F f (λ i => ?_) ?_
  · rw [U]; rcases 𝓍.mp ((ὧ λ j _ => p j).mp G i (Û i)) with V | Y
    · left; dsimp only [c] at V; field_simp [C.ne']; linarith
    · right; dsimp only [c] at Y; field_simp [M.ne']; linarith
  · rw [← ū f, show Þ f = B from ((Æ1 A.ne').mp (by have := ī Á X; rwa [ℭ (î W A), ᾓ] at this)).symm]
def Ġ (q m:ℕ) (c:ℝ):ℝ :=
 ĭ q c/(2*c*(1-(m:ℝ)*c))
lemma Ð6 {m k:ℕ} {a:Fin m→ℝ} {u:Fin m→ E k}
  (l:Ĥ a u) {α β:Fin m} (z:α≠β) (hs:⟪u α,u β⟫^2<1) :
  a α*a β*⟪u α,u β⟫^2 ≤ (1-a α)*(1-a β):=by
 let ρ:ℝ:=⟪u α,u β⟫
 let A:ℝ:=1-a α - a β*ρ^2
 let B:ℝ:=ρ*(1-a α - a β)
 let C:ℝ:=1-a β - a α*ρ^2
 have c:∀ e g:ℝ,0 ≤ A*e^2+2*B*e*g+C*g^2:=λ e g=>by
  let w:E k:=e • u α+g • u β
  have o:a α*⟪u α,w⟫^2+a β*⟪u β,w⟫^2 ≤ ‖w‖^2:=by
   rw[←l.sum_sq_inner w]
   have j:({α,β}:Ò (Fin m))⊆Ç:=ὤ _
   have t:=Ò.sum_le_sum_of_subset_of_nonneg (f:=λ γ=>a γ*⟪u γ,w⟫^2) j
    (λ γ _ _=>Ð (l.1 γ).le (Í _))
   rwa[Ò.sum_pair z] at t
  have d:‖w‖^2=e^2+2*ρ*e*g+g^2:=by
   dsimp only[w,ρ]
   rw[ℓ,ţ,ţ,ô,ô,ã,ã,
    ü,ü,l.2.1 α,l.2.1 β,ö,Ē];ring
  have q:⟪u α,w⟫=e+ρ*g:=by
   dsimp only[w,ρ];rw[ύ,Ē,Ē,Ĺ,l.2.1 α];ring
  have n:⟪u β,w⟫=ρ*e+g:=by
   dsimp only[w,ρ];rw[ύ,Ē,Ē,Ĺ,l.2.1 β,
    Ċ (u β) (u α)];ring
  rw[d,q,n] at o
  dsimp only[A,B,C];linarith
 have h:0 ≤ A:=by simpa using c 1 0
 have b:0 ≤ A*C-B^2:=by
  rcases ś h with p | i
  ·have D:B=0:=by
    by_contra s
    have:=c (-(C+1)/(2*B)) 1
    rw[←p] at this
    have v:0*(-(C+1)/(2*B))^2+2*B*(-(C+1)/(2*B))*1+C*1^2=-1:=by
     field_simp[s];ring
    linarith
   rw[←p,D];norm_num
  ·have:=c (-B) A
   have r:A*(-B)^2+2*B*(-B)*A+C*A^2=A*(A*C-B^2):=by ring
   rw[r] at this
   exact Ó9 this i
 have y:A*C-B^2=(1 - ρ^2)*((1-a α)*(1-a β)-a α*a β*ρ^2):=by
  dsimp only[A,B,C];ring
 rw[y] at b
 have x:0<1 - ρ^2:=by linarith
 have:=Ó9 b x
 linarith
lemma 𝕌 {q b:ℕ} (f:1 ≤ q) (c:q ≤ b) :
  (b:ℝ) ≤ (q:ℝ)*(((q+1:ℕ):ℝ)/(q:ℝ))^(b-q):=by
 obtain ⟨d,rfl⟩:∃ d,b=q+d:=⟨b-q,by omega⟩
 clear c
 rw[Nat.add_sub_cancel_left]
 induction d with
 | zero=>simp
 | succ d ih =>
  have e:(0:ℝ)<(q:ℕ):=ø.mpr f
  have a:((q+(d+1):ℕ):ℝ) ≤ ((q+d:ℕ):ℝ)*(((q+1:ℕ):ℝ)/(q:ℝ)):=by
   rw[mul_div_assoc',ἆ e]
   push_cast;nlinarith [ļ (α:=ℝ) d]
  calc
   ((q+(d+1):ℕ):ℝ)
    ≤ ((q+d:ℕ):ℝ)*(((q+1:ℕ):ℝ)/(q:ℝ)):=a
   _ ≤ ((q:ℝ)*(((q+1:ℕ):ℝ)/(q:ℝ))^d)*(((q+1:ℕ):ℝ)/(q:ℝ)) :=
     ĺ ih (by positivity)
   _=(q:ℝ)*(((q+1:ℕ):ℝ)/(q:ℝ))^(d+1):=by rw[ὄ];ring
lemma É9 {n k q m l:ℕ} (X:2 ≤ k) (G:1 ≤ q)
  (J:q*k< n) (M:n<(q+1)*k) (V:m ≤ q) (W:l ≤ q) :
  let R:ℝ:=(q:ℝ)⁻¹*Ã ((((q+1:ℕ):ℝ)/(q:ℝ))^(2*q-m - l))
  (k=2→1 ≤ R*Ü n k) ∧
  (2< k→Ü (n-m - l) (k-2) ≤ R*Ü n k):=by
 intro R
 have v:(0:ℝ)<(q:ℕ):=ø.mpr G
 have Y:(0:ℝ)<((q+1:ℕ):ℝ):=by positivity
 have h:(1:ℝ) ≤ ((q+1:ℕ):ℝ)/(q:ℝ) :=
  (Ᾱ v).mpr (by push_cast;linarith)
 have P:0< R:=by dsimp only[R];positivity
 have O:n/k=q:=by
  have D:q ≤ n/k:=(ϳ (by omega)).mpr J.le
  have T:n/k< q+1:=(ἳ (by omega)).mpr M
  omega
 have o:n % k=n-q*k:=by
  have:=Μ n k;rw[O,ú k q] at this;omega
 have g:(Ü n k)^2 =
   (q:ℝ)^k*(((q+1:ℕ):ℝ)/(q:ℝ))^(n-q*k):=by
  unfold Ü
  rw[ò (by positivity),O,o,Ś]
  have p:n-q*k ≤ k:=by
   have:(q+1)*k=q*k+k:=by ring
   omega
  have y:(q:ℝ)^k=(q:ℝ)^(k-(n-q*k))*(q:ℝ)^(n-q*k):=by
   rw[←ὅ,𝖏 p]
  rw[y];field_simp[(Ἂ v (n-q*k)).ne']
 constructor
 ·intro C
  subst C
  have L:n=2*q+1:=by omega
  have r:(q:ℝ) ≤ Ü n 2:=by
   have D:(q:ℝ)^2 ≤ (Ü n 2)^2:=by
    rw[g,show n-q*2=1 by omega,pow_one]
    have:(q:ℝ)^2*(((q+1:ℕ):ℝ)/(q:ℝ))=(q:ℝ)*((q+1:ℕ):ℝ):=by
     field_simp[v.ne']
    rw[this];push_cast;nlinarith
   nlinarith [Š (by omega:1 ≤ 2) (by omega:2 ≤ n)]
  have s:(q:ℝ)⁻¹ ≤ R:=by
   dsimp only[R]
   have D:(1:ℝ) ≤ Ã ((((q+1:ℕ):ℝ)/(q:ℝ))^(2*q-m - l)):=by
    rw[←ᾦ];exact 𝓘 (𝔩 h)
   nlinarith [ď.mpr v]
  calc
   (1:ℝ)=(q:ℝ)⁻¹*(q:ℝ):=(ϒ v.ne').symm
   _ ≤ R*Ü n 2:=Ă s r v.le P.le
 ·intro C
  let N:=n-m - l
  let a:=k-2
  have b:0< a:=by omega
  have w:q*k=q*a+2*q:=by
   have u:k=a+2:=by dsimp only[a];omega
   rw[u,mul_add];ring
  have i:q*a ≤ N:=by dsimp only[N];omega
  let d:=N/a
  let c:=N % a
  have f:q ≤ d:=(ϳ b).mpr i
  have e:c< a:=Ⅎ N b
  have t:N=d*a+c:=by
   have:=Μ N a;rw[ú a d] at this;omega
  have j:(Ü N a)^2 ≤
    (q:ℝ)^a*(((q+1:ℕ):ℝ)/(q:ℝ))^(N-q*a):=by
   unfold Ü
   rw[ò (by positivity)]
   have D:=ᾑ (by positivity) (𝕌 G f) (a-c)
   have T:=ᾑ (by positivity) (𝕌 G (by omega:q ≤ d+1)) c
   calc
    ((d:ℝ)^(a-c))*(((d+1:ℕ):ℝ)^c)
     ≤ ((q:ℝ)*(((q+1:ℕ):ℝ)/(q:ℝ))^(d-q))^(a-c) *
      ((q:ℝ)*(((q+1:ℕ):ℝ)/(q:ℝ))^(d+1-q))^c :=
      Ă D T (by positivity) (by positivity)
    _=(q:ℝ)^((a-c)+c) *
      (((q+1:ℕ):ℝ)/(q:ℝ))^((d-q)*(a-c)+(d+1-q)*c):=by
      rw[ô,ô,←𝓇,←𝓇];ring_nf
    _=(q:ℝ)^a*(((q+1:ℕ):ℝ)/(q:ℝ))^(N-q*a):=by
      have H:(a-c)+c=a:=𝖏 e.le
      have I:(d-q)*(a-c)+(d+1-q)*c=N-q*a:=by
       zify [e.le,f,i,show q ≤ d+1 by omega]
       have U:(N:ℤ)=(d:ℤ)*(a:ℤ)+(c:ℤ):=by exact_mod_cast t
       linarith
      rw[H,I]
  have F:(Ü N a)^2 ≤ (R*Ü n k)^2:=by
   rw[ô,g]
   have x:R^2=(q:ℝ)⁻¹^2*(((q+1:ℕ):ℝ)/(q:ℝ))^(2*q-m - l):=by
    dsimp only[R];rw[ô,ò (by positivity)]
   rw[x]
   have B:(2*q-m - l)+(n-q*k)=N-q*a:=by dsimp only[N];omega
   have A:(q:ℝ)^k=(q:ℝ)^2*(q:ℝ)^a:=by
    rw[←ὅ,show 2+a=k by omega]
   calc
    (Ü N a)^2
     ≤ (q:ℝ)^a*(((q+1:ℕ):ℝ)/(q:ℝ))^(N-q*a):=j
    _=(q:ℝ)⁻¹^2*(((q+1:ℕ):ℝ)/(q:ℝ))^(2*q-m - l) *
      ((q:ℝ)^k*(((q+1:ℕ):ℝ)/(q:ℝ))^(n-q*k)):=by
      rw[←B,ὅ,A];field_simp[v.ne']
  have S:=Š (by omega:1 ≤ a) (by nlinarith:a ≤ N)
  have K:=Š (by omega:1 ≤ k) (by nlinarith:k ≤ n)
  have z:0< R*Ü n k:=Ý P K
  nlinarith
def Ń (t a:ℝ):ℝ :=
 if 1-2*t< a then a - (1-2*t)
 else if a < -1+2*t then (-1+2*t)-a else 0
lemma Ï0 (t:ℝ):Į (Ń t):=by
 unfold Ń
 exact Į.ite ἠ (ℊ.sub ῆ)
  (Į.ite measurableSet_Iio (ῆ.sub ℊ) ῆ)
lemma Ð4 {t d:ℝ} (i:0< t) (j:t ≤ 1/2) (c:d∈ï (-1:ℝ) 1) :
  É {b:ℝ | |b| ≤ 1∧2*(1-t) < |d+b|}=Ë (Ń t d):=by
 unfold Ń
 by_cases e:1-2*t< d
 ·rw[ğ e]
  have a:{b:ℝ | |b| ≤ 1∧2*(1-t) < |d+b|}=Ì2 (2*(1-t)-d) 1:=by
   ext b;simp only[ŉ,Set.mem_Ioc,Ħ]
   constructor
   ·rintro ⟨⟨hz2l,hz2r⟩,hgt⟩
    refine ⟨?_,hz2r⟩
    rcases lt_abs.mp hgt with h | h <;> linarith [c.1,c.2]
   ·rintro ⟨h1,h2⟩
    refine ⟨⟨by linarith [c.2],h2⟩,lt_abs.mpr (Ž (by linarith))⟩
  rw[a,Ø7];congr 1;ring
 ·rw[Đ e]
  by_cases f:d < -1+2*t
  ·rw[ğ f]
   have a:{b:ℝ | |b| ≤ 1∧2*(1-t) < |d+b|}=Ø9 (-1) (-2*(1-t)-d):=by
    ext b;simp only[ŉ,Ö6,Ħ]
    constructor
    ·rintro ⟨⟨hz2l,hz2r⟩,hgt⟩
     refine ⟨hz2l,?_⟩
     rcases lt_abs.mp hgt with h | h <;> linarith [c.1,c.2]
    ·rintro ⟨h1,h2⟩
     refine ⟨⟨h1,by linarith [c.1]⟩,lt_abs.mpr (ϐ (by linarith))⟩
   rw[a,Real.volume_Ico];congr 1;ring
  ·rw[Đ f]
   have a:{b:ℝ | |b| ≤ 1∧2*(1-t) < |d+b|}=∅:=by
    ext b;simp only[ŉ,𝕳,iff_false,not_and,đ]
    intro g
    rw[Ħ] at g ⊢;constructor <;> linarith
   rw[a,ᾗ,Ù0]
lemma Ì7 {t : ℝ} (l : 0 < t) (m : t ≤ 1 / 2) :
    ∫⁻ z in ï (-1 : ℝ) 1, Ë (Ń t z) = Ë (4 * t ^ 2) := by
  have d : ∀ z, Ń t z = max 0 (|z| - (1 - 2 * t)) := λ z => by
    unfold Ń; split_ifs with o n
    · rw [à (by linarith), ᾤ (by linarith)]
    · rw [ϫ (by linarith), ᾤ (by linarith)]; ring
    · rw [ὐ]; rcases le_or_gt 0 z with h | h
      · rw [ą h]; linarith
      · rw [ϫ h]; linarith
  have k : Ó (Ń t) := by
    rw [show Ń t = λ z => max 0 (|z| - (1 - 2 * t)) from funext d]
    exact Ö.max (ϵ.sub Ö)
  rw [← Ε k.integrableOn_Icc (Ú λ z => by rw [d]; exact ĵ _ _)]
  congr 1
  rw [ῄ, ← Ἠ (by norm_num : (-1 : ℝ) ≤ 1)]
  have c := λ a b => k.intervalIntegrable (μ := É) a b
  rw [← 𝓿 (c (-1) 0) (c 0 1)]
  have e : ∫ z in (-1 : ℝ)..0, Ń t z = ∫ z in (0 : ℝ)..1, Ń t z := by
    have := 𝕬 (f := Ń t) (a := (0 : ℝ)) (b := 1)
    simp only [𝓲, d, 𝔮] at this; simpa [d] using this.symm
  rw [e, ← two_mul, ← 𝓿 (c 0 (1 - 2 * t)) (c (1 - 2 * t) 1)]
  have i : ∫ z in (0 : ℝ)..(1 - 2 * t), Ń t z = 0 := by
    rw [Ῠ λ z g => show Ń t z = 0 by
      rw [ℾ (by linarith : (0 : ℝ) ≤ 1 - 2 * t)] at g
      rw [d, ą g.1, ὐ (by linarith [g.2])]]
    simp
  have j : ∫ z in (1 - 2 * t)..1, Ń t z = 2 * t ^ 2 := by
    rw [Ῠ λ z g => show Ń t z = z - (1 - 2 * t) by
      rw [ℾ (by linarith : 1 - 2 * t ≤ 1)] at g
      rw [d, ą (by linarith [g.1]), ᾤ (by linarith [g.1])]]
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) (Ö.intervalIntegrable _ _)]
    simp only [integral_id, intervalIntegral.integral_const, ó]; ring
  rw [i, j]; ring
lemma Ñ5 {f g h : ℝ → ℝ} (G : Ó f) (F : Ó g)
    (e : ∀ x, 0 < f x) (i : ∀ x, 0 < g x) (t : ∀ x, 0 < h x)
    (s : Ø f) (r : Ø g) (D : Ø h)
    (q : ∀ x y, Ã (f x * g y) ≤ h ((x + y) / 2)) :
    Ã ((∫ x, f x) * (∫ y, g y)) ≤ ∫ z, h z := by
  set a := ∫ x, f x
  set b := ∫ y, g y
  have k  := 𝓊 G s (λ x => (e x).le) (e 0).ne'
  have n  := 𝓊 F r (λ x => (i x).le) (i 0).ne'
  have u : Ā (λ x => f x / a) := ⟨G.div_const _, λ x => î (e x) k, s.div_const _, by rw [ὕ, ὃ k.ne']⟩
  have Ϯ : Ā (λ y => g y / b) := ⟨F.div_const _, λ y => î (i y) n, r.div_const _, by rw [ὕ, ὃ n.ne']⟩
  set T := œ (λ x => f x / a) (λ y => g y / b)
  set Φ : ℝ → ℝ := λ x => (x + T x) / 2
  have m  := Ὶ u Ϯ
  have j  := (StrictMono.div_const (strictMono_id.add m) (by norm_num : (0 : ℝ) < 2)).injective
  have B : ∀ x, Õ Φ ((1 + (f x / a) / (g (T x) / b)) / 2) x := λ x =>
    (((ἥ x).add (ὴ u Ϯ x)).div_const 2).congr_of_eventuallyEq (Ú λ _ => rfl)
  have v : ∀ x ∈ (Ć : Set ℝ), HasFDerivWithinAt Φ
      (τ (1 : ℝ →L[ℝ] ℝ) ((1 + (f x / a) / (g (T x) / b)) / 2)) Ć x :=
    λ x _ => (B x).hasFDerivAt.hasFDerivWithinAt
  have l := 𝒜 É Œ.univ v
    j.injOn (λ z => Ë (h z))
  rw [ᾀ] at l
  have d : ∫⁻ x : ℝ, Ë (Ã (a * b) * (f x / a)) ≤ ∫⁻ z : ℝ, Ë (h z) := by
    calc ∫⁻ x : ℝ, Ë (Ã (a * b) * (f x / a))
        ≤ ∫⁻ x : ℝ, Ë |(τ (1 : ℝ →L[ℝ] ℝ)
            ((1 + (f x / a) / (g (T x) / b)) / 2)).det| * Ë (h (Φ x)) := by
          refine ι λ x => ?_
          have J := e x; have A := i (T x)
          have p : (τ (1 : ℝ →L[ℝ] ℝ)
              ((1 + (f x / a) / (g (T x) / b)) / 2)).det = (1 + (f x / a) / (g (T x) / b)) / 2 := by
            have w : (τ (1 : ℝ →L[ℝ] ℝ)
                ((1 + (f x / a) / (g (T x) / b)) / 2)).toLinearMap =
                ((1 + (f x / a) / (g (T x) / b)) / 2) • ϩ.id := by ext; simp [ú]
            change ᾳ _ = _; rw [w, À5, Module.finrank_self, pow_one, À9, ç]
          have c : 0 < (1 + (f x / a) / (g (T x) / b)) / 2 := by positivity
          rw [p, à c, ← ň c.le]
          refine ŋ ?_
          have C : Ã ((f x / a) / (g (T x) / b)) ≤ (1 + (f x / a) / (g (T x) / b)) / 2 := by
            have := Í (Ã ((f x / a) / (g (T x) / b)) - 1)
            rw [sub_sq, ò (by positivity)] at this; linarith
          have H := q x (T x)
          have o : Ã (a * b) * (f x / a) =
              Ã ((f x / a) / (g (T x) / b)) * Ã (f x * g (T x)) := by
            symm; rw [← ź (by positivity)]
            have I : (f x / a) / (g (T x) / b) * (f x * g (T x)) = (a * b) * (f x / a) ^ 2 := by
              field_simp [k.ne', n.ne', A.ne']
            rw [I, ź (by positivity), ἕ (by positivity)]
          rw [o]
          exact Ă C H (Ą _) c.le
      _ = ∫⁻ z in Φ '' Ć, Ë (h z) := l.symm
      _ ≤ ∫⁻ z : ℝ, Ë (h z) := Ä9 _ _
  rw [← Ε (u.int.const_mul _) (ı _ λ x => Ð (Ą _) (Ο (e x).le k.le)),
    ← Ε D (ı _ λ z => (t z).le),
    𝓜 (ž λ z => (t z).le),
    ć, u.mass, ç] at d
  exact d

lemma Ἡ {ε : ℝ} (c : 0 < ε) :
    ∀ k : ℕ, Ø (λ x : Fin k → ℝ => Á (-ε * ∑ j, (x j) ^ 2)) := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have d  := Å c
    have a := d.mul_prod ih
    have b : (λ x : Fin (k + 1) → ℝ => Á (-ε * ∑ j, (x j) ^ 2)) =
        (λ p : ℝ × (Fin k → ℝ) => Á (-ε * p.1 ^ 2) * Á (-ε * ∑ j, (p.2 j) ^ 2)) ∘
        (ŕ (λ _ : Fin (k + 1) => ℝ) 0) := by
      ext x; simp [ĉ, mul_add, Ř, Fin.tail]
    rw [b]
    exact (ϙ (λ _ : Fin (k + 1) => ℝ) 0).integrable_comp_emb
      (ŕ (λ _ : Fin (k + 1) => ℝ) 0).measurableEmbedding |>.mpr a

lemma Ñ6 : ∀ (k : ℕ) {f g h : (Fin k → ℝ) → ℝ} {C ε : ℝ},
    0 < C → 0 < ε →
    Ó f → Ó g → Ó h →
    (∀ x, 0 < f x) → (∀ x, 0 < g x) → (∀ x, 0 < h x) →
    (∀ x, f x ≤ C * Á (-ε * ∑ j, (x j) ^ 2)) →
    (∀ x, g x ≤ C * Á (-ε * ∑ j, (x j) ^ 2)) →
    (∀ x, h x ≤ C * Á (-ε * ∑ j, (x j) ^ 2)) →
    (∀ x y, Ã (f x * g y) ≤ h (λ j => (x j + y j) / 2)) →
    Ã ((∫ x, f x) * (∫ y, g y)) ≤ ∫ z, h z := by
  intro k; induction k with
  | zero =>
    intro f g h C ε _ _ _ _ _ _ _ _ _ _ _ l
    have b : ∀ φ : (Fin 0 → ℝ) → ℝ, ∫ x, φ x = φ ϗ := λ φ => by
      have : φ = λ _ => φ ϗ := funext λ x => ī φ (ᾧ x ϗ)
      rw [this, 𝔪]
      have hv : (É : Ĉ (Fin 0 → ℝ)) Ć = 1 := by
        change ᾶ (λ _ : Fin 0 => (É : Ĉ ℝ)) Ć = 1; rw [𝖔]; simp
      simp [ὺ, hv]
    rw [b f, b g, b h]
    simpa [ᾧ (λ j : Fin 0 => (ϗ j + ϗ j) / 2) ϗ] using l ϗ ϗ
  | succ k ih =>
    intro f g h C ε hC H hf Y Z v q G A w F l
    have n := (Ἡ H k).const_mul C
    have a : ∀ {φ : (Fin (k + 1) → ℝ) → ℝ}, (∀ x, φ x ≤ C * Á (-ε * ∑ j, (x j) ^ 2)) →
        ∀ s x, φ (Ô s x) ≤ C * Á (-ε * ∑ j, (x j) ^ 2) := λ d s x => by
      refine (d _).trans ?_
      simp only [ĉ, ἤ, 𝓁, mul_add, Ř]
      have h1 : Á (-ε * s ^ 2) ≤ 1 := Ζ.mpr (by nlinarith [Í s])
      have h2 := Ý hC (ë (-ε * ∑ j, (x j) ^ 2))
      nlinarith
    have e : ∀ (φ : (Fin (k + 1) → ℝ) → ℝ), Ó φ → (∀ x, 0 < φ x) →
        (∀ x, φ x ≤ C * Á (-ε * ∑ j, (x j) ^ 2)) →
        let Φ : ℝ → ℝ := λ s => ∫ x : Fin k → ℝ, φ (Ô s x)
        Ó Φ ∧ (∀ s, 0 < Φ s) ∧ Ø Φ ∧ (∫ x, φ x = ∫ s, Φ s) := by
      intro φ m i d Φ
      have hφi : Ø φ := ((Ἡ H (k + 1)).const_mul C).mono' m.aestronglyMeasurable
        (ı _ λ x => by rw [ã, à (i x)]; exact d x)
      have c : ∀ s, Ø (λ x : Fin k → ℝ => φ (Ô s x)) := λ s =>
        n.mono' (m.comp (Ö.finCons ù)).aestronglyMeasurable
          (ı _ λ x => by rw [ã, à (i _)]; exact a d s x)
      have u : Ó Φ := 𝔭
        (λ s => (m.comp (Ö.finCons ù)).aestronglyMeasurable)
        (λ s => ı _ λ x => by rw [ã, à (i _)]; exact a d s x)
        n (ı _ λ x => m.comp (continuous_pi λ j => Ų ù (λ _ => Ö) j))
      have r : ∀ s, 0 < Φ s := λ s =>
        𝓊 (m.comp (Ö.finCons ù))
          (c s) (λ x => (i _).le) (i (Ô s 0)).ne'
      have P : ∀ s, Φ s ≤ (∫ x : Fin k → ℝ, C * Á (-ε * ∑ j, (x j) ^ 2)) * Á (-ε * s ^ 2) := λ s => by
        rw [← ℌ]
        refine ἇ (c s) (n.mul_const _) λ x => ?_
        refine (d _).trans ?_
        simp only [ĉ, ἤ, 𝓁, mul_add, Ř]; ring_nf; rfl
      have T : Ø Φ := ((Å H).const_mul _).mono' u.aestronglyMeasurable
        (ı _ λ s => by rw [ã, à (r s)]; exact P s)
      have B : ∫ x, φ x = ∫ s, Φ s := by
        have mp := ϙ (λ _ : Fin (k + 1) => ℝ) 0
        have U := mp.integral_comp (ŕ (λ _ : Fin (k + 1) => ℝ) 0).measurableEmbedding
          (λ p : ℝ × (Fin k → ℝ) => φ (Ô p.1 p.2))
        have o : (λ p : ℝ × (Fin k → ℝ) => φ (Ô p.1 p.2)) ∘
            (ŕ (λ _ : Fin (k + 1) => ℝ) 0) = φ := by
          ext x; simp [Fin.cons_self_tail]
        have D : ∫ x, φ x = ∫ y : ℝ × (Fin k → ℝ), φ (Ô y.1 y.2) := by
          rw [← U]; congr 1; exact o.symm
        rw [D]
        have M : Ø (λ p : ℝ × (Fin k → ℝ) => φ (Ô p.1 p.2)) :=
          (mp.integrable_comp_emb (ŕ (λ _ : Fin (k + 1) => ℝ) 0).measurableEmbedding).mp
            (by rwa [o])
        rw [ω, 𝔬 _ M]
      exact ⟨u, r, T, B⟩
    obtain ⟨K, V, S, R⟩ := e f hf v A
    obtain ⟨X, O, L, I⟩ := e g Y q w
    obtain ⟨_, N, J, W⟩ := e h Z G F
    rw [R, I, W]
    refine Ñ5 K X V O N S L J λ s t => ?_
    refine ih hC H (hf.comp (Ö.finCons ù))
      (Y.comp (Ö.finCons ù))
      (Z.comp (Ö.finCons ù))
      (λ x => v _) (λ x => q _) (λ x => G _)
      (a A s) (a w t) (a F ((s + t) / 2))
      λ x y => by
        have h := l (Ô s x) (Ô t y)
        convert h using 2; ext j; refine Ų ?_ ?_ j <;> simp

lemma Ö3 {m k : ℕ} (a : Fin m → E k) (r : Fin m → ℝ) (y : Fin m → ℝ) :
    É {x : E k | ∀ i : Fin m, |⟪a i, x⟫ + y i| ≤ r i} ≤
    É {x : E k | ∀ i : Fin m, |⟪a i, x⟫| ≤ r i} := by
  let d : Set (E k) := {x : E k | ∀ i : Fin m, |⟪a i, x⟫ + y i| ≤ r i}
  let e : Set (E k) := {x : E k | ∀ i : Fin m, |⟪a i, x⟫| ≤ r i}
  have t : Œ d := by
    have : d = ⋂ i : Fin m, {x : E k | |⟪a i, x⟫ + y i| ≤ r i} := by ext x; simp [d]
    rw [this]; exact Œ.iInter λ i =>
      (ϣ ((Ö.inner ù).add Ö).abs Ö).measurableSet
  have B : Œ e := by
    have : e = ⋂ i : Fin m, {x : E k | |⟪a i, x⟫| ≤ r i} := by ext x; simp [e]
    rw [this]; exact Œ.iInter λ i =>
      (ϣ (Ö.inner ù).abs Ö).measurableSet
  have C : ∀ ε : ℝ, 0 < ε → ∫⁻ x in d, Ë (Á (-ε * ‖x‖ ^ 2)) ≤ É e := by
    intro ε H
    let b : (Fin m → ℝ) → E k → ℝ := λ z x => ∑ i : Fin m, max (0 : ℝ) (|⟪a i, x⟫ + z i| - r i)
    let φ : (Fin m → ℝ) → ℕ → (Fin k → ℝ) → ℝ := λ z M x =>
      Á (-(M : ℝ) * b z (Î 2 x) - ε * ∑ j, (x j) ^ 2)
    have G : ∀ M : ℕ, ∫ x : Fin k → ℝ, φ y M x ≤ ∫ x : Fin k → ℝ, φ 0 M x := λ M => by
      have J : ∫ x : Fin k → ℝ, φ (-y) M x = ∫ x : Fin k → ℝ, φ y M x := by
        rw [← (𝖑 (É : Ĉ (Fin k → ℝ))).integral_comp
          (MeasurableEquiv.neg (Fin k → ℝ)).measurableEmbedding (φ (-y) M)]
        congr 1; ext x; simp only [φ, b, 𝔦, neg_sq]
        congr 2; congr 1; refine Ê rfl λ i _ => ?_
        have : Î 2 (-x) = -(Î 2 x) := rfl
        rw [this, Ä8, show -⟪a i, Î 2 x⟫ + -y i = -(⟪a i, Î 2 x⟫ + y i) by ring, 𝔮]
      have I := Ñ6 k (f := φ y M) (g := φ (-y) M) (h := φ 0 M) 𝓋 H
        (by unfold φ b; fun_prop) (by unfold φ b; fun_prop) (by unfold φ b; fun_prop)
        (λ _ => ë _) (λ _ => ë _) (λ _ => ë _)
        (λ x => by simp only [φ, þ, ů]; nlinarith [Ĝ (s := Ç) λ i _ => ĵ (0 : ℝ) (|⟪a i, Î 2 x⟫ + y i| - r i)])
        (λ x => by simp only [φ, þ, ů]; nlinarith [Ĝ (s := Ç) λ i _ => ĵ (0 : ℝ) (|⟪a i, Î 2 x⟫ + (-y) i| - r i)])
        (λ x => by simp only [φ, þ, ů]; nlinarith [Ĝ (s := Ç) λ i _ => ĵ (0 : ℝ) (|⟪a i, Î 2 x⟫ + (0 : Fin m → ℝ) i| - r i)])
        λ x z => by
          rw [← Ř, Ἐ, ← Ç2, ů]
          have o : Î 2 (λ j => (x j + z j) / 2) = (1 / 2 : ℝ) • (Î 2 x + Î 2 z) := by
            ext j; simp; ring
          have U : b 0 (Î 2 (λ j => (x j + z j) / 2)) ≤ (b y (Î 2 x) + b (-y) (Î 2 z)) / 2 := by
            rw [o]; dsimp only [b]; rw [← ę, Ò.sum_div]
            refine ċ λ i _ => ?_
            simp only [𝔥, 𝔦, Ł, Ē, ύ]
            have V : |(1 / 2 : ℝ) * (⟪a i, Î 2 x⟫ + ⟪a i, Î 2 z⟫)| ≤
                (|⟪a i, Î 2 x⟫ + y i| + |⟪a i, Î 2 z⟫ + -y i|) / 2 := by
              rw [ă, à (by norm_num : (0 : ℝ) < 1 / 2)]
              have := Ä4 (⟪a i, Î 2 x⟫ + y i) (⟪a i, Î 2 z⟫ + -y i)
              rw [show ⟪a i, Î 2 x⟫ + y i + (⟪a i, Î 2 z⟫ + -y i) = ⟪a i, Î 2 x⟫ + ⟪a i, Î 2 z⟫ by ring] at this
              linarith
            have P := ĵ (0 : ℝ) (|⟪a i, Î 2 x⟫ + y i| - r i)
            have h2 := ĵ (0 : ℝ) (|⟪a i, Î 2 z⟫ + -y i| - r i)
            have h3 := ἢ (0 : ℝ) (|⟪a i, Î 2 x⟫ + y i| - r i)
            have h4 := ἢ (0 : ℝ) (|⟪a i, Î 2 z⟫ + -y i| - r i)
            exact 𝓆 (by linarith) (by linarith)
          have W : ∑ j : Fin k, ((x j + z j) / 2) ^ 2 ≤ (∑ j, (x j) ^ 2 + ∑ j, (z j) ^ 2) / 2 := by
            rw [← ę, Ò.sum_div]
            exact ċ λ j _ => by nlinarith [Í (x j - z j)]
          nlinarith [ļ (α := ℝ) M]
      rw [J, Real.sqrt_mul_self (ž λ _ => (ë _).le)] at I
      exact I
    have c : ∀ x : Fin k → ℝ, ‖Î 2 x‖ ^ 2 = ∑ j, (x j) ^ 2 := λ x => by
      rw [ĕ]
    have w := Ἦ (Fin k)
    have K : ∀ M : ℕ, ∫ x in d, Á (-ε * ‖x‖ ^ 2) ≤ ∫ x : Fin k → ℝ, φ y M x := λ M => by
      rw [← Ϲ t, ← w.integral_comp (Ľ 2 (Fin k → ℝ)).measurableEmbedding]
      refine ἇ (((Ἡ H k).mono' (by
        have P : Į (𝓂 d λ x : E k => Á (-ε * ‖x‖ ^ 2)) :=
          (Ó.measurable (by fun_prop)).indicator t
        exact (P.comp (Ľ 2 (Fin k → ℝ)).measurable).aestronglyMeasurable)
        (ı _ λ x => by
          by_cases l : Î 2 x ∈ d
          · simp [Ŋ l, ã, à (ë _), c]
          · simp [ŧ l, (ë _).le])))
        ((Ἡ H k).mono' (by unfold φ b; exact Ó.aestronglyMeasurable (by fun_prop))
          (ı _ λ x => by
            rw [ã, à (ë _)]
            simp only [ů]
            nlinarith [Ĝ (s := Ç) λ i _ => ĵ (0 : ℝ) (|⟪a i, Î 2 x⟫ + y i| - r i)]))
        λ x => by
          by_cases l : Î 2 x ∈ d
          · rw [Ŋ l, c]
            have A : b y (Î 2 x) = 0 := ϥ λ i _ => ὐ (by linarith [l i])
            simp [φ, A]
          · rw [ŧ l]; exact (ë _).le
    have F : ñ (λ M : ℕ => ∫ x : Fin k → ℝ, φ 0 M x) atTop
        (𝓝 (∫ x : Fin k → ℝ, 𝓂 e (λ x : E k => Á (-ε * ‖x‖ ^ 2)) (Î 2 x))) := by
      refine Â5 (λ x => Á (-ε * ∑ j, (x j) ^ 2))
        (λ M => by unfold φ b; exact Ó.aestronglyMeasurable (by fun_prop))
        (Ἡ H k)
        (λ M => ı _ λ x => by
          rw [ã, à (ë _)]
          simp only [ů]
          nlinarith [Ĝ (s := Ç) λ i _ => ĵ (0 : ℝ) (|⟪a i, Î 2 x⟫ + (0 : Fin m → ℝ) i| - r i)])
        (ı _ λ x => by
          by_cases l : Î 2 x ∈ e
          · have A : b 0 (Î 2 x) = 0 := ϥ λ i _ => by
              simp only [𝔥, Ł]; exact ὐ (by linarith [l i])
            simp [φ, A, Ŋ l, c]
          · rw [ŧ l]
            have O : 0 < b 0 (Î 2 x) := by
              simp only [e, ŉ, 𝔂, not_le] at l
              obtain ⟨i₀, Y⟩ := l
              exact ġ (lt_max_of_lt_right (by simp only [𝔥, Ł]; linarith))
                (Ἧ (f := λ i => max (0 : ℝ) (|⟪a i, Î 2 x⟫ + (0 : Fin m → ℝ) i| - r i))
                  (λ i _ => ĵ _ _) (Û i₀))
            have P : ñ (λ M : ℕ => -(M : ℝ) * b 0 (Î 2 x) - ε * ∑ j, (x j) ^ 2) atTop atBot := by
              have v : ñ (λ M : ℕ => -((M : ℝ) * b 0 (Î 2 x))) atTop atBot :=
                Å0.comp ((À6 (R := ℝ)).atTop_mul_const O)
              simpa [Ä7, neg_mul] using v.atBot_add (ἵ (x := -ε * ∑ j, (x j) ^ 2))
            exact Æ5.comp P)
    have L : ∫ x in d, Á (-ε * ‖x‖ ^ 2) ≤ ∫ x in e, Á (-ε * ‖x‖ ^ 2) := by
      have S := 𝔸 F (Ú λ M => (K M).trans (G M))
      rwa [w.integral_comp (Ľ 2 (Fin k → ℝ)).measurableEmbedding, Ϲ B] at S
    have p : ℨ (λ x : E k => Á (-ε * ‖x‖ ^ 2)) d := by
      have q : Ø (λ x : E k => Á (-ε * ‖x‖ ^ 2)) :=
        (w.integrable_comp_emb (Ľ 2 (Fin k → ℝ)).measurableEmbedding).mp
          (by simpa [𝓵, c] using Ἡ H k)
      exact q.integrableOn
    have u : ℨ (λ x : E k => Á (-ε * ‖x‖ ^ 2)) e := by
      have q : Ø (λ x : E k => Á (-ε * ‖x‖ ^ 2)) :=
        (w.integrable_comp_emb (Ľ 2 (Fin k → ℝ)).measurableEmbedding).mp
          (by simpa [𝓵, c] using Ἡ H k)
      exact q.integrableOn
    calc ∫⁻ x in d, Ë (Á (-ε * ‖x‖ ^ 2))
        = Ë (∫ x in d, Á (-ε * ‖x‖ ^ 2)) :=
          (Ε p (ı _ λ x => (ë _).le)).symm
      _ ≤ Ë (∫ x in e, Á (-ε * ‖x‖ ^ 2)) := ŋ L
      _ = ∫⁻ x in e, Ë (Á (-ε * ‖x‖ ^ 2)) :=
          Ε u (ı _ λ x => (ë _).le)
      _ ≤ ∫⁻ _ in e, (1 : ℝ≥0∞) := ι λ x => by
          rw [← ℯ]; exact ŋ (Ζ.mpr (by nlinarith [Í ‖x‖]))
      _ = É e := by simp
  have N : (⨆ n : ℕ, ∫⁻ x in d, Ë (Á (-(1 / ((n : ℝ) + 1)) * ‖x‖ ^ 2))) = É d := by
    rw [← lintegral_iSup (λ n => by fun_prop) (λ m n D x => ŋ (ů.mpr (by
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Ĩ (by positivity) (by exact_mod_cast 𝔠 D 1)
      nlinarith [Í ‖x‖])))]
    have T : (λ x : E k => ⨆ n : ℕ, Ë (Á (-(1 / ((n : ℝ) + 1)) * ‖x‖ ^ 2))) = λ _ => 1 := by
      ext x
      have X : ñ (λ n : ℕ => Ë (Á (-(1 / ((n : ℝ) + 1)) * ‖x‖ ^ 2))) atTop (𝓝 1) := by
        rw [← ℯ, ← ᾓ]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Á0.continuousAt.tendsto.comp ?_)
        have Z : ñ (λ n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (Z.neg).mul_const (‖x‖ ^ 2)
      exact Å1 (tendsto_atTop_iSup λ m n D => ŋ (ů.mpr (by
        have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Ĩ (by positivity) (by exact_mod_cast 𝔠 D 1)
        nlinarith [Í ‖x‖]))) X
    rw [T]; simp
  rw [← N]
  exact iSup_le λ n => C (1 / ((n : ℝ) + 1)) (by positivity)

lemma Í3 {n k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) (hlo : q * k < n) (hhi : n < (q + 1) * k)
    (f : E k →ₗᵢ[ℝ] E n) (K : Ü n k ≤ Þ f)
    (wE : ∀ i : Fin n, 1 / ((q + 1 : ℕ) : ℝ) ≤ ‖Â f i‖ ^ 2 ∧ ‖Â f i‖ ^ 2 ≤ 1 / (q : ℝ))
    (hIH : 2 < k → ∀ N, 2 * (k - 2) ≤ N → ∀ g : E (k - 2) →ₗᵢ[ℝ] E N, sectionVolume g ≤ balancedVolume N (k - 2))
    {T X : Ò (Fin n)} (S : T.Nonempty) (V : X.Nonempty) (xM : ά T X)
    (hm_le : T.card ≤ q) (hl_le : X.card ≤ q)
    {c d : ℝ} {H G : E k} (hu₁ : ‖H‖ = 1) (hu₂ : ‖G‖ = 1)
    (o : ∀ i ∈ T, ‖Â f i‖ ^ 2 = c ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Â f i = (s * Ã c) • H)
    (p : ∀ i ∈ X, ‖Â f i‖ ^ 2 = d ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Â f i = (s * Ã d) • G)
    (hρ_pos : 0 < ⟪H, G⟫) (hρ_lt1 : ⟪H, G⟫ < 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    let ρ : ℝ := ⟪H, G⟫; let u : ℝ := Ã (1 - ρ ^ 2); let g : ℝ := Ã (c * d)
    let R : ℝ := (q : ℝ)⁻¹ * Ã ((((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (2 * q - T.card - X.card))
    É {x : E k | x ∈ f ⁻¹' cube n ∧ 2 * (1 - t) < |2 * Ã c * ⟪H, x⟫ + 2 * Ã d * ⟪G, x⟫|} ≤
      Ë (R * t ^ 2 / (g * u)) * sectionVolume f := by
  intro ρ u g R
  obtain ⟨i₁, hi₁⟩ := S; obtain ⟨i₂, hi₂⟩ := V
  have hL : 0 < c := ġ (by positivity) ((o i₁ hi₁).1 ▸ (wE i₁).1)
  have p1 : 0 < d := ġ (by positivity) ((p i₂ hi₂).1 ▸ (wE i₂).1)
  have vS : 0 < u := ä.mpr (by nlinarith)
  have wQ : 0 < g := ä.mpr (Ý hL p1)
  have wN : 0 < R := by dsimp only [R]; positivity
  obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 2 := ⟨k - 2, by omega⟩
  obtain ⟨U, hUe0, hu₂_U⟩ := 𝖟 hu₁ hu₂ (by nlinarith)
  let f' : E (k'' + 2) →ₗᵢ[ℝ] E n := f.comp U.toLinearIsometry
  let r : Set (E (k'' + 2)) := {x | x ∈ f' ⁻¹' cube n ∧ 2 * (1 - t) < |2 * Ã c * x 0 + 2 * Ã d * (ρ * x 0 + u * x 1)|}
  have I : ∀ x : E (k'' + 2), ⟪H, U x⟫ = x 0 := λ x => by rw [← hUe0, U.inner_map_map]; simp [ϔ]
  have J : ∀ x : E (k'' + 2), ⟪G, U x⟫ = ρ * x 0 + u * x 1 := λ x => by
    rw [hu₂_U, ώ, ö, ö, U.inner_map_map, U.inner_map_map]
    simp [ϔ, ρ, u]
  have P : É {x : E (k'' + 2) | x ∈ f ⁻¹' cube n ∧ 2 * (1 - t) < |2 * Ã c * ⟪H, x⟫ + 2 * Ã d * ⟪G, x⟫|} = É r := by
    have hpre : U ⁻¹' {x : E (k'' + 2) | x ∈ f ⁻¹' cube n ∧ 2 * (1 - t) < |2 * Ã c * ⟪H, x⟫ + 2 * Ã d * ⟪G, x⟫|} = r := by
      ext x; change (f (U x) ∈ cube n ∧ _) ↔ (f (U x) ∈ cube n ∧ _); rw [I, J]
    have hm : Œ {x : E (k'' + 2) | x ∈ f ⁻¹' cube n ∧ 2 * (1 - t) < |2 * Ã c * ⟪H, x⟫ + 2 * Ã d * ⟪G, x⟫|} :=
      (ῐ f).inter (Ϭ Ö (by fun_prop : Ó λ x : E (k'' + 2) => |2 * Ã c * ⟪H, x⟫ + 2 * Ã d * ⟪G, x⟫|)).measurableSet
    rw [← hpre, (ῃ U).measure_preimage hm.nullMeasurableSet]
  rw [P]
  let e : ℝ → ℝ → E k'' → E (k'' + 2) := λ a b w => Î 2 (Ô a (Ô b w.ofLp))
  have B : ∀ a b : ℝ, É {w : E k'' | e a b w ∈ f' ⁻¹' cube n} ≤ Ë (R * Þ f) := λ a b => by
    have hfr := É9 (n := n) (k := k'' + 2) (q := q) (m := T.card) (l := X.card) (by omega) (by omega) hlo hhi hm_le hl_le
    cases k'' with
    | zero =>
      have hv0 : (É : Ĉ (E 0)) Ć = 1 := by
        have h1 : (É : Ĉ (Fin 0 → ℝ)) Ć = 1 := by change ᾶ (λ _ : Fin 0 => (É : Ĉ ℝ)) Ć = 1; rw [𝖔]; simp
        rw [← h1, ← (ἰ (Fin 0)).measure_preimage Œ.univ.nullMeasurableSet]; rfl
      exact ((ŵ (Set.subset_univ _)).trans_eq (by rw [hv0, ℯ])).trans
        (ŋ ((hfr.1 rfl).trans (á K wN.le)))
    | succ k3 =>
      let yW := (T ∪ X)ᶜ; let N := yW.card; let y : Fin N ≃ yW := (yW.equivFinOfCardEq rfl).symm
      have hN_eq : N = n - T.card - X.card := by dsimp only [N, yW]; rw [𝖎, Θ, Ò.card_union_of_disjoint xM]; omega
      let C : E (k3 + 1) →ₗᵢ[ℝ] E (k3 + 1 + 2) := 𝕵
        { toFun := e 0 0
          map_add' := λ _ _ => by ext j; refine Ų ?_ (λ j' => Ų ?_ (λ _ => ?_) j') j <;> simp [e]
          map_smul' := λ _ _ => by ext j; refine Ų ?_ (λ j' => Ų ?_ (λ _ => ?_) j') j <;> simp [e] }
        λ w => by
          change ‖e 0 0 w‖ = ‖w‖
          have : ‖e 0 0 w‖ ^ 2 = ‖w‖ ^ 2 := by rw [ĕ, ĕ, ĉ, ĉ]; simp [e]
          nlinarith [Č (e 0 0 w), Č w]
      have hvan : ∀ i ∈ T ∪ X, ∀ w : E (k3 + 1), f' (C w) i = 0 := λ i hi w => by
        change f (U (C w)) i = 0; rw [← ŗ f i]
        rcases 𝔟.mp hi with h | h
        · obtain ⟨_, s, _, hr⟩ := o i h; rw [hr, ö, I]; simp [C, e]
        · obtain ⟨_, s, _, hr⟩ := p i h; rw [hr, ö, J]; simp [C, e]
      let wX : E (k3 + 1) →ₗᵢ[ℝ] E N := 𝕵
        { toFun := λ w => Î 2 λ j : Fin N => f' (C w) (y j).1
          map_add' := λ _ _ => by ext j; simp
          map_smul' := λ _ _ => by ext j; simp }
        λ w => by
          change ‖(Î 2 λ j : Fin N => f' (C w) (y j).1 : E N)‖ = ‖w‖
          have : ‖(Î 2 λ j : Fin N => f' (C w) (y j).1 : E N)‖ ^ 2 = ‖w‖ ^ 2 := by
            rw [← C.norm_map, ← f'.norm_map, ĕ, ĕ,
              ← 𝒩 (ὤ yW) λ i _ hi => by rw [hvan i (by simp only [yW, Ò.mem_compl, not_not] at hi; exact hi) w, Τ Ν]]
            exact 𝔏 (λ j _ => (y j).1) (λ j _ => (y j).2) (λ _ _ _ _ h => y.injective (ᾕ.ext h))
              (λ i hi => ⟨y.symm ⟨i, hi⟩, Û _, by simp⟩) λ _ _ => rfl
          nlinarith [Č w, Č (Î 2 λ j : Fin N => f' (C w) (y j).1 : E N)]
      have F : {w : E (k3 + 1) | e a b w ∈ f' ⁻¹' cube n} ⊆ {w : E (k3 + 1) | ∀ j : Fin N, |⟪Â wX j, w⟫ + f' (e a b 0) (y j).1| ≤ 1 / 2} := λ w hw j => by
        have hdec : e a b w = e a b 0 + C w := by ext l; refine Ų ?_ (λ l' => Ų ?_ (λ _ => ?_) l') l <;> simp [e, C]
        have h1 : f' (e a b w) (y j).1 = ⟪Â wX j, w⟫ + f' (e a b 0) (y j).1 := by
          rw [hdec, 𝓌, Ω, ŗ wX j w]; change f' (e a b 0) (y j).1 + f' (C w) (y j).1 = f' (C w) (y j).1 + f' (e a b 0) (y j).1; ring
        rw [← h1]; exact hw (y j).1
      have O : sectionVolume wX ≤ balancedVolume N (k3 + 1) := by
        have hN2 : 2 * (k3 + 1) ≤ N := by
          have : q * (k3 + 1 + 2) = q * (k3 + 1) + 2 * q := by ring
          have : 2 * (k3 + 1) ≤ q * (k3 + 1) := ῦ _ hq
          omega
        simpa using hIH (by omega : 2 < k3 + 1 + 2) N (by omega) wX
      have hfr2 : Ü N (k3 + 1) ≤ R * Þ f := by
        have h1 := hfr.2 (by omega : 2 < k3 + 1 + 2); rw [show k3 + 1 + 2 - 2 = k3 + 1 by omega, ← hN_eq] at h1
        exact h1.trans (á K wN.le)
      exact ((ŵ F).trans (Ö3 (Â wX) (λ _ => 1 / 2) λ j => f' (e a b 0) (y j).1)).trans
        ((show É {w : E (k3 + 1) | ∀ j : Fin N, |⟪Â wX j, w⟫| ≤ 1 / 2} = sectionVolume wX by unfold sectionVolume; rw [Ϙ]).trans_le
          (O.trans (by rw [Ũ]; exact ŋ hfr2)))
  let M : ℝ → ℝ → Prop := λ a b => |2 * Ã c * a| ≤ 1 ∧ |2 * Ã d * (ρ * a + u * b)| ≤ 1 ∧ 2 * (1 - t) < |2 * Ã c * a + 2 * Ã d * (ρ * a + u * b)|
  have hSE_P : ∀ a b (w : E k''), e a b w ∈ r → M a b := λ a b w hx => by
    obtain ⟨_, s1, hs1, hr1⟩ := o i₁ hi₁; obtain ⟨_, s2, hs2, hr2⟩ := p i₂ hi₂
    have hf1 : |2 * Ã c * a| ≤ 1 := by
      have hm := hx.1 i₁; change |f (U (e a b w)) i₁| ≤ 1 / 2 at hm
      rw [← ŗ f i₁, hr1, ö, I, ă, ă, show |s1| = 1 by rcases hs1 with rfl | rfl <;> norm_num, þ, ← ă] at hm
      rw [Ę, ă, à ř]; simpa [e] using show 2 * |Ã c * (e a b w 0)| ≤ 1 by linarith
    have hf2 : |2 * Ã d * (ρ * a + u * b)| ≤ 1 := by
      have hm := hx.1 i₂; change |f (U (e a b w)) i₂| ≤ 1 / 2 at hm
      rw [← ŗ f i₂, hr2, ö, J, ă, ă, show |s2| = 1 by rcases hs2 with rfl | rfl <;> norm_num, þ, ← ă] at hm
      rw [Ę, ă, à ř]; simpa [e] using show 2 * |Ã d * (ρ * (e a b w 0) + u * (e a b w 1))| ≤ 1 by linarith
    exact ⟨hf1, hf2, by simpa [e] using hx.2⟩
  have A : Œ r := (ῐ f').inter (Ϭ Ö (((Ö.mul (ἓ (0 : Fin (k'' + 2))).continuous).add
    (Ö.mul ((Ö.mul (ἓ (0 : Fin (k'' + 2))).continuous).add
      (Ö.mul (ἓ (1 : Fin (k'' + 2))).continuous)))).abs)).measurableSet
  have W : É r ≤ Ë (R * Þ f) * ∫⁻ a : ℝ, É {b : ℝ | M a b} := by
    let e1 := ŕ (λ _ : Fin (k'' + 2) => ℝ) 0
    let e2 := ŕ (λ _ : Fin (k'' + 1) => ℝ) 0
    have hS0m : Œ ((Î 2 : (Fin (k'' + 2) → ℝ) → E (k'' + 2)) ⁻¹' r) := A.preimage (ό 2 _).measurable
    rw [← (Ἦ (Fin (k'' + 2))).measure_preimage A.nullMeasurableSet,
      ← (ϙ (λ _ : Fin (k'' + 2) => ℝ) 0).symm.measure_preimage hS0m.nullMeasurableSet,
      ω, Ô1 (e1.symm.measurable hS0m),
      ← ℜ _ _ ϋ]
    refine ι λ a => ?_
    let S1 : Set (Fin (k'' + 1) → ℝ) := {v | Î 2 (Ô a v) ∈ r}
    have hS1m : Œ S1 := A.preimage ((ό 2 _).measurable.comp (Á2 ῆ ℊ))
    rw [show Prod.mk a ⁻¹' (e1.symm ⁻¹' ((Î 2) ⁻¹' r)) = S1 by ext v; simp only [Ϻ, ŉ, S1, e1, Ň],
      ← (ϙ (λ _ : Fin (k'' + 1) => ℝ) 0).symm.measure_preimage hS1m.nullMeasurableSet,
      ω, Ô1 (e2.symm.measurable hS1m)]
    have hPm : Œ {b : ℝ | M a b} :=
      (ϣ (Ö : Ó λ _ : ℝ => |2 * Ã c * a|) Ö).measurableSet.inter
        ((ϣ (by fun_prop : Ó λ b : ℝ => |2 * Ã d * (ρ * a + u * b)|) Ö).measurableSet.inter
          (Ϭ Ö (by fun_prop : Ó λ b : ℝ => |2 * Ã c * a + 2 * Ã d * (ρ * a + u * b)|)).measurableSet)
    rw [← lintegral_indicator_const hPm]
    refine ι λ b => ?_
    by_cases hP : b ∈ {b : ℝ | M a b}
    · rw [Ŋ hP]
      have F : Prod.mk b ⁻¹' (e2.symm ⁻¹' S1) ⊆ (Î 2 : (Fin k'' → ℝ) → E k'') ⁻¹' {w : E k'' | e a b w ∈ f' ⁻¹' cube n} := λ w hw =>
        (show e a b (Î 2 w) ∈ r by simpa only [Ϻ, ŉ, S1, e2, Ň, e, 𝓙] using hw).1
      exact ((ŵ F).trans_eq ((Ἦ (Fin k'')).measure_preimage
        ((ὀ n).preimage (f'.continuous.comp ((ό 2 _).comp (ℴ Ö (ℴ Ö (𝕿 2 _)))))).measurableSet.nullMeasurableSet)).trans (B a b)
    · rw [ŧ hP, show Prod.mk b ⁻¹' (e2.symm ⁻¹' S1) = ∅ by
        ext w; simp only [Ϻ, 𝕳, iff_false]; intro hw
        exact hP (hSE_P a b (Î 2 w) (by simpa only [ŉ, S1, e2, Ň, e, 𝓙] using hw)), ᾗ]
  let D := 2 * Ã c; let a1 := 2 * Ã d * u
  have ha0 : 0 < D := by dsimp only [D]; positivity
  have Z : 0 < a1 := by dsimp only [a1]; positivity
  let Fz : ℝ → ℝ≥0∞ := (ï (-1 : ℝ) 1).indicator λ z => Ë (Ń t z)
  have Y : ∀ a, É {b : ℝ | M a b} = Ë a1⁻¹ * Fz (D * a) := λ a => by
    by_cases L : D * a ∈ ï (-1 : ℝ) 1
    · rw [show {b : ℝ | M a b} = (a1 * ·) ⁻¹' ((· + 2 * Ã d * ρ * a) ⁻¹' {z₂ : ℝ | |z₂| ≤ 1 ∧ 2 * (1 - t) < |D * a + z₂|}) by
          ext b; simp only [ŉ, Ϻ, M, D, a1]
          rw [show 2 * Ã d * (ρ * a + u * b) = 2 * Ã d * u * b + 2 * Ã d * ρ * a by ring]
          exact ⟨λ h => h.2, λ h => ⟨Ħ.mpr L, h⟩⟩,
        Real.volume_preimage_mul_left Z.ne', à (ď.mpr Z), measure_preimage_add_right É, Ð4 ht0 ht1 L]
      dsimp only [Fz]; rw [Ŋ L]
    · rw [show {b : ℝ | M a b} = ∅ by ext b; simp only [ŉ, 𝕳, iff_false, M]; exact λ h => L (Ħ.mp h.1),
        ᾗ]; dsimp only [Fz]; rw [ŧ L, Ď]
  have h2d : ∫⁻ a : ℝ, É {b : ℝ | M a b} = Ë (t ^ 2 / (g * u)) := by
    simp_rw [Y]; rw [ℜ _ _ ϋ]
    have hsc : ∫⁻ a : ℝ, Fz (D * a) = Ë D⁻¹ * Ë (4 * t ^ 2) := by
      have hmap : Ĉ.map (D * ·) É = Ë D⁻¹ • É := by simpa [à (ď.mpr ha0)] using Real.map_volume_mul_left ha0.ne'
      rw [← lintegral_map ((Ï0 t).ennreal_ofReal.indicator Ἑ) (measurable_const_mul D), hmap, lintegral_smul_measure, ó]
      rw [lintegral_indicator Ἑ, Ì7 ht0 ht1]
    rw [hsc, ← Ę, ← ň (ď.mpr Z).le, ← ň (Ð (ď.mpr Z).le (ď.mpr ha0).le)]
    congr 1; dsimp only [D, a1]
    have hsc' := (ä.mpr hL).ne'; have hsd' := (ä.mpr p1).ne'
    field_simp [hsc', hsd', vS.ne', wQ.ne']; dsimp only [g]; rw [ź hL.le d]; ring
  exact W.trans_eq (by rw [h2d, ← ū f, ← ň (Ð wN.le (ϻ f).le), ← ň (Ο (Ð wN.le (Í t)) (Ð wQ.le vS.le))]; congr 1; ring)
set_option maxHeartbeats 600000 in
lemma Ê0 {n k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) (hlo : q * k < n) (hhi : n < (q + 1) * k)
    (f : E k →ₗᵢ[ℝ] E n) (wW : ∀ g : E k →ₗᵢ[ℝ] E n, sectionVolume g ≤ sectionVolume f) (hV_ge : Ü n k ≤ Þ f)
    (wE : ∀ i : Fin n, 1 / ((q + 1 : ℕ) : ℝ) ≤ ‖Â f i‖ ^ 2 ∧ ‖Â f i‖ ^ 2 ≤ 1 / (q : ℝ))
    (hIH : 2 < k → ∀ N, 2 * (k - 2) ≤ N → ∀ g : E (k - 2) →ₗᵢ[ℝ] E N, sectionVolume g ≤ balancedVolume N (k - 2))
    {C₁ C₂ : Ò (Fin n)} (hC₁_ne : C₁.Nonempty) (hC₂_ne : C₂.Nonempty) (xM : ά C₁ C₂)
    (hm_le : C₁.card ≤ q) (hl_le : C₂.card ≤ q)
    {c d : ℝ} {W V : E k} (hu₁ : ‖W‖ = 1) (hu₂ : ‖V‖ = 1)
    (a : ∀ i ∈ C₁, ‖Â f i‖ ^ 2 = c ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Â f i = (s * Ã c) • W)
    (b : ∀ i ∈ C₂, ‖Â f i‖ ^ 2 = d ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Â f i = (s * Ã d) • V)
    (A : 0 < ⟪W, V⟫) (hρ_lt1 : ⟪W, V⟫ < 1) :
    let ρ : ℝ := ⟪W, V⟫; let u : ℝ := Ã (1 - ρ ^ 2); let g : ℝ := Ã (c * d)
    let h : ℝ := (c + d) / 2; let L : ℝ := h + g * ρ - g ^ 2 * u ^ 2
    let R : ℝ := (q : ℝ)⁻¹ * Ã ((((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (2 * q - C₁.card - C₂.card))
    L ^ 2 / (2 * R * (1 - L * g * u / (2 * R)) ^ 2) ≤ (1 - ρ) / u + c * d * u ^ 3 / 8 := by
  intro ρ u g h L R
  obtain ⟨e, B⟩ := hC₁_ne; obtain ⟨o, C⟩ := hC₂_ne
  have P : e ≠ o := λ heq => 𝒹.mp xM B (heq ▸ C)
  have y1 : c ≤ 1 / (q : ℝ) := (a e B).1 ▸ (wE e).2
  have hd_hi : d ≤ 1 / (q : ℝ) := (b o C).1 ▸ (wE o).2
  have hQ : (0 : ℝ) < (q : ℕ) := ø.mpr (by omega)
  have hL : 0 < c := ġ (by positivity) ((a e B).1 ▸ (wE e).1)
  have p1 : 0 < d := ġ (by positivity) ((b o C).1 ▸ (wE o).1)
  have hc2 : c ≤ 1 / 2 := y1.trans (Ĩ (by norm_num) (by exact_mod_cast hq))
  have hd2 : d ≤ 1 / 2 := hd_hi.trans (Ĩ (by norm_num) (by exact_mod_cast hq))
  have vS : 0 < u := ä.mpr (by nlinarith)
  have zE : u ^ 2 = 1 - ρ ^ 2 := ò (by nlinarith)
  have hu1 : u ≤ 1 := Æ3.mpr (by nlinarith [Í ρ])
  have Y : 0 < g := ä.mpr (Ý hL p1)
  have r : g ^ 2 = c * d := ò (Ý hL p1).le
  have hgq : g ≤ 1 / (q : ℝ) := by nlinarith [ᾃ.mpr hQ, show g ^ 2 ≤ (1 / (q : ℝ)) ^ 2 by rw [r]; nlinarith]
  have hRq : 1 / (q : ℝ) ≤ R := by
    dsimp only [R]; rw [Γ]
    have h1 : (1 : ℝ) ≤ Ã ((((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (2 * q - C₁.card - C₂.card)) := by
      rw [← ᾦ]; exact 𝓘 (𝔩 ((Ᾱ hQ).mpr (by push_cast; linarith)))
    nlinarith [ď.mpr hQ]
  have wN : 0 < R := ġ (ᾃ.mpr hQ) hRq
  have hgh : g ≤ h := by nlinarith [show 0 < h by dsimp only [h]; linarith, show g ^ 2 ≤ h ^ 2 by rw [r]; dsimp only [h]; nlinarith [Í (c - d)]]
  have hL0 : 0 < L := by dsimp only [L, h]; nlinarith [r, zE, Í ρ, Ý Y A]
  have hL1 : L ≤ 1 := by dsimp only [L, h]; nlinarith [Í (g * u)]
  let t := L * g * u / (2 * R)
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have ht1 : t ≤ 1 / 2 := by
    dsimp only [t]; rw [Α (by positivity) ř]
    have := Ă (Ă hL1 (hgq.trans hRq) Y.le Ź) hu1 vS.le (Ð Ź wN.le)
    linarith
  obtain ⟨_, s1, hs1, hr1⟩ := a e B; obtain ⟨_, s2, hs2, hr2⟩ := b o C
  have hs1' : s1 ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hs2' : s2 ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  let v : E k := Ã c • W; let w : E k := Ã d • V
  have hv_r : Â f e = s1 • v := by rw [hr1, Ķ]
  have hw_r : Â f o = s2 • w := by rw [hr2, Ķ]
  have hv2 : ‖v‖ ^ 2 = c := by dsimp only [v]; rw [ţ, ô, ã, ü, ò hL.le, hu₁]; ring
  have hw2 : ‖w‖ ^ 2 = d := by dsimp only [w]; rw [ţ, ô, ã, ü, ò p1.le, hu₂]; ring
  have hvw : ⟪v, w⟫ = g * ρ := by dsimp only [v, w, ρ]; rw [ö, Ē, ← Ę, ← ź hL.le d]
  let J : E k := (Ã 2)⁻¹ • (v + w); let F : E k := (Ã 2)⁻¹ • (v - w)
  have G : (Ã 2)⁻¹ ^ 2 = 1 / 2 := by rw [𝔹, ò (by norm_num), Γ]
  have O : (Ã 2)⁻¹ * (Ã 2)⁻¹ = 1 / 2 := by rw [← sq, G]
  have hpp : ‖J‖ ^ 2 = h + g * ρ := by dsimp only [J, h]; rw [ţ, ô, ã, ü, G, ℓ, hv2, hw2, hvw]; ring
  have hpm : ‖F‖ ^ 2 = h - g * ρ := by dsimp only [F, h]; rw [ţ, ô, ã, ü, G, Ἱ, hv2, hw2, hvw]; ring
  have hpmpp : ⟪F, J⟫ = (c - d) / 2 := by
    dsimp only [F, J]; rw [ö, Ē, ᾥ, ύ, ύ, Ĺ, Ĺ, Ċ w v, hv2, hw2]
    linear_combination (c - d) * O
  let α := (1 - t)⁻¹ ^ 2 - 1
  have hα0 : 0 < α := by have h1 : 1 < (1 - t)⁻¹ := one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩; dsimp only [α]; nlinarith
  let p : Fin n → E k := λ i => if i = e ∨ i = o then (2 * (1 - t))⁻¹ • (v + w) else Â f i
  let M : Ù (Fin k) (Fin k) ℝ := 1 + (-1 : ℝ) • ß F + α • ß J
  have hM_eq : ∀ m l, M m l = ∑ i : Fin n, p i m * p i l := λ m l => by
    have hfull : (1 : Ù (Fin k) (Fin k) ℝ) m l = ∑ i : Fin n, Â f i m * Â f i l := by rw [← Ἤ f]; simp [ß, ϊ]
    have hi2e : o ∈ Ç.erase e := Η.mpr ⟨P.symm, Û _⟩
    have hsum : ∑ i : Fin n, p i m * p i l = (∑ i : Fin n, Â f i m * Â f i l) - (Â f e m * Â f e l + Â f o m * Â f o l) + (p e m * p e l + p o m * p o l) := by
      have hA := ϱ Ç (λ i => p i m * p i l) (Û e)
      have hA2 := ϱ (Ç.erase e) (λ i => p i m * p i l) hi2e
      have hB := ϱ Ç (λ i => Â f i m * Â f i l) (Û e)
      have hB2 := ϱ (Ç.erase e) (λ i => Â f i m * Â f i l) hi2e
      have hr : ∑ i ∈ (Ç.erase e).erase o, p i m * p i l = ∑ i ∈ (Ç.erase e).erase o, Â f i m * Â f i l :=
        Ê rfl λ i hi => by
          have h2 := (Η.mp hi).1; have h1 := (Η.mp (Η.mp hi).2).1
          simp [p, h1, h2]
      linarith
    rw [hsum, ← hfull, show Â f e m * Â f e l = v m * v l by rw [hv_r]; simp only [υ, ó]; linear_combination (v m * v l) * hs1',
      show Â f o m * Â f o l = w m * w l by rw [hw_r]; simp only [υ, ó]; linear_combination (w m * w l) * hs2',
      show p e m * p e l = (2 * (1 - t))⁻¹ ^ 2 * ((v m + w m) * (v l + w l)) by simp only [p, true_or, ↓ė, υ, Ω, ó]; ring,
      show p o m * p o l = (2 * (1 - t))⁻¹ ^ 2 * ((v m + w m) * (v l + w l)) by simp only [p, or_true, ↓ė, υ, Ω, ó]; ring]
    simp only [M, Ἶ, Ι, ó, ß, Ŏ, F, J, υ, Ω, PiLp.sub_apply, α]
    have h2t : (2 * (1 - t))⁻¹ ^ 2 = (1 - t)⁻¹ ^ 2 / 4 := by field_simp [(by linarith : 1 - t ≠ 0)]; ring
    have hm2 : ∀ x y : ℝ, (Ã 2)⁻¹ * x * ((Ã 2)⁻¹ * y) = (1 / 2) * (x * y) := λ x y => by linear_combination (x * y) * O
    rw [h2t, hm2, hm2]; ring
  have S : M.PosDef := Έ.mpr ⟨by ext m l; simp [M, Ò0, ß, ℐ, eq_comm]; ring, λ x hx => by
    let D : E k := Î 2 x
    have hxE : D ≠ 0 := λ h0 => hx (by ext j; exact ī (λ z : E k => z j) h0)
    have hq' : star x ⬝ᵥ (M *ᵥ x) = ‖D‖ ^ 2 - ⟪F, D⟫ ^ 2 + α * ⟪J, D⟫ ^ 2 := by
      dsimp only [M]; simp only [𝓥, ᾁ, 𝓡, 𝓹, 𝓴, ó, 𝔶]
      rw [show star x ⬝ᵥ x = ‖D‖ ^ 2 by rw [ĕ]; simp [ť, sq, D],
        show star x ⬝ᵥ (ß F *ᵥ x) = ⟪F, D⟫ ^ 2 by simpa [D] using Ἅ F D,
        show star x ⬝ᵥ (ß J *ᵥ x) = ⟪J, D⟫ ^ 2 by simpa [D] using Ἅ J D]; ring
    rw [hq']
    have hcs : ⟪F, D⟫ ^ 2 ≤ ‖F‖ ^ 2 * ‖D‖ ^ 2 := by have := Ὣ (ê _) (ϯ F D); simpa only [← sq, ü, ô] using this
    nlinarith only [hcs, show ‖F‖ ^ 2 < 1 by rw [hpm]; dsimp only [h]; linarith [Ý Y A], Ŀ (Ĕ.mpr hxE), Ð hα0.le (Í ⟪J, D⟫)]⟩
  have Z : M.det = 1 - h + g * ρ + L * α := by
    dsimp only [M]; rw [𝕡 (-1 : ℝ) α F J, hpm, hpp, hpmpp]
    have hLid : (1 - h + g * ρ) * (h + g * ρ) + ((c - d) / 2) ^ 2 = L := by dsimp only [L, h]; rw [zE]; linear_combination r
    linear_combination α * hLid
  obtain ⟨g_new, _, hg_vol⟩ := ⅈ p M hM_eq S
  let xD : Set (E k) := {x | x ∈ f ⁻¹' cube n ∧ |2 * Ã c * ⟪W, x⟫ + 2 * Ã d * ⟪V, x⟫| ≤ 2 * (1 - t)}
  have H : xD ⊆ {x : E k | ∀ i : Fin n, |⟪p i, x⟫| ≤ 1 / 2} := λ x hx i => by
    dsimp only [p]; split_ifs
    · rw [ö, ă, à (ď.mpr (by linarith : 0 < 2 * (1 - t))), Ῥ (by linarith : 0 < 2 * (1 - t)),
        show ⟪v + w, x⟫ = (2 * Ã c * ⟪W, x⟫ + 2 * Ã d * ⟪V, x⟫) / 2 by dsimp only [v, w]; rw [ώ, ö, ö]; ring,
        𝔁, à (by norm_num : (0 : ℝ) < 2)]; linarith [hx.2]
    · exact (Ϙ f ▸ hx.1) i
  have I : (1 - R * t ^ 2 / (g * u)) * Þ f ≤ (É xD).toReal := by
    have hcov : f ⁻¹' cube n ⊆ xD ∪ {x | x ∈ f ⁻¹' cube n ∧ 2 * (1 - t) < |2 * Ã c * ⟪W, x⟫ + 2 * Ã d * ⟪V, x⟫|} := λ x hx =>
      if hle : |2 * Ã c * ⟪W, x⟫ + 2 * Ã d * ⟪V, x⟫| ≤ 2 * (1 - t) then Ž ⟨hx, hle⟩ else ϐ ⟨hx, 𝖁 hle⟩
    have hcut := Í3 hk hq hlo hhi f hV_ge wE hIH ⟨e, B⟩ ⟨o, C⟩ xM hm_le hl_le hu₁ hu₂ a b A hρ_lt1 ht0 ht1
    have U : É xD ≠ ⊤ := 𝔽 (π (ŵ λ _ hx => hx.1) (ἔ f))
    have T : Ë (R * t ^ 2 / (g * u)) * sectionVolume f ≠ ⊤ := ENNReal.mul_ne_top ϋ (ἔ f).ne
    have yA := ἷ (ENNReal.add_ne_top.mpr ⟨U, T⟩) (((ŵ hcov).trans (Å8 _ _)).trans (𝕰 ĩ hcut))
    rw [ENNReal.toReal_add U T, Ὸ, ş (by positivity)] at yA
    change Þ f ≤ (É xD).toReal + R * t ^ 2 / (g * u) * Þ f at yA; linarith only [yA]
  have hLt : R * t ^ 2 / (g * u) = L * t / 2 := by dsimp only [t]; field_simp [Y.ne', vS.ne', wN.ne']
  have hLt2 : L * t ≤ 1 / 2 := by nlinarith only [hL1, ht1, ht0]
  have h54 : M.det * (1 - L * t / 2) ^ 2 ≤ 1 := by
    have zF : Ë (Ã M.det) * É xD ≤ sectionVolume f :=
      ((á (ŵ H) bot_le).trans_eq hg_vol.symm).trans (wW g_new)
    have yA := ἷ (ἔ f).ne zF
    rw [Ὸ, ş (Ą _)] at yA; change Ã M.det * (É xD).toReal ≤ Þ f at yA
    have h2 : Ã M.det * (1 - R * t ^ 2 / (g * u)) ≤ 1 := le_of_mul_le_mul_right (by linarith [(á I (Ą _)).trans yA]) (ϻ f)
    have X := Ὣ (Ð (Ą _) (by rw [hLt]; linarith)) h2
    simp only [← sq, ô, ò S.det_pos.le, İ] at X; rwa [hLt] at X
  have hpen : (1 - L * t / 2)⁻¹ ^ 2 - 1 ≤ L * t / (1 - t) := by
    have hinv : (1 - L * t / 2)⁻¹ ^ 2 ≤ (1 - L * t)⁻¹ := by rw [𝔹]; exact 𝔱 (by linarith) (by nlinarith only [Í (L * t)])
    have zP : (1 - L * t)⁻¹ - 1 = L * t / (1 - L * t) := by field_simp [(by linarith : 1 - L * t ≠ 0)]; ring
    have xH := ἐ (Ý hL0 ht0).le (by linarith : 0 < 1 - t) (by nlinarith only [hL1, ht0] : 1 - t ≤ 1 - L * t)
    linarith
  have hloss : L * t / (1 - t) ^ 2 ≤ h - g * ρ := by
    have h1 : M.det ≤ (1 - L * t / 2)⁻¹ ^ 2 := by rw [𝔹, ← Γ, ἆ (Ŀ (by linarith))]; exact h54
    rw [Z] at h1
    have hid : L * α - L * t / (1 - t) = L * t / (1 - t) ^ 2 := by dsimp only [α]; field_simp [(by linarith : 1 - t ≠ 0)]; ring
    linarith
  have K : |c - d| ≤ g ^ 2 * u ^ 2 := by
    have h1 := ϴ f wW e o P (by rw [(a e B).1]; linarith)
    have h2 := ϴ f wW o e P.symm (by rw [(b o C).1]; linarith)
    have hip : ⟪Â f e, Â f o⟫ ^ 2 = g ^ 2 * ρ ^ 2 := by rw [hv_r, hw_r, ö, Ē, hvw, ô, ô, hs1', hs2', þ, þ, ô]
    rw [(a e B).1, (b o C).1, hip] at h1
    rw [(a e B).1, (b o C).1, Ċ, hip] at h2
    rw [Ħ]; constructor <;> nlinarith only [h1, h2, r, zE]
  have hmg : h - g ≤ g ^ 3 * u ^ 4 / 8 := by
    have X : (c - d) ^ 2 ≤ (g ^ 2 * u ^ 2) ^ 2 := by simpa only [← sq, ü] using Ὣ (ê _) K
    have h8g : 8 * g * (h - g) ≤ (g ^ 2 * u ^ 2) ^ 2 := by nlinarith only [show 4 * (h + g) * (h - g) = (c - d) ^ 2 by dsimp only [h]; linear_combination -4 * r, X, hgh]
    have xK := ϰ h8g (by positivity : (0 : ℝ) ≤ 8 * g)
    rw [show 8 * g * (h - g) / (8 * g) = h - g by field_simp [Y.ne'], show (g ^ 2 * u ^ 2) ^ 2 / (8 * g) = g ^ 3 * u ^ 4 / 8 by field_simp [Y.ne']] at xK; exact xK
  have xK := ϰ (show L * t / (1 - t) ^ 2 ≤ g * (1 - ρ) + g ^ 3 * u ^ 4 / 8 by linarith) (Ý Y vS).le
  rw [show L * t / (1 - t) ^ 2 / (g * u) = L ^ 2 / (2 * R * (1 - L * g * u / (2 * R)) ^ 2) by dsimp only [t]; field_simp [Y.ne', vS.ne', wN.ne', (by linarith : 1 - L * g * u / (2 * R) ≠ 0)],
    show (g * (1 - ρ) + g ^ 3 * u ^ 4 / 8) / (g * u) = (1 - ρ) / u + c * d * u ^ 3 / 8 by rw [show g ^ 3 = g * g ^ 2 by ring, r]; field_simp [Y.ne', vS.ne']] at xK
  exact xK
def Ω (q:ℕ) (z:ℝ):ℝ :=
 let a:ℝ:=1/((q+1:ℕ):ℝ)
 (a/2)*(1+(a+z)/3+(a^2+a*z+z^2)/6 +
  (a^3+a^2*z+a*z^2+z^3)/(10*(1-a)))
lemma Ô5 {q : ℕ} (r : 1 ≤ q) {c : ℝ}
    (C : 1 / ((q + 1 : ℕ) : ℝ) ≤ c) (D : c ≤ 1 / (q : ℝ)) :
    ĭ q c ≤ (1 - (q : ℝ) * c) * (((q + 1 : ℕ) : ℝ) * c - 1) * Ω q (1 - (q : ℝ) * c) := by
  have e : (0 : ℝ) < q := ø.mpr r
  have k : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  set a : ℝ := 1 / ((q + 1 : ℕ) : ℝ)
  set b : ℝ := 1 / (q : ℝ)
  have l : 0 < a := by positivity
  have w : 1 - a = (q : ℝ) / ((q + 1 : ℕ) : ℝ) := by dsimp only [a]; push_cast; field_simp [k.ne']; ring
  have f : 0 < 1 - a := by rw [w]; positivity
  let P : ℝ → ℝ := λ x =>
    let z := 1 - (q : ℝ) * x
    (1 / (q : ℝ)) * ((a * z - z ^ 2) / 2 + (a ^ 2 * z - z ^ 3) / 6 +
      (a ^ 3 * z - z ^ 4) / 12 + (a ^ 4 * z - z ^ 5) / (20 * (1 - a)))
  have i : ∀ x, P x = (1 - (q : ℝ) * x) * (((q + 1 : ℕ) : ℝ) * x - 1) * Ω q (1 - (q : ℝ) * x) := λ x => by
    dsimp only [P, Ω, a]; push_cast; field_simp [e.ne', (by linarith : (q : ℝ) + 1 ≠ 0)]; ring
  rw [← i c]
  let g : ℝ → ℝ := λ x => P x - ĭ q x
  let G : ℝ → ℝ := λ x =>
    -((a - 2 * (1 - (q : ℝ) * x)) / 2 + (a ^ 2 - 3 * (1 - (q : ℝ) * x) ^ 2) / 6 +
      (a ^ 3 - 4 * (1 - (q : ℝ) * x) ^ 3) / 12 + (a ^ 4 - 5 * (1 - (q : ℝ) * x) ^ 4) / (20 * (1 - a))) -
    (-Æ ((q : ℝ) * x) - 1 + (q : ℝ) * Æ (1 + 1 / (q : ℝ)))
  have h : ∀ x, Õ (λ t : ℝ => 1 - (q : ℝ) * t) (-(q : ℝ)) x := λ x =>
    ((ě x (1 : ℝ)).sub ((ÿ x).const_mul (q : ℝ))).congr_deriv (by ring)
  have B : ∀ x ∈ ï a b, Õ g (G x) x := λ x m => by
    have I : Õ P (-((a - 2 * (1 - (q : ℝ) * x)) / 2 + (a ^ 2 - 3 * (1 - (q : ℝ) * x) ^ 2) / 6 +
        (a ^ 3 - 4 * (1 - (q : ℝ) * x) ^ 3) / 12 + (a ^ 4 - 5 * (1 - (q : ℝ) * x) ^ 4) / (20 * (1 - a)))) x := by
      have d := (((((((h x).const_mul a).sub ((h x).pow 2)).div_const 2).add
        ((((h x).const_mul (a ^ 2)).sub ((h x).pow 3)).div_const 6)).add
        ((((h x).const_mul (a ^ 3)).sub ((h x).pow 4)).div_const 12)).add
        ((((h x).const_mul (a ^ 4)).sub ((h x).pow 5)).div_const (20 * (1 - a)))).const_mul (1 / (q : ℝ))
      exact d.congr_deriv (by field_simp [e.ne', f.ne']; ring)
    exact I.sub (𝒵 e (l.trans_le m.1))
  have o : ∀ x ∈ ï a b, Õ G
      (1 / x - (q : ℝ) * (1 + (1 - (q : ℝ) * x) + (1 - (q : ℝ) * x) ^ 2 + (1 - (q : ℝ) * x) ^ 3 / (1 - a))) x := λ x m => by
    have j : 0 < x := l.trans_le m.1
    have K := ((((((ě x a).sub ((h x).const_mul 2)).div_const 2).add
      (((ě x (a ^ 2)).sub (((h x).pow 2).const_mul 3)).div_const 6)).add
      (((ě x (a ^ 3)).sub (((h x).pow 3).const_mul 4)).div_const 12)).add
      (((ě x (a ^ 4)).sub (((h x).pow 4).const_mul 5)).div_const (20 * (1 - a)))).neg
    have Í := (((((ÿ x).const_mul (q : ℝ)).log (Ý e j).ne').neg.sub_const 1).add_const
      ((q : ℝ) * Æ (1 + 1 / (q : ℝ))))
    exact (K.sub Í).congr_deriv (by field_simp [e.ne', j.ne', f.ne']; ring)
  have u : 0 ≤ g a := by
    have s := Ὂ r (ĩ : a ≤ a) (Ĩ e (by push_cast; linarith))
    have p : ((q + 1 : ℕ) : ℝ) * a - 1 = 0 := by dsimp only [a]; rw [ħ k.ne', Ż]
    dsimp only [g]; rw [i a, p]; rw [p] at s; linarith
  have A : 0 ≤ g b := by
    have s := Ὂ r (Ĩ e (by push_cast; linarith)) (ĩ : b ≤ b)
    have n : 1 - (q : ℝ) * b = 0 := by dsimp only [b]; rw [ħ e.ne', Ż]
    dsimp only [g]; rw [i b, n]; rw [n] at s; linarith
  have F := 𝓚 B u A (𝓓 o λ x m => by
    have j : 0 < x := l.trans m.1
    set z : ℝ := 1 - (q : ℝ) * x
    have v : 0 ≤ z := by
      have := á m.2.le e.le; dsimp only [b] at this; rw [ħ e.ne'] at this; linarith
    have H : z ≤ a := by
      have := á m.1.le e.le
      have J : 1 - (q : ℝ) * a = a := by dsimp only [a]; push_cast; field_simp [k.ne']; ring
      linarith
    have y : 1 / x - (q : ℝ) * (1 + z + z ^ 2 + z ^ 3 / (1 - a)) = (q : ℝ) * z ^ 3 * (1 / (1 - z) - 1 / (1 - a)) := by
      have : 1 - z = (q : ℝ) * x := by dsimp only [z]; ring
      rw [this]; field_simp [e.ne', j.ne', f.ne']; ring
    rw [y]
    exact 𝒳 (Ð e.le (ℹ v 3))
      (ᾢ.mpr (Ĩ f (by linarith)))) c ⟨C, D⟩
  dsimp only [g] at F; linarith
end

structure À where
  n : Int
  d : Nat

def À.ofN (k : Nat) : À := ⟨(k : Int), 1⟩
def À.add (a b : À) : À := ⟨a.n * (b.d : Int) + b.n * (a.d : Int), a.d * b.d⟩
def À.sub (a b : À) : À := ⟨a.n * (b.d : Int) - b.n * (a.d : Int), a.d * b.d⟩
def À.mul (a b : À) : À := ⟨a.n * b.n, a.d * b.d⟩
def À.div (a b : À) : À :=
  if b.n < 0 then ⟨-a.n * (b.d : Int), a.d * b.n.natAbs⟩
  else ⟨a.n * (b.d : Int), a.d * b.n.natAbs⟩
def À.sq (a : À) : À := À.mul a a
def À.lt (a b : À) : Bool := decide (a.n * (b.d : Int) < b.n * (a.d : Int))
def À.le (a b : À) : Bool := decide (a.n * (b.d : Int) ≤ b.n * (a.d : Int))
def À.mn (a b : À) : À := if À.le a b then a else b
def À.mx (a b : À) : À := if À.le a b then b else a
def À.pw (a : À) : Nat → À
  | 0 => ⟨1, 1⟩
  | k + 1 => À.mul a (À.pw a k)

def ἄ : À := ⟨2453, 10000⟩
def ᾷ : Nat → À
  | 2 => ⟨485, 396⟩
  | 3 => ⟨265, 229⟩
  | _ => ⟨161, 144⟩

def Ἆ (q : Nat) (z : À) : À :=
  let a : À := ⟨1, q + 1⟩
  let b := À.sq a
  let c := À.sq z
  À.mul (À.div a ⟨2, 1⟩) (À.add (À.add ⟨1, 1⟩ (À.div (À.add a z) ⟨3, 1⟩))
    (À.add (À.div (À.add (À.add b (À.mul a z)) c) ⟨6, 1⟩)
      (À.div (À.add (À.add (À.mul b a) (À.mul b z)) (À.add (À.mul a c) (À.mul c z)))
        (À.mul ⟨10, 1⟩ (À.sub ⟨1, 1⟩ a)))))

def ὠ (q : Nat) (c d : À) : À :=
  let b : À := ⟨(2 * q + 1 : Nat), 2 * q * (q + 1)⟩
  let a := if À.lt b c then c else if À.lt d b then d else b
  À.mul (À.sub ⟨1, 1⟩ (À.mul (À.ofN q) a)) (À.sub (À.mul (À.ofN (q + 1)) a) ⟨1, 1⟩)

def ų (q j : Nat) (a d : À) : À :=
  let b := À.sub ⟨1, 1⟩ (À.mul (À.ofN q) a)
  let C := Ἆ q b
  let c := À.sub (À.ofN (q + 1)) (À.div ⟨1, 1⟩ d)
  if j == q then À.mul (À.mul ⟨1, 2⟩ C) c
  else
    let e := À.mul (À.mul (À.mul ⟨1, 2⟩ C) (À.div b (À.sub ⟨1, 1⟩ (À.mul (À.ofN j) a)))) c
    let f := À.mn (À.mul a (À.sub ⟨1, 1⟩ (À.mul (À.ofN j) a))) (À.mul d (À.sub ⟨1, 1⟩ (À.mul (À.ofN j) d)))
    À.mn e (À.div (À.mul C (ὠ q a d)) (À.mul ⟨2, 1⟩ f))

def ο (q m l : Nat) : À :=
  let b : À := ⟨1, q⟩
  let e := 2 * q - m - l
  À.mul (À.mul b (À.pw (À.add ⟨1, 1⟩ b) (e / 2))) (if e % 2 == 1 then ᾷ q else ⟨1, 1⟩)

def ℳ (S K v : À) : Bool :=
  À.lt (À.mul ⟨5, 1⟩ (À.sq (À.mul (À.mul S K) (À.add ⟨15, 1⟩ v)))) (À.mul ⟨3, 1⟩ (À.sq v))

def 𝕓 (m l : Nat) (S K x X y Y : À) : Bool :=
  let a := À.sub ⟨1, 1⟩ (À.div (À.mul (À.sub ⟨1, 1⟩ (À.mul (À.ofN m) x)) (À.sub ⟨1, 1⟩ (À.mul (À.ofN l) y)))
    (À.mul (À.mul (À.ofN m) (À.ofN l)) (À.mul x y)))
  ℳ S K (À.mx (À.mx ⟨0, 1⟩ a) (À.mx (À.sub (À.div ⟨1, 1⟩ X) (À.div ⟨1, 1⟩ y)) (À.sub (À.div ⟨1, 1⟩ Y) (À.div ⟨1, 1⟩ x))))

def 𝕔 (g S K x X y Y : À) (b : Nat) : Bool :=
  let T : À := ⟨(b : Int), 256⟩
  let c := À.sq T
  let U := À.div (À.mul ⟨2, 1⟩ T) (À.add ⟨1, 1⟩ c)
  let e := À.sq U
  let h := À.div (À.sub ⟨1, 1⟩ c) (À.add ⟨1, 1⟩ c)
  let f := À.div (À.mul ⟨2, 1⟩ (À.mul x y)) (À.add x y)
  let d := À.sub (À.add (À.div (À.add x y) ⟨2, 1⟩) (À.mul f h)) (À.mul (À.mul X Y) e)
  let a := À.div (À.mul d f) (À.mul ⟨2, 1⟩ g)
  decide (0 < b ∧ b ≤ 256) && ℳ S K e &&
    À.lt ⟨0, 1⟩ d && À.le ⟨0, 1⟩ a && À.le a ⟨1, 2⟩ &&
    À.lt (À.mul (À.mul (À.mul ⟨2, 1⟩ g) T) (À.mul (À.add ⟨1, 1⟩ (À.div (À.mul (À.mul X Y) e) ⟨4, 1⟩))
      (À.sq (À.sub ⟨1, 1⟩ (À.mul a U))))) (À.sq d)

def ℬ (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | k + 1, lo, hi =>
    let m := (lo + hi) / 2
    if m * m ≤ n then ℬ n k m hi else ℬ n k lo m

def 𝕤 (S K : À) : Nat :=
  let a := 1291 * S.n.natAbs * K.n.natAbs
  let d := 1000 * S.d * K.d
  if 16 * a ≥ d then 0
  else
    let b := 15 * a * 65536 / (d - a)
    if b ≥ 65536 then 256
    else
      let c := ℬ b 8 0 257
      let e := ℬ (65536 - b) 8 0 257
      if c == 0 then 1 else 256 * (256 - e) / c + 1

def ζ (a b : À) : À :=
  if a.d == b.d then ⟨a.n + b.n, 2 * a.d⟩
  else ⟨a.n * (b.d : Int) + b.n * (a.d : Int), 2 * a.d * b.d⟩

def Ἀ (q m l : Nat) (b : À) : Nat → À → À → À → À → À → À → Bool
  | 0, _, _, _, _, _, _ => false
  | f + 1, x, X, y, Y, sx, sy =>
    let S := À.add sx sy
    let K := À.add ⟨2, 9⟩ (À.mul ἄ (À.sub (À.sub ⟨2, 1⟩ (À.mul (À.ofN m) x)) (À.mul (À.ofN l) y)))
    if 𝕓 m l S K x X y Y then true
    else
      let c := 𝕤 S K
      if 0 < c && 𝕔 b S K x X y Y c then true
      else if f % 2 == 0 then
        let a := ζ x X
        Ἀ q m l b f x a y Y (ų q m x a) sy &&
        Ἀ q m l b f a X y Y (ų q m a X) sy
      else
        let a := ζ y Y
        Ἀ q m l b f x X y a sx (ų q l y a) &&
        Ἀ q m l b f x X a Y sx (ų q l a Y)

def į (q m l : Nat) : Bool :=
  let a : À := ⟨q, q * (q + 1)⟩
  let b : À := ⟨q + 1, q * (q + 1)⟩
  Ἀ q m l (ο q m l) 16 a b a b (ų q m a b) (ų q l a b)

set_option maxHeartbeats 8000000 in
lemma È3 :
    į 2 1 1 && į 2 2 2 &&
    į 3 1 1 && į 3 1 2 && į 3 1 3 && į 3 2 2 && į 3 2 3 && į 3 3 3 &&
    į 4 1 1 && į 4 1 2 && į 4 1 3 && į 4 1 4 && į 4 2 2 && į 4 2 3 &&
    į 4 2 4 && į 4 3 3 && į 4 3 4 && į 4 4 4 = true := rfl

set_option maxHeartbeats 20000000 in
lemma Ó2 : į 2 1 2 = true := rfl

noncomputable section

def À.r (a : À) : ℝ := (a.n : ℝ) / (a.d : ℝ)

@[local simp] lemma À.d_mk (n : Int) (d : Nat) : (À.mk n d).d = d := rfl
@[local simp] lemma À.r_mk (n : Int) (d : Nat) : (À.mk n d).r = (n : ℝ) / (d : ℝ) := rfl
@[local simp] lemma À.d_ofN (k : Nat) : (À.ofN k).d = 1 := rfl
@[local simp] lemma À.r_ofN (k : Nat) : (À.ofN k).r = (k : ℝ) := by simp [À.ofN]
@[local simp] lemma À.d_add (a b : À) : (À.add a b).d = a.d * b.d := rfl
@[local simp] lemma À.d_sub (a b : À) : (À.sub a b).d = a.d * b.d := rfl
@[local simp] lemma À.d_mul (a b : À) : (À.mul a b).d = a.d * b.d := rfl
@[local simp] lemma À.d_sq (a : À) : (À.sq a).d = a.d * a.d := rfl
@[local simp] lemma À.d_div (a b : À) : (À.div a b).d = a.d * b.n.natAbs := by unfold À.div; split_ifs <;> rfl
@[local simp] lemma À.r_mul (a b : À) : (À.mul a b).r = a.r * b.r := by simp [À.mul, À.r]; ring
@[local simp] lemma À.r_sq (a : À) : (À.sq a).r = a.r ^ 2 := by simp [À.sq, pow_two]
@[local simp] lemma À.r_pw (a : À) (k : Nat) : (À.pw a k).r = a.r ^ k := by induction k <;> simp [À.pw, pow_succ', *]
@[local simp] lemma À.d_pw (a : À) (k : Nat) : (À.pw a k).d = a.d ^ k := by induction k <;> simp [À.pw, pow_succ', *]
lemma À.r_add {a b : À} (ha : 0 < a.d) (hb : 0 < b.d) : (À.add a b).r = a.r + b.r := by
  simp only [À.add, À.r]; push_cast; field_simp [Λ.mpr ha.ne', Λ.mpr hb.ne']
lemma À.r_sub {a b : À} (d : 0 < a.d) (c : 0 < b.d) : (À.sub a b).r = a.r - b.r := by
  simp only [À.sub, À.r]; push_cast; field_simp [Λ.mpr d.ne', Λ.mpr c.ne']
@[local simp] lemma À.r_div (a b : À) : (À.div a b).r = a.r / b.r := by
  by_cases i : a.d = 0
  · simp [À.div, À.r, i]; split_ifs <;> simp
  by_cases f : b.d = 0
  · simp [À.div, À.r, f]
  by_cases e : b.n = 0
  · simp [À.div, À.r, e]
  have d : (b.n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr e
  unfold À.div; split_ifs with h
  · have g : (b.n.natAbs : Int) = -b.n := by rw [Ã7, ϫ h]
    have c : (b.n.natAbs : ℝ) = -(b.n : ℝ) := by simpa using ī (Int.cast (R := ℝ)) g
    simp only [À.r]; push_cast; rw [c]; field_simp [Λ.mpr i, Λ.mpr f, d]
  · have g : (b.n.natAbs : Int) = b.n := by rw [Ã7, ą (đ.mp h)]
    have c : (b.n.natAbs : ℝ) = (b.n : ℝ) := by simpa using ī (Int.cast (R := ℝ)) g
    simp only [À.r]; push_cast; rw [c]; field_simp [Λ.mpr i, Λ.mpr f, d]
lemma À.natAbs_pos_of_r {b : À} (a : b.r ≠ 0) : 0 < b.n.natAbs :=
  Int.natAbs_pos.mpr λ h => a (by simp [À.r, h])
lemma À.le_iff {a b : À} (d : 0 < a.d) (c : 0 < b.d) : À.le a b = true ↔ a.r ≤ b.r := by
  simp only [À.le, 𝓮, À.r]
  rw [Α (ø.mpr d) (ø.mpr c)]
  constructor <;> intro h <;> exact_mod_cast h
lemma À.lt_iff {a b : À} (d : 0 < a.d) (c : 0 < b.d) : À.lt a b = true ↔ a.r < b.r := by
  simp only [À.lt, 𝓮, À.r]
  rw [div_lt_div_iff₀ (ø.mpr d) (ø.mpr c)]
  constructor <;> intro h <;> exact_mod_cast h
lemma À.d_mn {a b : À} (d : 0 < a.d) (c : 0 < b.d) : 0 < (À.mn a b).d := by unfold À.mn; split_ifs <;> assumption
lemma À.r_mn {a b : À} (e : 0 < a.d) (d : 0 < b.d) : (À.mn a b).r = min a.r b.r := by
  unfold À.mn; split_ifs with h
  · exact (Ť ((À.le_iff e d).mp h)).symm
  · exact (Ţ (ὔ λ c => h ((À.le_iff e d).mpr c))).symm
lemma À.d_mx {a b : À} (d : 0 < a.d) (c : 0 < b.d) : 0 < (À.mx a b).d := by unfold À.mx; split_ifs <;> assumption
lemma À.r_mx {a b : À} (e : 0 < a.d) (d : 0 < b.d) : (À.mx a b).r = max a.r b.r := by
  unfold À.mx; split_ifs with h
  · exact (ᾤ ((À.le_iff e d).mp h)).symm
  · exact (ὐ (ὔ λ c => h ((À.le_iff e d).mpr c))).symm
lemma 𝖊 {x X : À} (b : 0 < x.d) (a : 0 < X.d) :
    0 < (ζ x X).d ∧ (ζ x X).r = (x.r + X.r) / 2 := by
  unfold ζ; split_ifs with h
  · have c  := 𝖚.mp h
    refine ⟨by dsimp; omega, ?_⟩
    simp only [À.r, c]; push_cast; field_simp [Λ.mpr a.ne']
  · refine ⟨by dsimp; positivity, ?_⟩
    simp only [À.r]; push_cast; field_simp [Λ.mpr b.ne', Λ.mpr a.ne']

lemma 𝒴 : 2 / (3 * Á 1) ≤ ἄ.r := by
  have b := Æ4
  have a : ἄ.r = 2453 / 10000 := by unfold ἄ À.r; norm_num
  rw [a, Α (by positivity) (by norm_num)]; linarith

lemma 𝖇 {q : ℕ} (a : q = 2 ∨ q = 3 ∨ q = 4) :
    0 < (ᾷ q).d ∧ Ã (((q + 1 : ℕ) : ℝ) / (q : ℝ)) ≤ (ᾷ q).r := by
  rcases a with rfl | rfl | rfl <;> unfold ᾷ À.r <;>
    refine ⟨by decide, ?_⟩ <;> (rw [Ø4 (by norm_num)]; norm_num)

lemma Ó5 {q m l : ℕ} (f : q = 2 ∨ q = 3 ∨ q = 4) :
    0 < (ο q m l).d ∧ (q : ℝ)⁻¹ * Ã ((((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (2 * q - m - l)) ≤ (ο q m l).r := by
  have h : 0 < q := by rcases f with rfl | rfl | rfl <;> omega
  have g : (0 : ℝ) < q := ø.mpr h
  have j : 0 < (if (2 * q - m - l) % 2 == 1 then ᾷ q else ⟨1, 1⟩).d := by
    split_ifs; exact (𝖇 f).1; exact ā
  refine ⟨by unfold ο; simp only [À.d_mul, À.d_pw, À.d_add]; positivity, ?_⟩
  unfold ο; simp only [À.r_mul, À.r_pw, À.r_add (a := ⟨1, 1⟩) (b := ⟨1, q⟩) ā h, À.r_mk, ἅ, ϧ, ἡ, Γ]
  have e : ((q + 1 : ℕ) : ℝ) / (q : ℝ) = 1 + (q : ℝ)⁻¹ := by push_cast; field_simp [g.ne']
  have c : Ã ((((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (2 * q - m - l)) =
      (1 + (q : ℝ)⁻¹) ^ ((2 * q - m - l) / 2) * (if (2 * q - m - l) % 2 = 1 then Ã (((q + 1 : ℕ) : ℝ) / (q : ℝ)) else 1) := by
    have d : (((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (2 * q - m - l) =
        ((1 + (q : ℝ)⁻¹) ^ ((2 * q - m - l) / 2)) ^ 2 * (((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ ((2 * q - m - l) % 2) := by
      rw [← e]; conv_lhs => rw [← Μ (2 * q - m - l) 2, ὅ, ú 2, 𝓇]
    rw [d, ź (by positivity), ἕ (by positivity)]
    rcases show (2 * q - m - l) % 2 = 0 ∨ (2 * q - m - l) % 2 = 1 by omega with i | d
    · simp [i]
    · simp [d]
  rw [c, ← Ę]
  refine á ?_ (by positivity)
  by_cases d : (2 * q - m - l) % 2 = 1
  · simp only [d, ↓ė, Ò7]; exact (𝖇 f).2
  · simp only [d, ↓ė, 𝖚, À.r_mk, ἅ, ϧ, ἡ, Î5]

lemma Ö2 {q : ℕ} (e : 1 ≤ q) {a b : ℝ} (c : 0 ≤ a) (d : a ≤ b) : Ω q a ≤ Ω q b := by
  unfold Ω
  have k : 0 < 1 / ((q + 1 : ℕ) : ℝ) := by positivity
  have f : 0 < 1 - 1 / ((q + 1 : ℕ) : ℝ) := by
    rw [ŀ, ϡ (by positivity)]; push_cast; linarith [show (1 : ℝ) ≤ q by exact_mod_cast e]
  have g  := c.trans d
  have i : a ^ 2 ≤ b ^ 2 := by nlinarith
  have h : a ^ 3 ≤ b ^ 3 := by nlinarith
  refine á ?_ (by positivity)
  have j := ϰ (show (1 / ((q + 1 : ℕ) : ℝ)) ^ 3 + (1 / ((q + 1 : ℕ) : ℝ)) ^ 2 * a +
    1 / ((q + 1 : ℕ) : ℝ) * a ^ 2 + a ^ 3 ≤ (1 / ((q + 1 : ℕ) : ℝ)) ^ 3 + (1 / ((q + 1 : ℕ) : ℝ)) ^ 2 * b +
    1 / ((q + 1 : ℕ) : ℝ) * b ^ 2 + b ^ 3 by nlinarith) (by positivity : 0 ≤ 10 * (1 - 1 / ((q + 1 : ℕ) : ℝ)))
  nlinarith

lemma Ö1 {q : ℕ} (d : 1 ≤ q) {z : À} (a : 0 < z.d) : 0 < (Ἆ q z).d ∧ (Ἆ q z).r = Ω q z.r := by
  have c : 0 < (À.mul ⟨10, 1⟩ (À.sub ⟨1, 1⟩ ⟨1, q + 1⟩)).n.natAbs := À.natAbs_pos_of_r <| by
    rw [À.r_mul, À.r_sub ā (𝓰 q)]
    have g : 1 / ((q : ℝ) + 1) < 1 := by
      rw [ϡ (by positivity)]; linarith [show (1 : ℝ) ≤ q by exact_mod_cast d]
    simp only [À.r_mk, 𝓃, ἅ, ϧ, Nat.cast_add, ἡ]
    linarith
  have f : 0 < (À.mk 2 1).n.natAbs := by decide
  have b : 0 < (À.mk 3 1).n.natAbs := by decide
  have e : 0 < (À.mk 6 1).n.natAbs := by decide
  refine ⟨by unfold Ἆ; simp only [À.d_mul, À.d_div, À.d_add, À.d_sq]; positivity, ?_⟩
  unfold Ἆ Ω
  rw [À.r_mul, À.r_add (by simp [a]) (by simp only [À.d_add, À.d_div, À.d_mul, À.d_sq]; positivity),
    À.r_add ā (by simp [a]), À.r_add (by simp only [À.d_div, À.d_add, À.d_mul, À.d_sq]; positivity)
      (by simp only [À.d_div, À.d_add, À.d_mul, À.d_sq]; positivity),
    À.r_div, À.r_div, À.r_div, À.r_div,
    À.r_add (𝓰 q) a,
    À.r_add (by simp only [À.d_add, À.d_sq, À.d_mul]; positivity) (by simp [a]),
    À.r_add (by simp only [À.d_sq]; positivity) (by simp [a]),
    À.r_add (by simp only [À.d_add, À.d_mul, À.d_sq]; positivity) (by simp only [À.d_add, À.d_mul, À.d_sq]; positivity),
    À.r_add (by simp only [À.d_mul, À.d_sq]; positivity) (by simp only [À.d_mul, À.d_sq]; positivity),
    À.r_add (by simp only [À.d_mul, À.d_sq]; positivity) (by simp only [À.d_mul, À.d_sq]; positivity)]
  simp only [À.r_mul, À.r_sq]
  rw [À.r_sub ā (𝓰 q)]
  simp only [À.r_mk, ἅ, 𝓃, ϧ, ἡ]; ring

lemma Ô7 {q : ℕ} (n : 1 ≤ q) {e g : À} (k : 0 < e.d) (l : 0 < g.d)
    {c : ℝ} (u : e.r ≤ c) (v : c ≤ g.r) :
    0 < (ὠ q e g).d ∧ (1 - (q : ℝ) * c) * (((q + 1 : ℕ) : ℝ) * c - 1) ≤ (ὠ q e g).r := by
  have m : (0 : ℝ) < q := ø.mpr n
  have s : (0 : ℝ) < (q + 1 : ℕ) := by positivity
  set b : À := ⟨(2 * q + 1 : Nat), 2 * q * (q + 1)⟩
  have i : 0 < b.d := by dsimp [b]; positivity
  set a := if À.lt b e then e else if À.lt g b then g else b
  have f : 0 < a.d := by dsimp [a]; split_ifs <;> assumption
  refine ⟨by unfold ὠ; simp only [À.d_mul, À.d_sub, À.d_ofN]; positivity, ?_⟩
  have j : (ὠ q e g).r = (1 - (q : ℝ) * a.r) * (((q + 1 : ℕ) : ℝ) * a.r - 1) := by
    change (À.mul (À.sub ⟨1, 1⟩ (À.mul (À.ofN q) a)) (À.sub (À.mul (À.ofN (q + 1)) a) ⟨1, 1⟩)).r = _
    rw [À.r_mul, À.r_sub ā (by simp [f]), À.r_sub (by simp [f]) ā]; simp
  rw [j]
  have d : ∀ x y : ℝ, (y - b.r) ^ 2 ≤ (x - b.r) ^ 2 →
      (1 - (q : ℝ) * x) * (((q + 1 : ℕ) : ℝ) * x - 1) ≤ (1 - (q : ℝ) * y) * (((q + 1 : ℕ) : ℝ) * y - 1) := by
    intro x y p
    have h : ∀ t : ℝ, (1 - (q : ℝ) * t) * (((q + 1 : ℕ) : ℝ) * t - 1) =
        -(q : ℝ) * ((q + 1 : ℕ) : ℝ) * (t - b.r) ^ 2 + 1 / (4 * (q : ℝ) * ((q + 1 : ℕ) : ℝ)) := λ t => by
      have : b.r = (2 * (q : ℝ) + 1) / (2 * (q : ℝ) * ((q + 1 : ℕ) : ℝ)) := by simp [b]
      rw [this]; push_cast; field_simp [m.ne', (show (q : ℝ) + 1 ≠ 0 by linarith)]; ring
    rw [h x, h y]; nlinarith [Ý m s]
  dsimp only [a]; split_ifs with o r
  · have := (À.lt_iff i k).mp o; exact d c e.r (by nlinarith)
  · have := (À.lt_iff l i).mp r; exact d c g.r (by nlinarith)
  · exact d c b.r (by simp [Í])

lemma 𝕣 {q j : ℕ} (G : 1 ≤ q) (hjq : j ≤ q) {a b : À} (u : 0 < a.d) (U : 0 < b.d)
    (t : 1 / ((q + 1 : ℕ) : ℝ) ≤ a.r) (h : b.r ≤ 1 / (q : ℝ))
    {c : ℝ} (z : a.r ≤ c) (L : c ≤ b.r) (M : (j : ℝ) * c < 1) :
    0 < (ų q j a b).d ∧ 0 ≤ Ġ q j c ∧ Ġ q j c ≤ (ų q j a b).r := by
  have A : (0 : ℝ) < q := ø.mpr G
  have hR : (0 : ℝ) < (q + 1 : ℕ) := by positivity
  have yS : 0 < a.r := ġ (by positivity) t
  have D : 0 < c := ġ yS z
  have yR : 0 < b.r := ġ D L
  have N : 1 / ((q + 1 : ℕ) : ℝ) ≤ c := t.trans z
  have J : c ≤ 1 / (q : ℝ) := L.trans h
  have y : 0 ≤ Ġ q j c := Ο (Ὂ G N J).1 (by nlinarith only [D, M])
  have hqc : (q : ℝ) * c ≤ 1 := by
    have := á J A.le; rwa [ħ A.ne'] at this
  have hq1c : 1 ≤ ((q + 1 : ℕ) : ℝ) * c := by
    have := á N hR.le; rwa [ħ hR.ne'] at this
  set C := Ω q (1 - (q : ℝ) * a.r)
  have I : Ω q (1 - (q : ℝ) * c) ≤ C := Ö2 G (by linarith) (by nlinarith only [A, z])
  have k : 0 < C := by
    dsimp [C]; unfold Ω
    have : 0 < 1 - 1 / ((q + 1 : ℕ) : ℝ) := by
      rw [ŀ, ϡ hR]; push_cast; linarith [show (1 : ℝ) ≤ q by exact_mod_cast G]
    have : 0 ≤ 1 - (q : ℝ) * a.r := by nlinarith only [A, hqc, z]
    positivity
  have s : 0 ≤ (1 - (q : ℝ) * c) * (((q + 1 : ℕ) : ℝ) * c - 1) := Ð (by linarith) (by linarith)
  have V : Ġ q j c ≤ C * ((1 - (q : ℝ) * c) * (((q + 1 : ℕ) : ℝ) * c - 1)) / (2 * c * (1 - (j : ℝ) * c)) :=
    ϰ ((Ô5 G N J).trans (by nlinarith only [s, I])) (by nlinarith only [D, M])
  have d : 0 ≤ ((q + 1 : ℕ) : ℝ) - 1 / c ∧ ((q + 1 : ℕ) : ℝ) - 1 / c ≤ ((q + 1 : ℕ) : ℝ) - 1 / b.r :=
    ⟨by have : 1 / c ≤ ((q + 1 : ℕ) : ℝ) := (Ŝ D).mpr (by linarith); linarith,
     by have := Ĩ D L; linarith⟩
  have i := Ô7 G u U z L
  set g := À.sub ⟨1, 1⟩ (À.mul (À.ofN q) a)
  have F : 0 < g.d := by simp [g, u]
  have x : g.r = 1 - (q : ℝ) * a.r := by rw [À.r_sub ā (by simp [u])]; simp
  have hC := Ö1 G F
  have X : (Ἆ q g).r = C := by rw [hC.2, x]
  have B : 0 < b.n.natAbs := À.natAbs_pos_of_r yR.ne'
  have l : 0 < (À.sub (À.ofN (q + 1)) (À.div ⟨1, 1⟩ b)).d := by simp [B]
  have m : (À.sub (À.ofN (q + 1)) (À.div ⟨1, 1⟩ b)).r = ((q + 1 : ℕ) : ℝ) - 1 / b.r := by
    rw [À.r_sub ā (by simp [B])]; simp
  unfold ų; dsimp only []
  by_cases e : j = q
  · subst e; simp only [Ò7, ↓ė]
    refine ⟨by simp only [À.d_mul]; exact ì (ì (by decide) hC.1) l, y, ?_⟩
    rw [À.r_mul, À.r_mul, X, m]; simp only [À.r_mk, ἅ, 𝓅]
    have p : C * ((1 - (j : ℝ) * c) * (((j + 1 : ℕ) : ℝ) * c - 1)) / (2 * c * (1 - (j : ℝ) * c)) =
        (1 / 2) * C * (((j + 1 : ℕ) : ℝ) - 1 / c) := by
      field_simp [D.ne', (show 1 - (j : ℝ) * c ≠ 0 by linarith)]
    rw [p] at V; exact V.trans (á d.2 (by positivity))
  · simp only [𝖚, e, ↓ė]
    have yN : j < q := ē hjq e
    have T : (j : ℝ) < q := by exact_mod_cast yN
    have zY : 0 < 1 - (j : ℝ) * a.r := by
      have : (q : ℝ) * a.r ≤ 1 := by
        have := á ((z.trans L).trans h) A.le; rwa [ħ A.ne'] at this
      nlinarith only [T, yS, this]
    have n : 0 < 1 - (j : ℝ) * b.r := by
      have : (q : ℝ) * b.r ≤ 1 := by
        have := á h A.le; rwa [ħ A.ne'] at this
      nlinarith only [T, yR, this]
    set d1 := À.sub ⟨1, 1⟩ (À.mul (À.ofN j) a)
    set Í := À.sub ⟨1, 1⟩ (À.mul (À.ofN j) b)
    have o : d1.r = 1 - (j : ℝ) * a.r := by rw [À.r_sub ā (by simp [u])]; simp
    have W : Í.r = 1 - (j : ℝ) * b.r := by rw [À.r_sub ā (by simp [U])]; simp
    have Y : 0 < d1.n.natAbs := À.natAbs_pos_of_r (by rw [o]; exact zY.ne')
    set dn := À.mn (À.mul a d1) (À.mul b Í)
    have w : dn.r = min (a.r * (1 - (j : ℝ) * a.r)) (b.r * (1 - (j : ℝ) * b.r)) := by
      rw [À.r_mn (by simp [d1, u]) (by simp [Í, U]), À.r_mul, À.r_mul, o, W]
    have K : 0 < (À.mul ⟨2, 1⟩ dn).n.natAbs := À.natAbs_pos_of_r <| by
      rw [À.r_mul, w]; simp; exact (Ύ (Ý yS zY) (Ý yR n)).ne'
    have r : 0 < (À.mul (À.mul (À.mul ⟨1, 2⟩ (Ἆ q g)) (À.div g d1)) (À.sub (À.ofN (q + 1)) (À.div ⟨1, 1⟩ b))).d := by
      simp only [À.d_mul, À.d_div]; exact ì (ì (ì (by decide) hC.1) (ì F Y)) l
    have v : 0 < (À.div (À.mul (Ἆ q g) (ὠ q a b)) (À.mul ⟨2, 1⟩ dn)).d := by
      simp only [À.d_div, À.d_mul]; exact ì (ì hC.1 i.1) K
    refine ⟨À.d_mn r v, y, ?_⟩
    rw [À.r_mn r v, À.r_mul, À.r_mul, À.r_mul, À.r_div, À.r_div, À.r_mul, À.r_mul, X, x, o, m, w]
    simp only [À.r_mk, ἅ, 𝓃, ϧ, 𝓅, ἡ]
    refine 𝔫 ?_ ?_
    · have O : (1 - (q : ℝ) * c) / (1 - (j : ℝ) * c) ≤ (1 - (q : ℝ) * a.r) / (1 - (j : ℝ) * a.r) := by
        rw [Α (by linarith) zY]; nlinarith only [T, z]
      have p : C * ((1 - (q : ℝ) * c) * (((q + 1 : ℕ) : ℝ) * c - 1)) / (2 * c * (1 - (j : ℝ) * c)) =
          (1 / 2) * C * ((1 - (q : ℝ) * c) / (1 - (j : ℝ) * c)) * (((q + 1 : ℕ) : ℝ) - 1 / c) := by
        field_simp [D.ne', (show 1 - (j : ℝ) * c ≠ 0 by linarith)]
      rw [p] at V
      exact V.trans (Ă (á O (by positivity)) d.2 d.1
        (Ð (by positivity) (Ο (by nlinarith only [A, hqc, z]) zY.le)))
    · have Z : min (a.r * (1 - (j : ℝ) * a.r)) (b.r * (1 - (j : ℝ) * b.r)) ≤ c * (1 - (j : ℝ) * c) := by
        by_cases S : a.r = b.r
        · rw [show c = a.r by linarith]; exact Ϟ _ _
        · set f := (c - a.r) / (b.r - a.r)
          have P : 0 ≤ f := Ο (by linarith) (by linarith [ē (z.trans L) S])
          have R : f ≤ 1 := (Ὰ (by linarith [ē (z.trans L) S])).mpr (by linarith)
          have hcc : c = (1 - f) * a.r + f * b.r := by
            dsimp [f]; field_simp [Ä5.mpr (ϑ S)]; ring
          have H : (1 - f) * (a.r * (1 - (j : ℝ) * a.r)) + f * (b.r * (1 - (j : ℝ) * b.r)) ≤ c * (1 - (j : ℝ) * c) := by
            rw [hcc]; nlinarith only [show 0 ≤ (j : ℝ) * f * (1 - f) * (b.r - a.r) ^ 2 by positivity]
          have hml := Ϟ (a.r * (1 - (j : ℝ) * a.r)) (b.r * (1 - (j : ℝ) * b.r))
          have hmr := Ῑ (a.r * (1 - (j : ℝ) * a.r)) (b.r * (1 - (j : ℝ) * b.r))
          exact ĸ (by nlinarith only [P, R, hml, hmr]) H
      exact V.trans ((ϰ (á i.2 k.le) (by nlinarith only [D, M])).trans
        (ἐ (Ð k.le (s.trans i.2))
          (Ý ř (Ύ (Ý yS zY) (Ý yR n))) (by linarith)))

lemma 𝕾 {S K v : À} (c : 0 < S.d) (d : 0 < K.d) (b : 0 < v.d) (a : ℳ S K v = true) :
    5 * (S.r * K.r * (15 + v.r)) ^ 2 < 3 * v.r ^ 2 := by
  unfold ℳ at a
  have h := (À.lt_iff (by simp only [À.d_mul, À.d_sq, À.d_add]; positivity)
    (by simp only [À.d_mul, À.d_sq]; positivity)).mp a
  rw [À.r_mul, À.r_mul, À.r_sq, À.r_sq, À.r_mul, À.r_mul, À.r_add ā b] at h
  simpa using h

lemma 𝕠 {q m l : ℕ} {c d ρ S K a : ℝ}
    (g : Ġ q m c + Ġ q l d ≤ S) (i : 0 ≤ Ġ q m c + Ġ q l d)
    (v : (m : ℝ) * c < 1) (s : (l : ℝ) * d < 1)
    (e : 2 / 9 + 2 / (3 * Á 1) * (2 - (m : ℝ) * c - (l : ℝ) * d) ≤ K)
    (f : 0 ≤ a) (n : a ≤ 1 - ρ ^ 2) (w : ρ ^ 2 < 1)
    (o : 5 * (S * K * (15 + a)) ^ 2 < 3 * a ^ 2) :
    Ġ q m c + Ġ q l d < ń ((m : ℝ) * c) ((l : ℝ) * d) (ρ ^ 2) := by
  have b : 0 < 2 / 9 + 2 / (3 * Á 1) * (2 - (m : ℝ) * c - (l : ℝ) * d) := by
    have : 0 < 2 - (m : ℝ) * c - (l : ℝ) * d := by linarith
    positivity
  have k  := b.trans_le e
  have j  := ē f λ h => by rw [← h] at o; nlinarith [Í (S * K * 15)]
  have r : S < é * a / ((15 + a) * K) := by
    unfold é
    have t : S ^ 2 < (Ã (3 / 5) * a / ((15 + a) * K)) ^ 2 := by
      rw [Ś, ô, ò (by norm_num), 𝔨 (by positivity)]; nlinarith
    nlinarith [show 0 < Ã (3 / 5) * a / ((15 + a) * K) by positivity, i.trans g]
  have p : é * a / ((15 + a) * K) ≤ ń ((m : ℝ) * c) ((l : ℝ) * d) (ρ ^ 2) := by
    unfold ń; rw [show 16 - ρ ^ 2 = 15 + (1 - ρ ^ 2) by ring]
    have u : a / (15 + a) ≤ (1 - ρ ^ 2) / (15 + (1 - ρ ^ 2)) := by
      rw [Α (by linarith) (by linarith)]; linarith
    calc é * a / ((15 + a) * K) = (é / K) * (a / (15 + a)) := by rw [Ä6, ú K]
      _ ≤ (é / K) * ((1 - ρ ^ 2) / (15 + (1 - ρ ^ 2))) := á u (by unfold é; positivity)
      _ = é * (1 - ρ ^ 2) / ((15 + (1 - ρ ^ 2)) * K) := by rw [Ä6, ú K]
      _ ≤ _ := ἐ (by unfold é; nlinarith [Ą (3 / 5)])
          (Ý (by linarith) b) (á e (by linarith))
  linarith

lemma Î6 {η t T : ℝ} (m : 0 ≤ η) (j : η ≤ 1 / 2) (b : 0 ≤ t) (a : t ≤ T) (c : T ≤ 1) :
    t * (1 - η * (2 * t / (1 + t ^ 2))) ^ 2 ≤ T * (1 - η * (2 * T / (1 + T ^ 2))) ^ 2 := by
  let φ : ℝ → ℝ := λ s => s * (1 - η * (2 * s / (1 + s ^ 2))) ^ 2
  have e : ∀ s, Õ φ ((1 - η * (2 * s / (1 + s ^ 2))) *
      (1 - η * (2 * s / (1 + s ^ 2) + 2 * (2 * s / (1 + s ^ 2)) * ((1 - s ^ 2) / (1 + s ^ 2))))) s := λ s => by
    have d : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    have i : Õ (λ x : ℝ => 2 * x / (1 + x ^ 2)) (2 * (1 - s ^ 2) / (1 + s ^ 2) ^ 2) s := by
      have k := ((ἥ s).const_mul 2).div ((ě s 1).add (Χ 2 s)) d
      exact k.congr_deriv (by simp only [𝓈, Ä1]; field_simp [d]; ring)
    have g := (ἥ s).mul (((ě s 1).sub (i.const_mul η)).pow 2)
    refine g.congr_deriv ?_
    change 1 * (1 - η * (2 * s / (1 + s ^ 2))) ^ 2 +
        s * (↑(2 : ℕ) * (1 - η * (2 * s / (1 + s ^ 2))) ^ (2 - 1) * (0 - η * (2 * (1 - s ^ 2) / (1 + s ^ 2) ^ 2))) = _
    push_cast; field_simp [d]; ring
  refine ⅉ (ℎ 0 1)
    (λ s _ => (e s).continuousAt.continuousWithinAt)
    (λ s _ => (e s).differentiableAt.differentiableWithinAt) (λ s hs => ?_)
    ⟨b, a.trans c⟩ ⟨b.trans a, c⟩ a
  rw [(e s).deriv]
  set u := 2 * s / (1 + s ^ 2)
  set r := (1 - s ^ 2) / (1 + s ^ 2)
  have h : u ≤ 1 := (Ὰ (by positivity)).mpr (by nlinarith [Í (1 - s)])
  have f : 0 ≤ u := Ο (by linarith [(Ὠ hs).1]) (by positivity)
  have l : u ^ 2 + r ^ 2 = 1 := by dsimp [u, r]; field_simp [(by positivity : 1 + s ^ 2 ≠ 0)]; ring
  exact Ð (by nlinarith) (by nlinarith [Í (u - r)])

set_option maxHeartbeats 600000 in
lemma Ð8 {q m l : ℕ} (hq2 : 2 ≤ q) {x X y Y c d ρ S K gam T k : ℝ}
    (vQ : 0 < x) (wH : 0 < y) (hXb : X ≤ 1 / (q : ℝ)) (hYb : Y ≤ 1 / (q : ℝ))
    (H : x ≤ c) (z : c ≤ X) (I : y ≤ d) (w : d ≤ Y)
    (f : 0 < ρ) (j : ρ < 1) (hmc : (m : ℝ) * c < 1) (hld : (l : ℝ) * d < 1)
    (J : 0 ≤ Ġ q m c + Ġ q l d) (F : Ġ q m c + Ġ q l d ≤ S)
    (b : 2 / (3 * Á 1) ≤ gam) (yL : K = 2 / 9 + gam * (2 - (m : ℝ) * x - (l : ℝ) * y))
    (B : 0 < T) (A : T ≤ 1)
    (G : (q : ℝ)⁻¹ * Ã ((((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (2 * q - m - l)) ≤ k)
    (hA1 : let U := 2 * T / (1 + T ^ 2); 5 * (S * K * (15 + U ^ 2)) ^ 2 < 3 * (U ^ 2) ^ 2)
    (zO : let U := 2 * T / (1 + T ^ 2); let v := (1 - T ^ 2) / (1 + T ^ 2); let e := 2 * x * y / (x + y)
      0 < (x + y) / 2 + e * v - X * Y * U ^ 2)
    (hη0 : let U := 2 * T / (1 + T ^ 2); let v := (1 - T ^ 2) / (1 + T ^ 2); let e := 2 * x * y / (x + y)
      let i := (x + y) / 2 + e * v - X * Y * U ^ 2; 0 ≤ i * e / (2 * k))
    (hη1 : let U := 2 * T / (1 + T ^ 2); let v := (1 - T ^ 2) / (1 + T ^ 2); let e := 2 * x * y / (x + y)
      let i := (x + y) / 2 + e * v - X * Y * U ^ 2; i * e / (2 * k) ≤ 1 / 2)
    (hA2 : let U := 2 * T / (1 + T ^ 2); let v := (1 - T ^ 2) / (1 + T ^ 2); let e := 2 * x * y / (x + y)
      let i := (x + y) / 2 + e * v - X * Y * U ^ 2; let a := i * e / (2 * k)
      2 * k * T * ((1 + X * Y * U ^ 2 / 4) * (1 - a * U) ^ 2) < i ^ 2)
    (h55 : let u := Ã (1 - ρ ^ 2); let g := Ã (c * d); let h := (c + d) / 2
      let L := h + g * ρ - g ^ 2 * u ^ 2
      let R := (q : ℝ)⁻¹ * Ã ((((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (2 * q - m - l))
      L ^ 2 / (2 * R * (1 - L * g * u / (2 * R)) ^ 2) ≤ (1 - ρ) / u + c * d * u ^ 3 / 8) :
    Ġ q m c + Ġ q l d < ń ((m : ℝ) * c) ((l : ℝ) * d) (ρ ^ 2) := by
  have hQ : (0 : ℝ) < q := by positivity
  have hL : 0 < c := vQ.trans_le H
  have p1 : 0 < d := wH.trans_le I
  have W : 0 < X := hL.trans_le z
  have hYp : 0 < Y := p1.trans_le w
  set U := 2 * T / (1 + T ^ 2); set v := (1 - T ^ 2) / (1 + T ^ 2)
  set e := 2 * x * y / (x + y); set i := (x + y) / 2 + e * v - X * Y * U ^ 2
  set a := i * e / (2 * k)
  set u := Ã (1 - ρ ^ 2); set g := Ã (c * d); set h := (c + d) / 2
  set L := h + g * ρ - g ^ 2 * u ^ 2
  set R := (q : ℝ)⁻¹ * Ã ((((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (2 * q - m - l))
  change 5 * (S * K * (15 + U ^ 2)) ^ 2 < 3 * (U ^ 2) ^ 2 at hA1
  change 0 < i at zO; change 0 ≤ a at hη0; change a ≤ 1 / 2 at hη1
  change 2 * k * T * ((1 + X * Y * U ^ 2 / 4) * (1 - a * U) ^ 2) < i ^ 2 at hA2
  change L ^ 2 / (2 * R * (1 - L * g * u / (2 * R)) ^ 2) ≤ (1 - ρ) / u + c * d * u ^ 3 / 8 at h55
  have C : 0 < u := ä.mpr (by nlinarith only [f, j])
  have zE : u ^ 2 = 1 - ρ ^ 2 := ò (by nlinarith only [f, j])
  set t := u / (1 + ρ)
  have r : 0 < t := î C (by linarith)
  have ht1 : t < 1 := by
    dsimp [t]; rw [ϡ (by linarith)]
    have : u ^ 2 < (1 + ρ) ^ 2 := by rw [zE]; nlinarith only [f, j]
    nlinarith only [this, C, f]
  have s : 1 + t ^ 2 = 2 / (1 + ρ) := by dsimp [t]; field_simp [(by linarith : 1 + ρ ≠ 0)]; linear_combination zE
  have n : u = 2 * t / (1 + t ^ 2) := by rw [s]; dsimp [t]; field_simp [(by linarith : 1 + ρ ≠ 0)]
  have P : ρ = (1 - t ^ 2) / (1 + t ^ 2) := by
    have : 1 - t ^ 2 = 2 * ρ / (1 + ρ) := by rw [show 1 - t ^ 2 = 2 - (1 + t ^ 2) by ring, s]; field_simp [(by linarith : 1 + ρ ≠ 0)]; ring
    rw [this, s]; field_simp [(by linarith : 1 + ρ ≠ 0)]
  have Z : (1 - ρ) / u = t := by dsimp [t]; field_simp [C.ne', (by linarith : 1 + ρ ≠ 0)]; linarith
  by_cases htT : T ≤ t
  · have hUu : U ≤ u := by
      rw [n]; dsimp [U]; rw [Α (by positivity) (by positivity)]
      nlinarith only [Ð (show 0 ≤ t - T by linarith) (show 0 ≤ 1 - t * T by nlinarith only [B, A, r, ht1])]
    have hKl : 2 / 9 + 2 / (3 * Á 1) * (2 - (m : ℝ) * c - (l : ℝ) * d) ≤ K := by
      rw [yL]
      have h1 := Ă b (show 2 - (m : ℝ) * c - (l : ℝ) * d ≤ 2 - (m : ℝ) * x - (l : ℝ) * y by
        nlinarith only [H, I, ļ (α := ℝ) m, ļ (α := ℝ) l])
        (by linarith) (ĸ (by positivity) b)
      linarith
    exact 𝕠 F J hmc hld hKl (Í U) (by rw [← zE]; nlinarith only [show 0 ≤ U by dsimp [U]; positivity, hUu])
      (by nlinarith only [f, j]) hA1
  · exfalso
    have o : t < T := 𝖁 htT
    have O : u ≤ U := by
      rw [n]; dsimp [U]; rw [Α (by positivity) (by positivity)]
      nlinarith only [Ð (show 0 ≤ T - t by linarith) (show 0 ≤ 1 - t * T by nlinarith only [B, A, r, ht1])]
    have hzρ : v ≤ ρ := by rw [P]; dsimp [v]; rw [Α (by positivity) (by positivity)]; nlinarith only [B, r, o]
    have N : 0 < e := by dsimp [e]; positivity
    have p : e ≤ g := by
      dsimp [e, g]; rw [Real.le_sqrt (by positivity) (by positivity)]
      exact ((Ś _ _ 2).trans_le ((Ŝ (by positivity)).mpr (by nlinarith only [Í (x - y), Ý vQ wH]))).trans
        (Ă H I wH.le hL.le)
    have D : i ≤ L := by
      dsimp [i, L, h]
      have h1 := Ă p hzρ (Ο (by nlinarith only [B, A]) (by positivity)) (Ą _)
      have h2 : g ^ 2 * u ^ 2 ≤ X * Y * U ^ 2 := by
        rw [ò (by positivity)]
        exact Ă (Ă z w p1.le W.le) (by nlinarith only [C, O]) (Í _) (by positivity)
      linarith
    have wN : 0 < R := by dsimp [R]; positivity
    have hRp_pos : 0 < k := wN.trans_le G
    have M : a ≤ L * g / (2 * R) := by
      dsimp [a]
      exact (ϰ (Ă D p N.le (by linarith)) (by linarith)).trans
        (ἐ (Ð (by linarith) (Ą _)) (by positivity) (by linarith))
    have hLgu : L * g * u / (2 * R) < 1 := by
      have hgq : g ≤ 1 / (q : ℝ) := by
        have : g ^ 2 ≤ (1 / (q : ℝ)) ^ 2 := by
          rw [ò (by positivity), sq]; exact Ă (z.trans hXb) (w.trans hYb) p1.le (by positivity)
        nlinarith only [this, ᾃ.mpr hQ, Ą (c * d)]
      have hRq : 1 / (q : ℝ) ≤ R := by
        dsimp [R]; rw [Γ]
        have : (1 : ℝ) ≤ Ã ((((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (2 * q - m - l)) := by
          rw [← ᾦ]; exact 𝓘 (𝔩 ((Ᾱ hQ).mpr (by push_cast; linarith)))
        nlinarith only [this, ď.mpr hQ]
      have hL1 : L ≤ 1 := by
        have : 1 / (q : ℝ) ≤ 1 / 2 := Ĩ (by norm_num) (by exact_mod_cast hq2)
        have hh1 : h ≤ 1 / 2 := by dsimp [h]; linarith
        have hgh : g ≤ h := by
          have : g ^ 2 ≤ h ^ 2 := by rw [ò (by positivity)]; dsimp [h]; nlinarith only [Í (c - d)]
          nlinarith only [this, show 0 < h by dsimp [h]; linarith, Ą (c * d)]
        dsimp [L]; nlinarith only [Í (g * u), hh1, hgh, f, j, Ą (c * d)]
      have hu1 : u ≤ 1 := Æ3.mpr (by nlinarith only [f])
      rw [ϡ (by positivity)]
      linarith [Ă (Ă hL1 (hgq.trans hRq) (Ą _) Ź) hu1 C.le (by positivity)]
    have yB : 0 < 1 - L * g * u / (2 * R) ∧ 1 - L * g * u / (2 * R) ≤ 1 - a * u :=
      ⟨by linarith, by linarith [ĺ M C.le, show L * g / (2 * R) * u = L * g * u / (2 * R) by ring]⟩
    have hLHS : i ^ 2 / (2 * k * (1 - a * u) ^ 2) ≤ L ^ 2 / (2 * R * (1 - L * g * u / (2 * R)) ^ 2) :=
      (ϰ (by nlinarith only [zO, D]) (by positivity)).trans
        (ἐ (Í L) (Ý (by positivity) (Ŀ yB.1))
          (Ă (by linarith) (by nlinarith only [yB.1, yB.2]) (Í _) (by positivity)))
    have V : (1 - ρ) / u + c * d * u ^ 3 / 8 ≤ t * (1 + X * Y * U ^ 2 / 4) := by
      rw [Z]
      have hu2t : u ≤ 2 * t := by
        have : u = t * (1 + ρ) := by dsimp [t]; field_simp [(by linarith : 1 + ρ ≠ 0)]
        nlinarith only [this, r, j]
      have h1 := Ă (Ă z w p1.le W.le) (by nlinarith only [C, O] : u ^ 2 ≤ U ^ 2) (Í _) (by positivity)
      linarith [Ă h1 hu2t C.le (by positivity)]
    have zK := (hLHS.trans h55).trans V
    rw [Ŝ (Ý (by positivity) (Ŀ (yB.1.trans_le yB.2)))] at zK
    have xH := Î6 hη0 hη1 r.le o.le A
    rw [← n] at xH
    have := á xH (by positivity : 0 ≤ 2 * k * (1 + X * Y * U ^ 2 / 4))
    linarith [show 2 * k * (1 + X * Y * U ^ 2 / 4) * (T * (1 - a * U) ^ 2) =
      2 * k * T * ((1 + X * Y * U ^ 2 / 4) * (1 - a * U) ^ 2) by ring]

set_option maxHeartbeats 600000 in
lemma É5 {q m l : ℕ} (hq : q = 2 ∨ q = 3 ∨ q = 4)
    (hm1 : 1 ≤ m) (hmq : m ≤ q) (hl1 : 1 ≤ l) (hlq : l ≤ q) :
    ∀ (f : ℕ) (x X y Y : À),
      0 < x.d → 0 < X.d → 0 < y.d → 0 < Y.d →
      1 / ((q + 1 : ℕ) : ℝ) ≤ x.r → X.r ≤ 1 / (q : ℝ) →
      1 / ((q + 1 : ℕ) : ℝ) ≤ y.r → Y.r ≤ 1 / (q : ℝ) →
      Ἀ q m l (ο q m l) f x X y Y (ų q m x X) (ų q l y Y) = true →
      ∀ {c d ρ : ℝ},
        x.r ≤ c → c ≤ X.r → y.r ≤ d → d ≤ Y.r → 0 < ρ → ρ < 1 →
        let u := Ã (1 - ρ ^ 2); let g := Ã (c * d); let h := (c + d) / 2
        let L := h + g * ρ - g ^ 2 * u ^ 2
        let R := (q : ℝ)⁻¹ * Ã ((((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (2 * q - m - l))
        ((m : ℝ) * c) * ((l : ℝ) * d) * ρ ^ 2 ≤ (1 - (m : ℝ) * c) * (1 - (l : ℝ) * d) →
        |c - d| ≤ c * d * (1 - ρ ^ 2) →
        L ^ 2 / (2 * R * (1 - L * g * u / (2 * R)) ^ 2) ≤ (1 - ρ) / u + c * d * u ^ 3 / 8 →
        Ġ q m c + Ġ q l d < ń ((m : ℝ) * c) ((l : ℝ) * d) (ρ ^ 2) := by
  have hq2 : 2 ≤ q := by rcases hq with rfl | rfl | rfl <;> omega
  have hq1 : 1 ≤ q := by omega
  have hQ : (0 : ℝ) < q := ø.mpr hq1
  intro f; induction f with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [Ἀ] at h
  | succ f ih =>
    intro x X y Y V hX W hY Z N hya J o c d ρ a n e k z A u g h L R wF U h55
    simp only [Ἀ] at o
    set S := À.add (ų q m x X) (ų q l y Y)
    set K := À.add ⟨2, 9⟩ (À.mul ἄ (À.sub (À.sub ⟨2, 1⟩ (À.mul (À.ofN m) x)) (À.mul (À.ofN l) y)))
    have vQ : 0 < x.r := ġ (by positivity) Z
    have wH : 0 < y.r := ġ (by positivity) hya
    have hL : 0 < c := vQ.trans_le a
    have p1 : 0 < d := wH.trans_le e
    have zQ : (m : ℝ) * c < 1 := ē
      (by have := Ă (show (m : ℝ) ≤ q by exact_mod_cast hmq) (n.trans N) hL.le hQ.le; rwa [ħ hQ.ne'] at this)
      λ he => by rw [show 1 - (m : ℝ) * c = 0 by linarith, Ϣ] at wF; nlinarith only [wF, show 0 < ((m : ℝ) * c) * ((l : ℝ) * d) * ρ ^ 2 by positivity]
    have zL : (l : ℝ) * d < 1 := ē
      (by have := Ă (show (l : ℝ) ≤ q by exact_mod_cast hlq) (k.trans J) p1.le hQ.le; rwa [ħ hQ.ne'] at this)
      λ he => by rw [show 1 - (l : ℝ) * d = 0 by linarith, Ď] at wF; nlinarith only [wF, show 0 < ((m : ℝ) * c) * ((l : ℝ) * d) * ρ ^ 2 by positivity]
    have B := 𝕣 hq1 hmq V hX Z N a n zQ
    have s := 𝕣 hq1 hlq W hY hya J e k zL
    have hSd : 0 < S.d := by simp only [S, À.d_add]; exact ì B.1 s.1
    have hKd : 0 < K.d := by simp only [K, ἄ, À.d_add, À.d_mul, À.d_sub, À.d_ofN]; positivity
    have hKR : K.r = 2 / 9 + ἄ.r * (2 - (m : ℝ) * x.r - (l : ℝ) * y.r) := by
      dsimp only [K]
      rw [À.r_add (by decide) (by simp only [ἄ, À.d_mul, À.d_sub, À.d_ofN]; positivity),
        À.r_mul, À.r_sub (by simp only [À.d_sub, À.d_mul, À.d_ofN]; positivity) (by simp [W]),
        À.r_sub ā (by simp [V])]
      simp
    split_ifs at o with hP hR hpar
    · unfold 𝕓 at hP
      have hml_n : 0 < (À.mul (À.mul (À.ofN m) (À.ofN l)) (À.mul x y)).n.natAbs := À.natAbs_pos_of_r <| by
        simp; exact ⟨⟨by omega, by omega⟩, vQ.ne', wH.ne'⟩
      have hxn : 0 < x.n.natAbs := À.natAbs_pos_of_r vQ.ne'
      have hyn : 0 < y.n.natAbs := À.natAbs_pos_of_r wH.ne'
      have hXn : 0 < X.n.natAbs := À.natAbs_pos_of_r (hL.trans_le n).ne'
      have hYn : 0 < Y.n.natAbs := À.natAbs_pos_of_r (p1.trans_le k).ne'
      set t := À.sub ⟨1, 1⟩ (À.div (À.mul (À.sub ⟨1, 1⟩ (À.mul (À.ofN m) x))
        (À.sub ⟨1, 1⟩ (À.mul (À.ofN l) y))) (À.mul (À.mul (À.ofN m) (À.ofN l)) (À.mul x y)))
      set P := À.sub (À.div ⟨1, 1⟩ X) (À.div ⟨1, 1⟩ y)
      set I := À.sub (À.div ⟨1, 1⟩ Y) (À.div ⟨1, 1⟩ x)
      have hvpd : 0 < t.d := by simp only [t, À.d_sub, À.d_div, À.d_mul, À.d_ofN]; positivity
      have hd1d : 0 < P.d := by simp only [P, À.d_sub, À.d_div]; positivity
      have hd2d : 0 < I.d := by simp only [I, À.d_sub, À.d_div]; positivity
      have hv0d : 0 < (À.mx (À.mx ⟨0, 1⟩ t) (À.mx P I)).d := À.d_mx (À.d_mx ā hvpd) (À.d_mx hd1d hd2d)
      have hA1 := 𝕾 hSd hKd hv0d hP
      have hv0r : (À.mx (À.mx ⟨0, 1⟩ t) (À.mx P I)).r =
          max (max 0 (1 - (1 - (m : ℝ) * x.r) * (1 - (l : ℝ) * y.r) / ((m : ℝ) * (l : ℝ) * (x.r * y.r))))
            (max (1 / X.r - 1 / y.r) (1 / Y.r - 1 / x.r)) := by
        rw [À.r_mx (À.d_mx ā hvpd) (À.d_mx hd1d hd2d), À.r_mx ā hvpd, À.r_mx hd1d hd2d]
        have hvpR : t.r = 1 - (1 - (m : ℝ) * x.r) * (1 - (l : ℝ) * y.r) / ((m : ℝ) * (l : ℝ) * (x.r * y.r)) := by
          dsimp only [t]
          rw [À.r_sub ā (by simp only [À.d_div, À.d_mul, À.d_sub, À.d_ofN]; positivity),
            À.r_div, À.r_mul, À.r_sub ā (by simp [V]), À.r_sub ā (by simp [W])]; simp
        have hd1R : P.r = 1 / X.r - 1 / y.r := by rw [À.r_sub (by simp [hXn]) (by simp [hyn])]; simp
        have hd2R : I.r = 1 / Y.r - 1 / x.r := by rw [À.r_sub (by simp [hYn]) (by simp [hxn])]; simp
        rw [hvpR, hd1R, hd2R]; simp
      have hv0_le : (À.mx (À.mx ⟨0, 1⟩ t) (À.mx P I)).r ≤ 1 - ρ ^ 2 := by
        rw [hv0r]; refine 𝓆 (𝓆 (by nlinarith only [z, A]) ?_) (𝓆 ?_ ?_)
        · have h1 : ρ ^ 2 ≤ (1 - (m : ℝ) * c) * (1 - (l : ℝ) * d) / ((m : ℝ) * (l : ℝ) * (c * d)) :=
            (ἆ (by positivity)).mpr (by linarith)
          have hmR : (0 : ℝ) ≤ m := ļ m
          have hlR : (0 : ℝ) ≤ l := ļ l
          have hnum := Ă (show 1 - (m : ℝ) * c ≤ 1 - (m : ℝ) * x.r by nlinarith only [hmR, a])
            (show 1 - (l : ℝ) * d ≤ 1 - (l : ℝ) * y.r by nlinarith only [hlR, e]) (by linarith) (by nlinarith only [zQ, hmR, a])
          have hden := á (Ă a e wH.le hL.le) (by positivity : 0 ≤ (m : ℝ) * (l : ℝ))
          have hstep := (ϰ hnum (by positivity)).trans
            (ἐ (Ð (by nlinarith only [zQ, hmR, a]) (by nlinarith only [zL, hlR, e])) (by positivity) hden)
          linarith
        · have : 1 / c - 1 / d = (d - c) / (c * d) := by field_simp [hL.ne', p1.ne']
          have := (Ŝ (Ý hL p1)).mpr (show d - c ≤ (1 - ρ ^ 2) * (c * d) by linarith [(Ħ.mp U).1])
          linarith [Ĩ hL n, Ĩ wH e]
        · have : 1 / d - 1 / c = (c - d) / (c * d) := by field_simp [hL.ne', p1.ne']
          have := (Ŝ (Ý hL p1)).mpr (show c - d ≤ (1 - ρ ^ 2) * (c * d) by linarith [(Ħ.mp U).2])
          linarith [Ĩ p1 k, Ĩ vQ a]
      have hKl : 2 / 9 + 2 / (3 * Á 1) * (2 - (m : ℝ) * c - (l : ℝ) * d) ≤ K.r := by
        rw [hKR]
        have h1 := Ă 𝒴 (show 2 - (m : ℝ) * c - (l : ℝ) * d ≤ 2 - (m : ℝ) * x.r - (l : ℝ) * y.r by
          nlinarith only [a, e, ļ (α := ℝ) m, ļ (α := ℝ) l])
          (by linarith) (ĸ (by positivity) 𝒴)
        linarith
      exact 𝕠 (by rw [À.r_add B.1 s.1]; exact 𝕰 B.2.2 s.2.2) (ᾒ B.2.1 s.2.1)
        zQ zL hKl (by rw [hv0r]; exact ĸ (ĵ 0 _) (ĵ _ _)) hv0_le (by nlinarith only [z, A]) hA1
    · simp only [ℰ, 𝓮] at hR
      set tn := 𝕤 S K
      have hchk := hR.2; unfold 𝕔 at hchk
      simp only [ℰ, 𝓮] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨htn0, htn256⟩, hA1_b⟩, hLm_b⟩, hη0_b⟩, hη1_b⟩, hA2_b⟩
      set T : À := ⟨(tn : Int), 256⟩
      have b : 0 < T.d := by dsimp [T]; decide
      have hT0 : 0 < T.r := by simp only [T, À.r_mk]; positivity
      have hT1 : T.r ≤ 1 := by simp only [T, À.r_mk]; rw [Ὰ (by norm_num)]; exact_mod_cast htn256
      have G : 0 < (À.add ⟨1, 1⟩ (À.sq T)).n.natAbs := À.natAbs_pos_of_r <| by
        rw [À.r_add ā (by simp [b])]; simp; positivity
      have hxy_n : 0 < (À.add x y).n.natAbs := À.natAbs_pos_of_r <| by rw [À.r_add V W]; linarith
      have hRp := Ó5 hq (m := m) (l := l)
      have hRp_pos : 0 < (ο q m l).r := ġ (by positivity) hRp.2
      have h2Rp_n : 0 < (À.mul ⟨2, 1⟩ (ο q m l)).n.natAbs := À.natAbs_pos_of_r <| by simp; linarith
      set UQ := À.div (À.mul ⟨2, 1⟩ T) (À.add ⟨1, 1⟩ (À.sq T))
      set zCQ := À.div (À.sub ⟨1, 1⟩ (À.sq T)) (À.add ⟨1, 1⟩ (À.sq T))
      set M := À.div (À.mul ⟨2, 1⟩ (À.mul x y)) (À.add x y)
      set LmQ := À.sub (À.add (À.div (À.add x y) ⟨2, 1⟩) (À.mul M zCQ)) (À.mul (À.mul X Y) (À.sq UQ))
      set r := À.div (À.mul LmQ M) (À.mul ⟨2, 1⟩ (ο q m l))
      have h2n : 0 < (À.mk 2 1).n.natAbs := by decide
      have h4n : 0 < (À.mk 4 1).n.natAbs := by decide
      have O : 0 < UQ.d := ì (ì ā b) G
      have hUR : UQ.r = 2 * T.r / (1 + T.r ^ 2) := by
        dsimp only [UQ]; rw [À.r_div, À.r_mul, À.r_add ā (ì b b)]; simp
      have hzCd : 0 < zCQ.d := ì (ì ā (ì b b)) G
      have hzCR : zCQ.r = (1 - T.r ^ 2) / (1 + T.r ^ 2) := by
        dsimp only [zCQ]; rw [À.r_div, À.r_sub ā (ì b b), À.r_add ā (ì b b)]; simp
      have C : 0 < M.d := by rw [À.d_div]; exact ì (ì ā (ì V W)) hxy_n
      have F : M.r = 2 * x.r * y.r / (x.r + y.r) := by
        dsimp only [M]; rw [À.r_div, À.r_mul, À.r_mul, À.r_add V W]; simp; ring
      have v : 0 < (À.div (À.add x y) ⟨2, 1⟩).d := ì (ì V W) h2n
      have i : 0 < (À.mul (À.mul X Y) (À.sq UQ)).d := ì (ì hX hY) (ì O O)
      have D : 0 < LmQ.d := ì (ì v (ì C hzCd)) i
      have H : LmQ.r = (x.r + y.r) / 2 + 2 * x.r * y.r / (x.r + y.r) * ((1 - T.r ^ 2) / (1 + T.r ^ 2)) -
          X.r * Y.r * (2 * T.r / (1 + T.r ^ 2)) ^ 2 := by
        dsimp only [LmQ]
        rw [À.r_sub (ì v (ì C hzCd)) i,
          À.r_add v (ì C hzCd),
          À.r_div, À.r_add V W, À.r_mul, À.r_mul, À.r_mul, À.r_sq, F, hzCR, hUR]; simp
      have j : 0 < r.d := by rw [À.d_div]; exact ì (ì D C) h2Rp_n
      have w : r.r = LmQ.r * M.r / (2 * (ο q m l).r) := by
        dsimp only [r]; rw [À.r_div, À.r_mul, À.r_mul]; simp
      have hA1 := 𝕾 hSd hKd (ì O O) hA1_b
      rw [À.r_sq, hUR] at hA1
      have hLm := (À.lt_iff ā D).mp hLm_b
      simp only [À.r_mk, Ã6, ϧ, Ἁ, H] at hLm
      have hη0 := (À.le_iff ā j).mp hη0_b
      simp only [À.r_mk, Ã6, ϧ, Ἁ, w, H, F] at hη0
      have hη1 := (À.le_iff j (by decide)).mp hη1_b
      simp only [À.r_mk, ἅ, 𝓅, w, H, F] at hη1
      have p : 0 < (À.div (À.mul (À.mul X Y) (À.sq UQ)) ⟨4, 1⟩).d := ì i h4n
      have h1eUd : 0 < (À.sub ⟨1, 1⟩ (À.mul r UQ)).d := ì ā (ì j O)
      have hlhsd : 0 < (À.mul (À.mul (À.mul ⟨2, 1⟩ (ο q m l)) T) (À.mul (À.add ⟨1, 1⟩ (À.div (À.mul (À.mul X Y) (À.sq UQ)) ⟨4, 1⟩))
          (À.sq (À.sub ⟨1, 1⟩ (À.mul r UQ))))).d :=
        ì (ì (ì ā hRp.1) b) (ì (ì ā p) (ì h1eUd h1eUd))
      have hA2 := (À.lt_iff hlhsd (ì D D)).mp hA2_b
      rw [À.r_mul, À.r_mul, À.r_mul, À.r_mul, À.r_add ā p,
        À.r_div, À.r_mul, À.r_mul, À.r_sq, À.r_sq, À.r_sq, À.r_sub ā (ì j O),
        À.r_mul, w, H, F, hUR] at hA2
      simp only [À.r_mk, ἅ, 𝓃, ϧ, ἡ] at hA2
      exact Ð8 hq2 vQ wH N J a n e k z A zQ zL (ᾒ B.2.1 s.2.1)
        (by rw [À.r_add B.1 s.1]; exact 𝕰 B.2.2 s.2.2) 𝒴 hKR hT0 hT1 hRp.2 hA1 hLm hη0 hη1 hA2 h55
    · simp only [ℰ] at o
      have hm := 𝖊 V hX
      by_cases hle : c ≤ (ζ x X).r
      · exact ih x (ζ x X) y Y V hm.1 W hY Z (by rw [hm.2]; linarith) hya J o.1 a hle e k z A wF U h55
      · exact ih (ζ x X) X y Y hm.1 hX W hY (by rw [hm.2]; linarith) N hya J o.2 (ὔ hle) n e k z A wF U h55
    · simp only [ℰ] at o
      have hm := 𝖊 W hY
      by_cases hle : d ≤ (ζ y Y).r
      · exact ih x X y (ζ y Y) V hX W hm.1 Z N hya (by rw [hm.2]; linarith) o.1 a n e hle z A wF U h55
      · exact ih x X (ζ y Y) Y V hX hm.1 hY Z N (by rw [hm.2]; linarith) J o.2 a n (ὔ hle) k z A wF U h55

theorem Ñ4 {q m l : ℕ} (v : q = 2 ∨ q = 3 ∨ q = 4)
    (k : 1 ≤ m) (o : m ≤ q) (f : 1 ≤ l) (s : l ≤ q)
    {c d ρ : ℝ}
    (r : 1 / ((q + 1 : ℕ) : ℝ) ≤ c) (p : c ≤ 1 / (q : ℝ))
    (n : 1 / ((q + 1 : ℕ) : ℝ) ≤ d) (j : d ≤ 1 / (q : ℝ))
    (y : 0 < ρ) (z : ρ < 1)
    (B : ((m : ℝ) * c) * ((l : ℝ) * d) * ρ ^ 2 ≤ (1 - (m : ℝ) * c) * (1 - (l : ℝ) * d))
    (w : |c - d| ≤ c * d * (1 - ρ ^ 2))
    (i :
      let u := Ã (1 - ρ ^ 2); let g := Ã (c * d); let h := (c + d) / 2
      let L := h + g * ρ - g ^ 2 * u ^ 2
      let R := (q : ℝ)⁻¹ * Ã ((((q + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (2 * q - m - l))
      L ^ 2 / (2 * R * (1 - L * g * u / (2 * R)) ^ 2) ≤ (1 - ρ) / u + c * d * u ^ 3 / 8) :
    Ġ q m c + Ġ q l d < ń ((m : ℝ) * c) ((l : ℝ) * d) (ρ ^ 2) := by
  wlog C : m ≤ l generalizing m l c d
  · rw [𝔀, show ń ((m : ℝ) * c) ((l : ℝ) * d) (ρ ^ 2) = ń ((l : ℝ) * d) ((m : ℝ) * c) (ρ ^ 2) by unfold ń; ring]
    exact this f s k o n j r p (by linarith) (by rwa [ἣ, ú d c])
      (by simpa only [ú d c, 𝔀 d c, show 2 * q - l - m = 2 * q - m - l by omega] using i) (by omega)
  have A : 0 < q := by rcases v with rfl | rfl | rfl <;> omega
  have t : 0 < q * (q + 1) := by positivity
  have b : (⟨q, q * (q + 1)⟩ : À).r = 1 / ((q + 1 : ℕ) : ℝ) := by
    simp only [À.r_mk]; push_cast; field_simp [(ø.mpr A).ne', (by positivity : ((q : ℝ) + 1) ≠ 0)]
  have e : (⟨q + 1, q * (q + 1)⟩ : À).r = 1 / (q : ℝ) := by
    simp only [À.r_mk]; push_cast; field_simp [(ø.mpr A).ne', (by positivity : ((q : ℝ) + 1) ≠ 0)]
  have x : į q m l = true := by
    have a := È3; simp only [ℰ] at a
    rcases v with rfl | rfl | rfl
    · rcases show (m = 1 ∧ l = 1) ∨ (m = 1 ∧ l = 2) ∨ (m = 2 ∧ l = 2) by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
      · exact Ó2
      · exact a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · rcases show (m = 1 ∧ l = 1) ∨ (m = 1 ∧ l = 2) ∨ (m = 1 ∧ l = 3) ∨ (m = 2 ∧ l = 2) ∨ (m = 2 ∧ l = 3) ∨ (m = 3 ∧ l = 3) by omega with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      · exact a.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      · exact a.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      · exact a.1.1.1.1.1.1.1.1.1.1.1.1.2
      · exact a.1.1.1.1.1.1.1.1.1.1.1.2
      · exact a.1.1.1.1.1.1.1.1.1.1.2
    · rcases show (m = 1 ∧ l = 1) ∨ (m = 1 ∧ l = 2) ∨ (m = 1 ∧ l = 3) ∨ (m = 1 ∧ l = 4) ∨
        (m = 2 ∧ l = 2) ∨ (m = 2 ∧ l = 3) ∨ (m = 2 ∧ l = 4) ∨ (m = 3 ∧ l = 3) ∨ (m = 3 ∧ l = 4) ∨ (m = 4 ∧ l = 4) by omega with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact a.1.1.1.1.1.1.1.1.1.2
      · exact a.1.1.1.1.1.1.1.1.2
      · exact a.1.1.1.1.1.1.1.2
      · exact a.1.1.1.1.1.1.2
      · exact a.1.1.1.1.1.2
      · exact a.1.1.1.1.2
      · exact a.1.1.1.2
      · exact a.1.1.2
      · exact a.1.2
      · exact a.2
  exact É5 v k o f s 16 _ _ _ _ t t t t b.ge e.le b.ge e.le x
    (b.le.trans r) (p.trans e.ge) (b.le.trans n) (j.trans e.ge) y z B w i

lemma Ô6 {m c p:ℝ} (a:c≠0) (b:1-m*c≠0) :
  m*p/2=m*c*(1-m*c)*(p/(2*c*(1-m*c))):=by
 field_simp[a,b]
lemma 𝔢 {n k q : ℕ} (hk : 2 ≤ k) (hq : q = 2 ∨ q = 3 ∨ q = 4) (F : q * k < n) (D : n < (q + 1) * k)
    (f : E k →ₗᵢ[ℝ] E n)
    (O : ∀ m, q * k ≤ m → m ≤ (q + 1) * k → ∀ g : E k →ₗᵢ[ℝ] E m, Þ g / Ü m k ≤ Þ f / Ü n k)
    (hIH : 2 < k → ∀ N, 2 * (k - 2) ≤ N → ∀ g : E (k - 2) →ₗᵢ[ℝ] E N, sectionVolume g ≤ balancedVolume N (k - 2)) :
    Þ f ≤ Ü n k ∧ (Þ f = Ü n k → IsBalanced k f.toLinearMap.range) := by
  have J : 1 ≤ k := by omega
  have hq2 : 2 ≤ q := by rcases hq with rfl | rfl | rfl <;> omega
  have hq1 : 1 ≤ q := by omega
  have hkn : k ≤ n := by nlinarith
  have hQ : (0 : ℝ) < (q : ℕ) := ø.mpr hq1
  have hR : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have s0 := Š J hkn; have vZ := ϻ f
  have hV_ge : Ü n k ≤ Þ f := by
    obtain ⟨g0, _, hg0⟩ := 𝔑 J hkn
    have v := (𝒮 s0).mp (O n F.le D.le g0)
    have h2 : Þ g0 = Ü n k := by unfold Þ; rw [hg0, Ũ, ş s0.le]
    linarith
  have wW : ∀ g : E k →ₗᵢ[ℝ] E n, sectionVolume g ≤ sectionVolume f := λ g => by
    rw [← ū g, ← ū f]; exact ŋ ((𝒮 s0).mp (O n F.le D.le g))
  have G := 𝔘 J hq2 F D f O
  let c : Fin n → ℝ := λ i => ‖Â f i‖ ^ 2
  have p : ∀ i, 0 < c i := λ i => ġ (by positivity) (G i).1
  have zB : ∀ i, c i < 1 := λ i => π (G i).2 (by linarith [Ĩ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hq2 : (2 : ℝ) ≤ q)])
  have vU : ∀ i, Â f i ≠ 0 := λ i h => by have := p i; dsimp only [c] at this; rw [h, ὓ, Τ Ν] at this; linarith
  let u : Fin n → E k := λ i => ‖Â f i‖⁻¹ • Â f i
  have vP : ∀ i, ‖u i‖ = 1 := λ i => by dsimp only [u]; rw [ţ, ã, à (ď.mpr (Ĕ.mpr (vU i))), ϒ (Ĕ.mpr (vU i)).ne']
  have hpar_c : ∀ i j, ⟪u i, u j⟫ ^ 2 = 1 → c j = c i := λ i j v => by
    by_cases hij : i = j
    · subst hij; rfl
    · have r : ⟪Â f i, Â f j⟫ ^ 2 = c i * c j := by
        have hri : Â f i = ‖Â f i‖ • u i := by dsimp only [u]; rw [Ķ, Ϩ (Ĕ.mpr (vU i)).ne', Ű]
        have hrj : Â f j = ‖Â f j‖ • u j := by dsimp only [u]; rw [Ķ, Ϩ (Ĕ.mpr (vU j)).ne', Ű]
        rw [hri, hrj, ö, Ē, ô, ô, v, ç]
      have h1' := ϴ f wW i j hij (zB i); have h2' := ϴ f wW j i (ϑ hij) (zB j); rw [Ċ] at h2'
      dsimp only [c] at r ⊢; linarith
  obtain ⟨M, C, rep, b0, hCne, ĉ, hU, hb0, hCiff⟩ := 𝕕 u vP
  let b : Fin M → ℝ := λ α => c (rep α)
  let a : Fin M → E k := λ α => u (rep α)
  let d : Fin M → ℝ := λ α => ((C α).card : ℝ) * b α
  let W : Fin M → ℝ := λ α => 1 / (2 * Ã (b α))
  have K : ∀ α, 0 < d α := λ α => Ý (ø.mpr (hCne α).1.card_pos) (p (rep α))
  have hrC : ∀ α, 0 < W α := λ α => î 𝓋 (Ý ř (ä.mpr (p (rep α))))
  have Z : ∀ α i, i ∈ C α → ‖Â f i‖ ^ 2 = b α ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Â f i = (s * Ã (b α)) • a α := λ α i hi => by
    have hp := (hCiff α i).mp hi; have Y := hpar_c (rep α) i hp
    refine ⟨Y, ⟪u (rep α), u i⟫, Å4.mp hp, ?_⟩
    have hr : Â f i = Ã (b α) • u i := by
      rw [show b α = c i from Y.symm]; dsimp only [u, c]; rw [ἕ (Č _), Ķ, Ϩ (Ĕ.mpr (vU i)).ne', Ű]
    conv_lhs => rw [hr, ⅆ (vP _) (vP _) hp]
    rw [Ķ, ú]
  have yK : Ĥ d a := ⟨K, λ α => vP (rep α), by
    rw [← Ἤ f, ← hU, 𝓶 ĉ]; unfold í
    refine Ê rfl λ α _ => ?_
    have ht : ∀ i ∈ C α, ß (Â f i) = b α • ß (a α) := λ i hi => by
      obtain ⟨_, s, hs, hr⟩ := Z α i hi
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      ext r' s'; simp only [ß, Ŏ, Ι, ó, hr, υ]
      linear_combination (a α r' * a α s') * (Ã (b α) ^ 2 * hs2 + ò (p (rep α)).le)
    rw [Ê rfl ht, ψ, ← Nat.cast_smul_eq_nsmul ℝ, Ķ]; simp only [d, ç]⟩
  have y : {x : E k | ∀ α : Fin M, |⟪a α, x⟫| ≤ W α} = f ⁻¹' cube n := by
    rw [Ϙ]; ext x; simp only [ŉ]; constructor
    · intro h i; obtain ⟨_, s, hs, hr⟩ := Z (b0 i) i ((hb0 i (b0 i)).mp rfl)
      rw [hr, ö, ă, ă, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, þ, à (ä.mpr (p _))]
      have := á (h (b0 i)) (ä.mpr (p (rep (b0 i)))).le
      rwa [show Ã (b (b0 i)) * W (b0 i) = 1 / 2 by dsimp only [W, b]; field_simp [(ä.mpr (p (rep (b0 i)))).ne']] at this
    · intro h α; obtain ⟨_, s, hs, hr⟩ := Z α (rep α) (hCne α).2; have hri := h (rep α)
      rw [hr, ö, ă, ă, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, þ, à (ä.mpr (p _))] at hri
      dsimp only [W]; rw [ἆ (Ý ř (ä.mpr (p _)))]; linarith
  let B := ∏ i : Fin n, c i ^ (-c i / 2)
  have wS : 0 < B := ϲ λ i _ => Ļ (p i) _
  have w : ∏ α : Fin M, (2 * W α) ^ d α = B := by
    dsimp only [B]; rw [← hU, Ô3 ĉ]; refine ἑ rfl λ α _ => ?_
    rw [show 2 * W α = b α ^ (-(1 / 2 : ℝ)) by
      dsimp only [W]; rw [show 2 * (1 / (2 * Ã (b α))) = (Ã (b α))⁻¹ by field_simp [(ä.mpr (p _)).ne'],
        Ἐ, ← Ξ (p _).le],
      ← Ŭ (p _).le, ἑ rfl (g := λ _ => b α ^ (-b α / 2)) λ i hi => by dsimp only [c]; rw [(Z α i hi).1],
      ᾂ, ← ἶ, ← Ŭ (p _).le]
    congr 1; dsimp only [d]; ring
  have xO : n / k = q := by have := (ϳ (by omega)).mpr F.le; have := (ἳ (by omega)).mpr D; omega
  have hmod : n % k = n - q * k := by have := Μ n k; rw [xO, ú k q] at this; omega
  have hlogBW : Æ (B / Ü n k) = ∑ α : Fin M, ((C α).card : ℝ) * ĭ q (b α) / 2 := by
    have h2 := 𝔡 J hq1 F.le D c p (Ὥ f)
    rw [show Ã (((q : ℝ) ^ (k - (n - q * k))) * (((q + 1 : ℕ) : ℝ) ^ (n - q * k))) = Ü n k by unfold Ü; rw [xO, hmod],
      ← ᾡ wS.ne' s0.ne', ← hU, 𝓶 ĉ] at h2
    simp_rw [show ∀ α, ∑ i ∈ C α, ĭ q (c i) = ((C α).card : ℝ) * ĭ q (b α) from λ α => by
      rw [Ê rfl λ i hi => ī (ĭ q) (Z α i hi).1, ψ, ἀ]] at h2
    rw [← Ò.sum_div]; linarith
  have l : ∀ α, d α = 1 → (C α).card = q ∨ (C α).card = q + 1 := λ α v => by
    have hge : q ≤ (C α).card := by
      have := á (á (G (rep α)).2 (ļ (C α).card)) hQ.le
      rw [show ((C α).card : ℝ) * b α = 1 from v, ç, show (q : ℝ) * (((C α).card : ℝ) * (1 / (q : ℝ))) = ((C α).card : ℝ) by rw [ΰ, ħ hQ.ne', ç]] at this
      exact_mod_cast this
    have hle : (C α).card ≤ q + 1 := by
      have := á (á (G (rep α)).1 (ļ (C α).card)) hR.le
      rw [show ((C α).card : ℝ) * b α = 1 from v, ç, show ((q + 1 : ℕ) : ℝ) * (((C α).card : ℝ) * (1 / ((q + 1 : ℕ) : ℝ))) = ((C α).card : ℝ) by rw [ΰ, ħ hR.ne', ç]] at this
      exact_mod_cast this
    omega
  let V : Fin M → Fin M → ℝ := λ α β => d α * d β * ⟪a α, a β⟫ ^ 2
  let X : Fin M → ℝ := λ α => if d α < 1 then Ġ q (C α).card (b α) else 0
  have h51 : Æ (B / Ü n k) = ∑ α : Fin M, ∑ β ∈ Ç.filter (λ β : Fin M => α < β), V α β * (X α + X β) := by
    have hrow : ∀ α, ((C α).card : ℝ) * ĭ q (b α) / 2 = ∑ β ∈ Ç.erase α, V α β * X α := λ α => by
      rcases lt_or_eq_of_le (Î9 yK α) with e | o
      · dsimp only [X]; rw [ğ e, ← ĳ, Ŵ yK α]; unfold Ġ; dsimp only [d]
        exact Ô6 (p (rep α)).ne' (by dsimp only [d] at e; linarith)
      · dsimp only [X]; rw [Đ (đ.mpr o.ge)]; simp only [Ď, 𝕷]
        have hb := Ὂ hq1 (G (rep α)).1 (G (rep α)).2
        have hpsi : ĭ q (b α) = 0 := by
          rcases l α o with hm | hm
          · dsimp only [d] at o; rw [hm] at o; rw [show 1 - (q : ℝ) * b α = 0 by linarith, Ϣ, Ď] at hb; linarith
          · dsimp only [d] at o; rw [hm] at o; rw [show ((q + 1 : ℕ) : ℝ) * b α - 1 = 0 by linarith, Ď, Ď] at hb; linarith
        rw [hpsi, Ď, Ἁ]
    rw [hlogBW]; simp_rw [hrow]; rw [ℿ]
    exact Ê rfl λ α _ => Ê rfl λ β _ => by dsimp only [V]; rw [Ċ (a β)]; ring
  have P : ∀ α β : Fin M, α ≠ β → ⟪a α, a β⟫ = 0 := by
    by_contra hnot; push Not at hnot; obtain ⟨α1, β1, hne1, hip1⟩ := hnot
    obtain ⟨α0, β0, hlt0, hip0⟩ : ∃ α0 β0 : Fin M, α0 < β0 ∧ ⟪a α0, a β0⟫ ≠ 0 := by
      rcases 𝔳 hne1 with h | h; exact ⟨α1, β1, h, hip1⟩; exact ⟨β1, α1, h, by rwa [Ċ]⟩
    have xX : ∀ α β : Fin M, α < β → ⟪a α, a β⟫ ≠ 0 → X α + X β < ń (d α) (d β) (⟪a α, a β⟫ ^ 2) := λ α β e r => by
      have U : ∀ γ δ : Fin M, γ ≠ δ → ⟪a γ, a δ⟫ ≠ 0 → d γ < 1 ∧ (C γ).card ≤ q := λ γ δ hne' z => by
        have hw : 0 < V γ δ := Ý (Ý (K γ) (K δ)) (Å5 z)
        have hle := Ἧ (f := λ η => V γ η) (λ η _ => Ð (Ð (K γ).le (K η).le) (Í _)) (Η.mpr ⟨hne'.symm, Û δ⟩)
        have ha1 : d γ < 1 := by nlinarith [Ŵ yK γ, K γ]
        have h2 := ἱ (π (á (G (rep γ)).1 (ļ _)) ha1) hR
        rw [ç, show ((q + 1 : ℕ) : ℝ) * (((C γ).card : ℝ) * (1 / ((q + 1 : ℕ) : ℝ))) = ((C γ).card : ℝ) by rw [ΰ, ħ hR.ne', ç]] at h2
        have h3 : (C γ).card < q + 1 := by exact_mod_cast h2
        exact ⟨ha1, by omega⟩
      obtain ⟨haα, T⟩ := U α β e.ne r
      obtain ⟨haβ, S⟩ := U β α e.ne' (by rwa [Ċ])
      have hs1 : ⟪a α, a β⟫ ^ 2 < 1 := ē
        (by have h := ϯ (a α) (a β); rw [vP, vP, ç] at h; nlinarith [ü ⟪a α, a β⟫, ê ⟪a α, a β⟫])
        λ he => 𝒹.mp (ĉ (Û α) (Û β) e.ne) ((hCiff α (rep β)).mpr he) (hCne β).2
      let t : ℝ := if 0 < ⟪a α, a β⟫ then 1 else -1
      have R : t = 1 ∨ t = -1 := by dsimp only [t]; split_ifs <;> simp
      let I : E k := t • a β
      have hu₂ : ‖I‖ = 1 := by dsimp only [I]; rw [ţ, ã, show |t| = 1 by rcases R with h | h <;> rw [h] <;> norm_num, þ, vP]
      have H : ⟪a α, I⟫ = |⟪a α, a β⟫| := by
        dsimp only [I, t]; rw [Ē]; split_ifs with h
        · rw [þ, à h]
        · rw [𝔶, ϫ (ē (đ.mp h) r)]
      have hρ0 : 0 < ⟪a α, I⟫ := by rw [H]; exact abs_pos.mpr r
      have hρsq : ⟪a α, I⟫ ^ 2 = ⟪a α, a β⟫ ^ 2 := by rw [H, ü]
      have hρ1 : ⟪a α, I⟫ < 1 := by nlinarith
      have hCβ2 : ∀ i ∈ C β, ‖Â f i‖ ^ 2 = b β ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Â f i = (s * Ã (b β)) • I := λ i hi => by
        obtain ⟨v, s, hs, hr⟩ := Z β i hi
        refine ⟨v, s * t, by rcases hs with rfl | rfl <;> rcases R with h | h <;> rw [h] <;> norm_num, ?_⟩
        dsimp only [I]; rw [Ķ, hr]; congr 1; rcases R with h | h <;> rw [h] <;> ring
      have wF := Ð6 yK e.ne hs1; rw [← hρsq] at wF
      have h41 : |b α - b β| ≤ b α * b β * (1 - ⟪a α, I⟫ ^ 2) := by
        have hne : rep α ≠ rep β := λ h => 𝒹.mp (ĉ (Û α) (Û β) e.ne) (hCne α).2 (h ▸ (hCne β).2)
        have v := ϴ f wW (rep α) (rep β) hne (zB _); have h2 := ϴ f wW (rep β) (rep α) hne.symm (zB _)
        obtain ⟨_, s1, hs1', hr1⟩ := Z α (rep α) (hCne α).2; obtain ⟨_, s2, hs2', hr2⟩ := hCβ2 (rep β) (hCne β).2
        have z : ⟪Â f (rep α), Â f (rep β)⟫ ^ 2 = b α * b β * ⟪a α, I⟫ ^ 2 := by
          rw [hr1, hr2, ö, Ē, ô, ô, ô, ô,
            show s1 ^ 2 = 1 by rcases hs1' with rfl | rfl <;> norm_num, show s2 ^ 2 = 1 by rcases hs2' with rfl | rfl <;> norm_num,
            ò (p _).le, ò (p _).le]; ring
        rw [z] at v; rw [Ċ, z] at h2; rw [Ħ]; constructor <;> nlinarith
      have h55 := Ê0 hk hq2 F D f wW hV_ge G hIH (hCne α).1 (hCne β).1 (ĉ (Û α) (Û β) e.ne) T S (vP _) hu₂ (Z α) hCβ2 hρ0 hρ1
      dsimp only [X]; rw [ğ haα, ğ haβ, ← hρsq]
      exact Ñ4 hq (hCne α).1.card_pos T (hCne β).1.card_pos S (G _).1 (G _).2 (G _).1 (G _).2 hρ0 hρ1 wF h41 h55
    have A : ∀ α β, α < β → V α β * (X α + X β) ≤ V α β * ń (d α) (d β) (⟪a α, a β⟫ ^ 2) := λ α β e => by
      by_cases r : ⟪a α, a β⟫ = 0
      · dsimp only [V]; rw [r, Τ Ν, Ď, Ϣ, Ϣ]
      · exact á (xX α β e r).le (Ð (Ð (K α).le (K β).le) (Í _))
    have L : Æ (B / Ü n k) < ∑ α : Fin M, ∑ β ∈ Ç.filter (λ β : Fin M => α < β), V α β * ń (d α) (d β) (⟪a α, a β⟫ ^ 2) := by
      rw [h51]
      exact 𝖍 (λ α _ => ċ λ β hβ => A α β (â.mp hβ).2)
        ⟨α0, Û _, 𝖍 (λ β hβ => A α0 β (â.mp hβ).2)
          ⟨β0, â.mpr ⟨Û _, hlt0⟩, ἱ (xX α0 β0 hlt0 hip0) (Ý (Ý (K α0) (K β0)) (Å5 hip0))⟩⟩
    have hth := (𝒬 yK W hrC).1; rw [y, w] at hth
    have hdiv := (Real.log_lt_log_iff (î wS s0) (î wS vZ)).mp (ġ L hth)
    rw [div_lt_div_iff₀ s0 vZ] at hdiv; nlinarith
  have haC1 : ∀ α, d α = 1 := λ α => by
    have h := Ŵ yK α; rw [ϥ λ β hβ => by rw [P α β (Η.mp hβ).1.symm, Τ Ν, Ď]] at h
    linarith [(𝓍.mp h.symm).resolve_left (K α).ne']
  have yF : ∀ i : Fin n, ‖Â f i‖ ^ 2 = 1 / ((n / k : ℕ) : ℝ) ∨ ‖Â f i‖ ^ 2 = 1 / ((n / k + 1 : ℕ) : ℝ) := λ i => by
    have Y := (Z (b0 i) i ((hb0 i (b0 i)).mp rfl)).1; have v := haC1 (b0 i); rw [xO, Y]
    rcases l (b0 i) v with hm | hm
    · left; dsimp only [d] at v; rw [hm] at v; field_simp [hQ.ne']; linarith
    · right; dsimp only [d] at v; rw [hm] at v; field_simp [hR.ne']; linarith
  have zJ : B = Ü n k := by
    have h0 : Æ (B / Ü n k) = 0 := by rw [h51]; exact ϥ λ α _ => ϥ λ β hβ => by dsimp only [V]; rw [P α β (â.mp hβ).2.ne, Τ Ν, Ď, Ϣ]
    have := ī Á h0; rw [ℭ (î wS s0), ᾓ] at this; exact (Æ1 s0.ne').mp this
  have hVf_le : Þ f ≤ B := by obtain ⟨_, hVB, _, hopen, _⟩ := ⅎ yK W hrC; unfold Þ sectionVolume; rw [← y, ← hopen, ← w]; exact hVB
  exact ⟨by linarith, λ heq => ℽ J hkn f yF (by rw [← ū f, heq, ← zJ])⟩
theorem Ø1 :
  ∀ (k:ℕ),1 ≤ k→∀ (n:ℕ),2*k ≤ n →
   ∀ f:E k →ₗᵢ[ℝ] E n,
    ð f ≤ ŝ n k ∧
    (ð f=ŝ n k↔Ἷ k f.toLinearMap.range):=by
 intro k
 induction k using Nat.strong_induction_on with
 | h k ih =>
  intro B n h2k f
  by_cases Z:k=1
  ·subst Z
   exact Ï5 (by omega) f
  ·have V:2 ≤ k:=by omega
   have U:k ≤ n:=by omega
   obtain ⟨q,x⟩:∃ q,q=n/k:=⟨n/k,rfl⟩
   have hq2:2 ≤ q:=by rw[x];exact (ϳ (by omega)).mpr (by omega)
   have T:1 ≤ q:=by omega
   have z:q*k ≤ n:=by rw[x];exact Nat.div_mul_le_self n k
   have r:n<(q+1)*k:=by
    rw[x,add_mul,þ];exact Nat.lt_div_mul_add (a:=n) (b:=k) (by omega)
   have F:2< k→∀ (N:ℕ),2*(k-2) ≤ N→∀ g:E (k-2) →ₗᵢ[ℝ] E N,
     ð g ≤ ŝ N (k-2):=λ hkgt N hN g =>
    (ih (k-2) (by omega) (by omega) N hN g).1
   let K:Ò ℕ:=Ò.Icc (q*k) ((q+1)*k)
   have H:K.Nonempty:=⟨n,𝓢.mpr ⟨z,r.le⟩⟩
   let o:ℕ→ℝ:=λ m =>
    if hm:q*k ≤  m then
     Þ (ᾐ (ῒ B (by nlinarith:k ≤  m)))/Ü m k
    else 0
   obtain ⟨I,e,v⟩:=Ò.exists_max_image K o H
   have i:q*k ≤ I:=(𝓢.mp e).1
   have y:I ≤ (q+1)*k:=(𝓢.mp e).2
   let d:E k →ₗᵢ[ℝ] E I:=ᾐ (ῒ B (by nlinarith:k ≤ I))
   have yV:∀ (m:ℕ),q*k ≤  m→ m ≤ (q+1)*k→∀ g:E k →ₗᵢ[ℝ] E m,
     Þ g/Ü m k ≤ Þ d/Ü I k:=by
    intro m l u g
    have M:m∈K:=𝓢.mpr ⟨l,u⟩
    have S:o m ≤  o I:=v m M
    simp only[o,l,i,↓reduceDIte] at S
    have P:Þ g ≤ Þ (ᾐ (ῒ B (by nlinarith:k ≤  m))):=by
     have R:=Ὺ (ῒ B (by nlinarith:k ≤  m)) g
     exact ἷ (ἔ _).ne R
    have J:0<Ü m k:=Š B (by nlinarith)
    exact ĸ (ϰ P J.le) S
   have C:Þ d ≤ Ü I k:=by
    by_cases j:I=q*k
    ·subst j
     have xK:=(𝒟 B T d).1
     have X:0<Ü (q*k) k:=Š B (by nlinarith)
     have S:=ἷ (by rw[Ũ];exact ϋ) xK
     rwa[Ũ,ş X.le] at S
    ·by_cases G:I=(q+1)*k
     ·subst G
      have xK:=(𝒟 B (by omega:1 ≤ q+1) d).1
      have X:0<Ü ((q+1)*k) k:=Š B (by nlinarith)
      have S:=ἷ (by rw[Ũ];exact ϋ) xK
      rwa[Ũ,ş X.le] at S
     ·have c:q*k< I:=ē i (ϑ j)
      have D:I<(q+1)*k:=ē y G
      by_cases O:5 ≤ q
      ·exact (𝔣 B O c D d yV).1
      ·have A:q=2∨q=3∨q=4:=by omega
       exact (𝔢 V A c D d yV F).1
   have s:∀ (m:ℕ),q*k ≤  m→ m ≤ (q+1)*k→∀ g:E k →ₗᵢ[ℝ] E m,
     Þ g/Ü m k ≤ 1:=λ m l u g=>by
    have t:0<Ü I k:=Š B (by nlinarith)
    exact ĸ (yV m l u g) ((Ὰ t).mpr C)
   have Y:0<Ü n k:=Š B U
   have L:Þ f ≤ Ü n k :=
    (Ὰ Y).mp (s n z r.le f)
   have zF:ð f ≤ ŝ n k:=by
    rw[←ū f,Ũ];exact ŋ L
   refine ⟨zF,⟨λ W=>?_,ὖ B U f⟩⟩
   by_cases j:n=q*k
   ·subst j
    exact (𝒟 B T f).2.mp W
   ·have c:q*k< n:=ē z (ϑ j)
    have p:Þ f=Ü n k:=by
     unfold Þ;rw[W,Ũ,ş Y.le]
    have w:∀ (m:ℕ),q*k ≤  m→ m ≤ (q+1)*k→∀ g:E k →ₗᵢ[ℝ] E m,
      Þ g/Ü m k ≤ Þ f/Ü n k:=λ m l u g=>by
     rw[p,ὃ Y.ne'];exact s m l u g
    by_cases O:5 ≤ q
    ·exact (𝔣 B O c r f w).2 p
    ·have A:q=2∨q=3∨q=4:=by omega
     exact (𝔢 V A c r f w F).2 p
lemma 𝓒 {t:ℝ} (b:t≠0) :
  |Ñ (Ä*t)| ≤ (Ä * |t|)⁻¹:=by
 have a :=ό Ĳ b
 rw[Ϛ a,𝔁,ă,à Ğ,Å2]
 exact Å3 (by positivity) (Real.abs_sin_le_one _)
lemma ξ {p:ℝ} (l:1< p) :
  Ø (λ t:ℝ=>|Ñ (Ä*t)|^p):=by
 have b:Ó (λ t:ℝ=>|Ñ (Ä*t)|^p) :=
  ((ῥ.comp (Ö.mul ù)).abs).rpow_const λ _=>ϐ (by linarith)
 rw[←integrableOn_univ]
 have d:(Ć:Set ℝ)=ï (-1:ℝ) 1∪(ἧ (-1:ℝ)∪ł (1:ℝ)):=by
  ext x;simp only[Á1,𝖋,ℼ,𝖅,𝓖,true_iff]
  by_cases e:x < -1
  ·exact ϐ (Ž e)
  ·by_cases k:1< x
   ·exact ϐ (ϐ k)
   ·exact Ž ⟨by linarith,by linarith⟩
 rw[d,integrableOn_union,integrableOn_union]
 have c:ℨ (λ t:ℝ=>|Ñ (Ä*t)|^p) (ł (1:ℝ)):=by
  refine ((Ó6 (by linarith:-p < -1) ϭ).const_mul (Ä^(-p))).mono'
   b.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem ἠ] with t ht
  have j:(1:ℝ)< t:=ht
  have a:0< t:=ὡ ϭ j
  rw[Real.norm_of_nonneg (Ϝ (ê _) _)]
  have e:=𝓒 a.ne'
  rw[à a] at e
  calc
   |Ñ (Ä*t)|^p
    ≤ ((Ä*t)⁻¹)^p:=Ϸ (ê _) e (by linarith)
   _=Ä^(-p)*t^(-p):=by
     rw[𝓎,À1 (Ϯ.mpr Ğ.le) (Ϯ.mpr a.le),
      Ὁ Ğ.le,Ὁ a.le,Ξ Ğ.le,Ξ a.le]
 have h:ℨ (λ t:ℝ=>|Ñ (Ä*t)|^p) (ἧ (-1:ℝ)):=by
  have i:=(𝖑 (É:Ĉ ℝ))
  have g:Neg.neg ⁻¹' ἧ (-1:ℝ)=ł (1:ℝ):=by ext x;simp
  have e:=(i.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding (s:=ἧ (-1:ℝ))
   (f:=λ t:ℝ=>|Ñ (Ä*t)|^p)).mp
  rw[g] at e
  exact e (c.congr_fun (λ t _=>by simp[Ό]) ἠ)
 exact ⟨b.continuousOn.integrableOn_Icc,h,c⟩
lemma 𝒪 {p:ℝ} (g:1< p) :
  ∫ t:ℝ,|Ñ (Ä*t)|^p =
   (∫ t in ï (-1:ℝ) 1,|Ñ (Ä*t)|^p) +
   2*∫ t in ł (1:ℝ),|Ñ (Ä*t)|^p:=by
 have a:=ξ g
 rw[←integral_add_compl Ἑ a]
 congr 1
 have b:(ï (-1:ℝ) 1)ᶜ=ἧ (-1:ℝ)∪ł (1:ℝ):=by
  ext x;simp only[Set.mem_compl_iff,ℼ,𝖋,𝖅,𝓖,𝔴,not_le]
 have h:ά (ἧ (-1:ℝ)) (ł (1:ℝ)) :=
  Ö7.mpr λ x i f=>by linarith [𝖅.mp i,𝓖.mp f]
 rw[b,𝓬 h ἠ a.integrableOn a.integrableOn]
 have c:∫ t in ἧ (-1:ℝ),|Ñ (Ä*t)|^p =
   ∫ t in ł (1:ℝ),|Ñ (Ä*t)|^p:=by
  have e:=(𝖑 (É:Ĉ ℝ))
  have d:Neg.neg ⁻¹' ἧ (-1:ℝ)=ł (1:ℝ):=by ext x;simp
  rw[←e.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding,d]
  exact 𝔅 ἠ λ t _=>by simp[ῲ,Ό]
 rw[c];ring
lemma É8 {p:ℝ} (g:1< p) :
  ∫ t in ł (1:ℝ),|Ñ (Ä*t)|^p ≤ 1/((p-1)*Ä^p):=by
 have c:=(ξ g).integrableOn (s:=ł (1:ℝ))
 have b:ℨ (λ t:ℝ=>Ä^(-p)*t^(-p)) (ł (1:ℝ)) :=
  (Ó6 (by linarith:-p < -1) ϭ).const_mul _
 have d:∫ t in ł (1:ℝ),|Ñ (Ä*t)|^p ≤
   ∫ t in ł (1:ℝ),Ä^(-p)*t^(-p):=by
  refine Ώ c b ἠ λ t f=>?_
  have a:0< t:=ὡ ϭ f
  have e:=𝓒 a.ne'
  rw[à a] at e
  calc
   |Ñ (Ä*t)|^p
    ≤ ((Ä*t)⁻¹)^p:=Ϸ (ê _) e (by linarith)
   _=Ä^(-p)*t^(-p):=by
     rw[𝓎,À1 (Ϯ.mpr Ğ.le) (Ϯ.mpr a.le),
      Ὁ Ğ.le,Ὁ a.le,Ξ Ğ.le,Ξ a.le]
 rw[ć,integral_Ioi_rpow_of_lt (by linarith:-p < -1) ϭ,Ç1] at d
 have h:Ä^(-p)*(-1/(-p+1))=1/((p-1)*Ä^p):=by
  rw[Ξ Ğ.le]
  field_simp[(Ļ Ğ p).ne',(by linarith:p-1≠0),(by linarith:-p+1≠0)]
  ring
 linarith
lemma 𝕟 : ∫ t : ℝ, (Ñ (Ä * t)) ^ 2 = 1 := by
  let d : ℝ → ℂ := λ x => ((max (0 : ℝ) (1 - |x|) : ℝ) : ℂ)
  have l : Ó d := Ò1.comp (Ö.max (Ö.sub ϵ))
  have p : Ø d := l.integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) λ x g => by
      simp only [Function.mem_support, d, ne_eq, Β.ofReal_eq_zero] at g
      by_contra h
      have k : 1 ≤ |x| := by
        rw [ℼ, 𝔴, not_le, not_le] at h
        rcases h with h | h
        · rw [ϫ (by linarith)]; linarith
        · rw [à (by linarith)]; linarith
      exact g (ὐ (by linarith))
  have r : ∀ t : ℝ, 𝓕 d t = (((Ñ (Ä * t)) ^ 2 : ℝ) : ℂ) := λ t => by
    rw [Real.fourier_eq', ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ï (-1 : ℝ) 1) λ x g => by
      have k : 1 ≤ |x| := by
        rw [ℼ, 𝔴, not_le, not_le] at g
        rcases g with h | h
        · rw [ϫ (by linarith)]; linarith
        · rw [à (by linarith)]; linarith
      simp [d, ὐ (by linarith : 1 - |x| ≤ 0)],
      ῄ, ← Ἠ (by norm_num : (-1 : ℝ) ≤ 1)]
    have w : ∀ x ∈ Í1 (-1 : ℝ) 1, Ū (↑(-2 * Ä * ⟪x, t⟫) * Ĵ) • d x =
        Ū (↑(-2 * Ä * x * t) * Ĵ) * ((1 - |x| : ℝ) : ℂ) := λ x g => by
      rw [ℾ (by norm_num : (-1 : ℝ) ≤ 1)] at g
      simp only [d, ᾤ (by linarith [Ħ.mpr g] : 0 ≤ 1 - |x|), ó, Ō, Ů]
      congr 2; ring_nf
    rw [Ῠ w]
    rw [← 𝓿 ((by fun_prop : Ó _).intervalIntegrable (-1) 0)
      ((by fun_prop : Ó _).intervalIntegrable 0 1)]
    have u : ∫ x in (-1 : ℝ)..0, Ū (↑(-2 * Ä * x * t) * Ĵ) * ((1 - |x| : ℝ) : ℂ) =
        ∫ x in (0 : ℝ)..1, Ū (↑(2 * Ä * x * t) * Ĵ) * ((1 - x : ℝ) : ℂ) := by
      have k := 𝕬 (f := λ x : ℝ => Ū (↑(-2 * Ä * x * t) * Ĵ) * ((1 - |x| : ℝ) : ℂ)) (a := (0 : ℝ)) (b := 1)
      simp only [𝓲, 𝔮] at k
      rw [← k]; exact Ῠ λ x g => by
        rw [ℾ Ź] at g; rw [ą g.1]; congr 2; ring_nf
    have y : ∫ x in (0 : ℝ)..1, Ū (↑(-2 * Ä * x * t) * Ĵ) * ((1 - |x| : ℝ) : ℂ) =
        ∫ x in (0 : ℝ)..1, Ū (↑(-2 * Ä * x * t) * Ĵ) * ((1 - x : ℝ) : ℂ) :=
      Ῠ λ x g => by rw [ℾ Ź] at g; rw [ą g.1]
    rw [u, y, ← Í6 ((by fun_prop : Ó _).intervalIntegrable _ _)
      ((by fun_prop : Ó _).intervalIntegrable _ _)]
    have n : ∀ x : ℝ, Ū (↑(2 * Ä * x * t) * Ĵ) * ((1 - x : ℝ) : ℂ) +
        Ū (↑(-2 * Ä * x * t) * Ĵ) * ((1 - x : ℝ) : ℂ) =
        ((2 * (1 - x) * Ī (2 * Ä * x * t) : ℝ) : ℂ) := λ x => by
      have : (↑(-2 * Ä * x * t) : ℂ) = -↑(2 * Ä * x * t) := by push_cast; ring
      rw [Õ0, Õ0, this, Β.cos_neg, Β.sin_neg]
      push_cast; ring
    simp_rw [n, intervalIntegral.integral_ofReal]; congr 1
    by_cases o : t = 0
    · subst o; simp only [Ď, Æ6, ç, Ò5, İ]
      rw [Ᾰ (f := λ x : ℝ => 2 * x - x ^ 2)
        (λ x _ => (((ÿ x).const_mul 2).sub (Χ 2 x)).congr_deriv (by ring))
        ((by fun_prop : Ó _).intervalIntegrable _ _)]; norm_num
    · set c : ℝ := 2 * Ä * t
      have q : c ≠ 0 := ό (ό Ν Ĳ) o
      rw [Ᾰ
        (f := λ x : ℝ => 2 * (1 - x) * Ő (c * x) / c - 2 * Ī (c * x) / c ^ 2)
        (λ x _ => by
          have m : Õ (λ s : ℝ => c * s) c x := ((ÿ x).const_mul c).congr_deriv (by ring)
          have k : Õ (λ s : ℝ => 2 * (1 - s)) (-2) x :=
            (((ě x (1 : ℝ)).sub (ÿ x)).const_mul 2).congr_deriv (by ring)
          exact (((k.mul m.sin).div_const c).sub ((m.cos.const_mul 2).div_const (c ^ 2))).congr_deriv
            (by rw [show c * x = 2 * Ä * x * t by dsimp only [c]; ring]; field_simp [q]; ring))
        ((by fun_prop : Ó _).intervalIntegrable _ _)]
      rw [Ϛ (ό Ĳ o)]
      have z : 1 - Ī c = 2 * Ő (Ä * t) ^ 2 := by
        rw [show c = 2 * (Ä * t) by dsimp only [c]; ring, 𝖕, À7]; ring
      simp only [Ż, Ď, Ϣ, Ἁ, Υ, ç, Real.sin_zero, Æ6]
      rw [show 0 - 2 * Ī c / c ^ 2 - (0 - 2 / c ^ 2) = 2 * (1 - Ī c) / c ^ 2 by ring, z]
      dsimp only [c]; field_simp [Ĳ, o]
  have j : Ø (λ t : ℝ => (Ñ (Ä * t)) ^ 2) :=
    (ξ (by norm_num : (1 : ℝ) < 2)).congr (Ú λ t => by simp [ü])
  have e := congr_fun (l.fourierInv_fourier_eq p (j.ofReal.congr (Ú λ t => (r t).symm))) 0
  rw [Õ7] at e
  simp only [inner_zero_right, Ď, Ó8, Ϣ, Ö0, Ű,
    r, d, ῳ, Υ, ᾤ Ź, Β.ofReal_one] at e
  have i := 𝓣.integral_comp_comm j
  change ∫ v : ℝ, ((Ñ (Ä * v) ^ 2 : ℝ) : ℂ) = ((∫ v : ℝ, Ñ (Ä * v) ^ 2 : ℝ) : ℂ) at i
  rw [i] at e; exact Ò3 e
lemma Â6 {x : ℝ} (n : 0 ≤ x) (j : x ≤ Ä) : Ñ x ≤ Á (-(x ^ 2) / 6) := by
  rcases ś n with rfl | c; · simp
  rcases ś j with rfl | e; · rw [Ϛ Ĳ, Real.sin_pi, Ἁ]; positivity
  have p : ∀ t ∈ ï (0 : ℝ) Ä, 0 ≤ Ő t - t * Ī t := λ t d => by
    have f := Ά (a := 0) (b := Ä)
      (λ s _ => ((Ὢ s).sub ((ÿ s).mul (𝔓 s))).congr_deriv (by ring))
      (λ s hs => Ð hs.1.le (Â7 ⟨hs.1.le, hs.2.le⟩))
    simpa using f ⟨ĩ, Ğ.le⟩ d d.1
  have r : ∀ t ∈ ï (0 : ℝ) Ä, 3 * t * Ī t - 3 * Ő t + t ^ 2 * Ő t ≤ 0 := λ t d => by
    have q := 𝓓 (a := 0) (b := Ä) (f' := λ s => -s * (Ő s - s * Ī s))
      (λ s _ => (((((ÿ s).const_mul 3).mul (𝔓 s)).sub
        ((Ὢ s).const_mul 3)).add ((Χ 2 s).mul (Ὢ s))).congr_deriv
        (by norm_num; ring))
      (λ s hs => by nlinarith [p s (ᾇ hs), hs.1])
    simpa using q ⟨ĩ, Ğ.le⟩ d d.1
  let h : ℝ → ℝ := λ t => Æ (Ñ t) + t ^ 2 / 6
  have g : ∀ t ∈ Ĭ (0 : ℝ) Ä, Õ h ((3 * t * Ī t - 3 * Ő t + t ^ 2 * Ő t) / (3 * t * Ő t)) t := λ t d => by
    have k : 0 < Ő t := 𝕝 d.1 d.2
    have hs : Õ Ñ ((Ī t * t - Ő t) / t ^ 2) t :=
      (((Ὢ t).div (ÿ t) d.1.ne').congr_deriv (by ring)).congr_of_eventuallyEq
        (by filter_upwards [eventually_ne_nhds d.1.ne'] with s hs; exact Ϛ hs)
    exact ((hs.log (by rw [Ϛ d.1.ne']; exact (î k d.1).ne')).add ((Χ 2 t).div_const 6)).congr_deriv
      (by rw [Ϛ d.1.ne']; norm_num; field_simp [d.1.ne', k.ne']; ring)
  have i : 𝔷 h (Ĭ 0 Ä) := Δ (convex_Ioo 0 Ä)
    (λ t d => (g t d).continuousAt.continuousWithinAt)
    (λ t d => (g t (Ὠ d)).differentiableAt.differentiableWithinAt)
    (λ t d => by
      have f := Ὠ d; rw [(g t f).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (r t (ᾇ f))
        (by linarith [Ý f.1 (𝕝 f.1 f.2)]))
  have l : ῷ h 0 :=
    (ῥ.continuousAt.log (by simp)).add ((𝔃 2).div_const 6).continuousAt
  have m : h x ≤ 0 := by
    refine 𝔸 (show ñ h (𝓝[>] 0) (𝓝 0) from by
      simpa [h] using l.tendsto.mono_left ᾄ) ?_
    filter_upwards [ⅅ c] with t d
    exact i ⟨d.1, d.2.trans e⟩ ⟨c, e⟩ d.2.le
  have o : 0 < Ñ x := by rw [Ϛ c.ne']; exact î (𝕝 c e) c
  rw [← ℭ o]; exact ů.mpr (by dsimp only [h] at m; linarith)
lemma É6 (n : ℕ) :
    ∀ x ≥ 0,
      (0 : ℝ) ≤ (-1 : ℝ) ^ (n + 1) * (Ī x - ∑ k ∈ Ò.range (n + 1), (-1 : ℝ) ^ k * x ^ (2 * k) / (2 * k).factorial) ∧
      (0 : ℝ) ≤ (-1 : ℝ) ^ (n + 1) * (Ő x - ∑ k ∈ Ò.range (n + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial) := by
  have c : ∀ (f f' : ℝ → ℝ), (∀ t, Õ f (f' t) t) → f 0 = 0 → (∀ t ≥ 0, 0 ≤ f' t) → ∀ t ≥ 0, 0 ≤ f t :=
    λ f f' d l i t g => by
      have j := ⅉ (Ô0 0)
        (λ s _ => (d s).continuousAt.continuousWithinAt)
        (λ s _ => (d s).differentiableAt.differentiableWithinAt)
        (λ s hs => by rw [(d s).deriv]; exact i s (Ὠ hs))
      simpa [l] using j (Ã4.mpr ĩ) g g
  induction n with
  | zero =>
    have h : ∀ x ≥ 0, (0 : ℝ) ≤ (-1 : ℝ) ^ 1 * (Ī x - ∑ k ∈ Ò.range 1, (-1 : ℝ) ^ k * x ^ (2 * k) / (2 * k).factorial) :=
      λ x _ => by simp; linarith [Æ7 x]
    have hs : ∀ x ≥ 0, (0 : ℝ) ≤ (-1 : ℝ) ^ 1 * (Ő x - ∑ k ∈ Ò.range 1, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial) :=
      c _ (λ t => 1 - Ī t)
        (λ t => by
          have : Õ (λ x : ℝ => ∑ k ∈ Ò.range 1, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial) 1 t := by
            simpa using ÿ t
          exact (((Ὢ t).sub this).const_mul _).congr_deriv (by ring))
        (by simp) (λ t _ => by linarith [Æ7 t])
    exact λ x e => ⟨h x e, hs x e⟩
  | succ n ih =>
    have a : ∀ m t, Õ (λ x : ℝ => ∑ k ∈ Ò.range (m + 1), (-1 : ℝ) ^ k * x ^ (2 * k) / (2 * k).factorial)
        (-∑ k ∈ Ò.range m, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1).factorial) t := λ m t => by
      have d : Õ (λ x : ℝ => ∑ k ∈ Ò.range (m + 1), (-1 : ℝ) ^ k * x ^ (2 * k) / (2 * k).factorial)
          (∑ k ∈ Ò.range (m + 1), (-1 : ℝ) ^ k * ((2 * k : ℕ) * t ^ (2 * k - 1)) / (2 * k).factorial) t :=
        (Õ.fun_sum λ k _ => (((Χ (2 * k) t).const_mul _).div_const _)).congr_deriv (by
          refine Ê rfl λ k _ => ?_; ring)
      refine d.congr_deriv ?_
      rw [Ò.sum_range_succ']
      simp only [Nat.cast_zero, Ϣ, Ď, Ἁ, Ł, ← K]
      refine Ê rfl λ k _ => ?_
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Ã9, ὄ]
      push_cast; field_simp [Ä0]
    have b : ∀ m t, Õ (λ x : ℝ => ∑ k ∈ Ò.range m, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial)
        (∑ k ∈ Ò.range m, (-1 : ℝ) ^ k * t ^ (2 * k) / (2 * k).factorial) t := λ m t =>
      (Õ.fun_sum λ k _ => (((Χ (2 * k + 1) t).const_mul _).div_const _)).congr_deriv (by
        refine Ê rfl λ k _ => ?_
        rw [Ã9]; push_cast; field_simp [Ä0])
    have h : ∀ x ≥ 0, (0 : ℝ) ≤ (-1 : ℝ) ^ (n + 2) * (Ī x - ∑ k ∈ Ò.range (n + 2), (-1 : ℝ) ^ k * x ^ (2 * k) / (2 * k).factorial) :=
      c _ _
        (λ t => (((𝔓 t).sub (a (n + 1) t)).const_mul _).congr_deriv (by rw [ὄ]; ring))
        (by rw [Ò.sum_range_succ']; simp)
        (λ t g => (ih t g).2)
    have hs : ∀ x ≥ 0, (0 : ℝ) ≤ (-1 : ℝ) ^ (n + 2) * (Ő x - ∑ k ∈ Ò.range (n + 2), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial) :=
      c _ _
        (λ t => (((Ὢ t).sub (b (n + 2) t)).const_mul _).congr_deriv (by ring))
        (by simp)
        h
    exact λ x e => ⟨h x e, hs x e⟩
lemma 𝖉 : ∫ t in ï (-1 : ℝ) 1, (Ñ (Ä * t)) ^ 2 ≤ 181 / 200 := by
  have i : ∫ t in ï (-1 : ℝ) 1, (Ñ (Ä * t)) ^ 2 = 2 * ∫ t in (0 : ℝ)..1, (Ñ (Ä * t)) ^ 2 := by
    rw [ῄ, ← Ἠ (by norm_num : (-1 : ℝ) ≤ 1)]
    have o : Ó (λ t : ℝ => (Ñ (Ä * t)) ^ 2) := (ῥ.comp (Ö.mul ù)).pow 2
    rw [← 𝓿 (o.intervalIntegrable _ _) (o.intervalIntegrable _ _)]
    have m : ∫ t in (-1 : ℝ)..0, (Ñ (Ä * t)) ^ 2 = ∫ t in (0 : ℝ)..1, (Ñ (Ä * t)) ^ 2 := by
      have := 𝕬 (f := λ t : ℝ => (Ñ (Ä * t)) ^ 2) (a := (0 : ℝ)) (b := 1)
      simpa [ῲ, Ό] using this.symm
    rw [m]; ring
  rw [i]
  let P : ℝ → ℝ := λ t => ∑ k ∈ Ò.range 7, (-1 : ℝ) ^ k * 2 ^ (2 * k + 1) * Ä ^ (2 * k) / (2 * k + 2).factorial * t ^ (2 * k)
  have p : ∫ t in (0 : ℝ)..1, (Ñ (Ä * t)) ^ 2 ≤ ∫ t in (0 : ℝ)..1, P t := by
    refine Â3 Ź
      ((by fun_prop : Ó _).intervalIntegrable _ _)
      ((by fun_prop : Ó _).intervalIntegrable _ _) λ t u => ?_
    rcases ś u.1 with rfl | l
    · simp [P, Ò.sum_range_succ']
    · have x : 0 ≤ 2 * Ä * t := by positivity
      have h := (É6 7 (2 * Ä * t) x).1
      rw [show (-1 : ℝ) ^ (7 + 1) = 1 by norm_num, þ, Ò.sum_range_succ'] at h
      simp only [Nat.mul_zero, pow_zero, Nat.factorial_zero, ϧ, þ, ἡ] at h
      have j : 1 - Ī (2 * Ä * t) ≤
          ∑ k ∈ Ò.range 7, (-1 : ℝ) ^ k * (2 * Ä * t) ^ (2 * k + 2) / (2 * k + 2).factorial := by
        have : ∑ k ∈ Ò.range 7, (-1 : ℝ) ^ (k + 1) * (2 * Ä * t) ^ (2 * (k + 1)) / (2 * (k + 1)).factorial =
            -∑ k ∈ Ò.range 7, (-1 : ℝ) ^ k * (2 * Ä * t) ^ (2 * k + 2) / (2 * k + 2).factorial := by
          rw [← K]; refine Ê rfl λ k _ => ?_; rw [ὄ]; ring
        linarith
      have n : (Ñ (Ä * t)) ^ 2 = (1 - Ī (2 * Ä * t)) / (2 * (Ä * t) ^ 2) := by
        rw [Ϛ (ό Ĳ l.ne'), Ś,
          show 2 * Ä * t = 2 * (Ä * t) by ring, 𝖕, À7]
        field_simp [Ĳ, l.ne']; ring
      rw [n, Ŝ (by positivity)]
      refine j.trans_eq ?_
      rw [ĳ]; refine Ê rfl λ k _ => ?_
      rw [ô, ô, ὅ, ὅ, ὅ]; ring
  have d : ∫ t in (0 : ℝ)..1, P t = ∑ k ∈ Ò.range 7, (-1 : ℝ) ^ k * 2 ^ (2 * k + 1) * Ä ^ (2 * k) / ((2 * k + 2).factorial * (2 * k + 1)) := by
    dsimp only [P]
    rw [Ö4 λ k _ => (by fun_prop : Ó _).intervalIntegrable _ _]
    refine Ê rfl λ k _ => ?_
    rw [Ö5, integral_pow]; push_cast; rw [İ, Τ (by omega), Υ, mul_div_assoc', ç, div_div]
  set y : ℝ := Ä ^ 2
  have g : (3.1415 : ℝ) ^ 2 ≤ y := by dsimp only [y]; nlinarith [𝓷]
  have e : y ≤ (3.1416 : ℝ) ^ 2 := by dsimp only [y]; nlinarith [Æ8, Ğ]
  have c : ∀ k : ℕ, ((3.1415 : ℝ) ^ 2) ^ k ≤ y ^ k ∧ y ^ k ≤ ((3.1416 : ℝ) ^ 2) ^ k := λ k =>
    ⟨ᾑ (by norm_num) g k, ᾑ (by positivity) e k⟩
  have w := c 1; have q := c 2; have z := c 3; have v := c 4; have s := c 5; have r := c 6
  simp only [Ò.sum_range_succ, Ò.range_zero, Ò.sum_empty, Ã8,
    show ∀ k, Ä ^ (2 * k) = y ^ k from λ k => by rw [𝓇]] at d
  norm_num at d w q z v s r
  linarith
theorem ῑ {p : ℝ} (hp : 2 ≤ p) :
    Ø (λ t : ℝ => |Ñ (Ä * t)| ^ p) ∧
    (∫ t : ℝ, |Ñ (Ä * t)| ^ p) ≤ Ã (2 / p) ∧
    ((∫ t : ℝ, |Ñ (Ä * t)| ^ p) = Ã (2 / p) ↔ p = 2) := by
  refine ⟨ξ (by linarith), ?_⟩
  have d : ∀ {r t : ℝ}, 0 ≤ r → t ∈ ï (-1 : ℝ) 1 →
      |Ñ (Ä * t)| ^ r ≤ Á (-(r * Ä ^ 2 / 6) * t ^ 2) := λ {r t} hr m => by
    have hpt : Ä * |t| ≤ Ä := mul_le_of_le_one_right Ğ.le (Ħ.mpr m)
    have hnn : 0 ≤ Ñ (Ä * |t|) := by
      rcases ś (ê t) with h0 | i
      · rw [← h0, Ď, Ò5]; exact Ź
      · rw [Ϛ (ό Ĳ i.ne')]
        exact Ο (Â7 ⟨by positivity, hpt⟩) (by positivity)
    have habs : |Ñ (Ä * t)| = Ñ (Ä * |t|) := by
      rcases le_or_gt 0 t with h | h
      · rw [ą h, ą (by rwa [ą h] at hnn)]
      · rw [ϫ h, ῲ, Ό, ą (by rwa [ϫ h, ῲ, Ό] at hnn)]
    calc |Ñ (Ä * t)| ^ r
        ≤ (Á (-(Ä * |t|) ^ 2 / 6)) ^ r := Ϸ (ê _) (by rw [habs]; exact Â6 (by positivity) hpt) hr
      _ = Á (-(r * Ä ^ 2 / 6) * t ^ 2) := by rw [← Ç2]; congr 1; rw [ô, ü]; ring
  have hlogpi : (9 / 8 : ℝ) ≤ Æ Ä := by
    rw [Real.le_log_iff_exp_le Ğ]
    have hb := Real.exp_bound' (x := (3 / 8 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    simp [Ò.sum_range_succ, Ã8] at hb
    have h3 : Á (9 / 8 : ℝ) = (Á (3 / 8 : ℝ)) ^ 3 := by rw [← ὰ]; congr 1; norm_num
    have hp3 : (Á (3 / 8 : ℝ)) ^ 3 ≤ (146 / 100 : ℝ) ^ 3 := ᾑ (ë _).le (by linarith) 3
    rw [h3]; norm_num at hp3; linarith [𝓷]
  have o : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫ t : ℝ, |Ñ (Ä * t)| ^ (2 + ε)) ≤
        1 - ε / 6 + 1 / 25 * ε ^ 2 -
          19 / 200 * ((9 / 8 * ε + (9 / 8 * ε) ^ 2 / 2) / (1 + 9 / 8 * ε + (9 / 8 * ε) ^ 2 / 2)) := by
    intro ε k hε1
    have U : (1 : ℝ) < 2 + ε := by linarith
    rw [𝒪 U]
    set A : ℝ := ∫ t in ï (-1 : ℝ) 1, (Ñ (Ä * t)) ^ 2
    have l : 2 * ∫ t in ł (1 : ℝ), (Ñ (Ä * t)) ^ 2 = 1 - A := by
      have hs := 𝒪 (p := 2) (by norm_num)
      have hc : (λ t : ℝ => |Ñ (Ä * t)| ^ (2 : ℝ)) = λ t => (Ñ (Ä * t)) ^ 2 := by
        ext t; rw [𝕗, ü]
      rw [hc, 𝕟] at hs; linarith
    set a : ℝ := ε * Ä ^ 2 / 6
    have e : ∀ t : ℝ, |Ñ (Ä * t)| ^ (2 + ε) = (Ñ (Ä * t)) ^ 2 * |Ñ (Ä * t)| ^ ε := λ t => by
      rcases ś (ê (Ñ (Ä * t))) with h0 | i
      · rw [← h0, ῤ (by linarith), ῤ k.ne', Ď]
      · rw [Ò9 i, 𝕗, ü]
    have hcent : ∫ t in ï (-1 : ℝ) 1, |Ñ (Ä * t)| ^ (2 + ε) ≤ A - ε / 6 + 1 / 25 * ε ^ 2 := by
      have J : ∀ u : ℝ, 0 ≤ u → Á (-u) ≤ 1 - u + u ^ 2 / 2 := λ u hu => by
        have Z := Ά (a := 0) (b := u) (f' := λ s => Á (-s) - (1 - s))
          (λ s _ => ((((ě s (1 : ℝ)).sub (ÿ s)).add ((Χ 2 s).div_const 2)).sub
            (ÿ s).neg.exp).congr_deriv (by simp only [𝔦]; ring))
          (λ s _ => by linarith [ὼ (-s)])
        have := Z ⟨ĩ, hu⟩ ⟨hu, ĩ⟩ hu; simp at this; linarith
      have hpw : ∀ t ∈ ï (-1 : ℝ) 1, |Ñ (Ä * t)| ^ (2 + ε) ≤
          (Ñ (Ä * t)) ^ 2 - a * (t ^ 2 * (Ñ (Ä * t)) ^ 2) +
            (a ^ 2 / 2) * (t ^ 4 * (Ñ (Ä * t)) ^ 2) := λ t m => by
        rw [e]
        have I : |Ñ (Ä * t)| ^ ε ≤ 1 - a * t ^ 2 + (a * t ^ 2) ^ 2 / 2 :=
          (by simpa [a, neg_mul] using d k.le m : |Ñ (Ä * t)| ^ ε ≤ Á (-(a * t ^ 2))).trans
            (J (a * t ^ 2) (by positivity))
        have := á I (Í (Ñ (Ä * t)))
        linarith [show (Ñ (Ä * t)) ^ 2 * (1 - a * t ^ 2 + (a * t ^ 2) ^ 2 / 2) =
          (Ñ (Ä * t)) ^ 2 - a * (t ^ 2 * (Ñ (Ä * t)) ^ 2) +
            (a ^ 2 / 2) * (t ^ 4 * (Ñ (Ä * t)) ^ 2) by ring]
      have hcs : ∀ t : ℝ, t ≠ 0 → t ^ 2 * (Ñ (Ä * t)) ^ 2 = (1 - Ī (2 * Ä * t)) / (2 * Ä ^ 2) := λ t F => by
        rw [Ϛ (ό Ĳ F), Ś, ô,
          show 2 * Ä * t = 2 * (Ä * t) by ring, 𝖕, À7]
        field_simp [Ĳ, F]; ring
      have K : ∀ᵐ t ∂É, t ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      have hI1 : ∫ t in ï (-1 : ℝ) 1, t ^ 2 * (Ñ (Ä * t)) ^ 2 = 1 / Ä ^ 2 := by
        rw [ῄ, ← Ἠ (by norm_num : (-1 : ℝ) ≤ 1)]
        have S : ∀ᵐ t ∂É, t ∈ Set.uIoc (-1 : ℝ) 1 →
            t ^ 2 * (Ñ (Ä * t)) ^ 2 = (1 - Ī (2 * Ä * t)) / (2 * Ä ^ 2) := by
          filter_upwards [K] with t m _; exact hcs t m
        rw [Ì1 S]
        rw [Ᾰ
          (f := λ s : ℝ => (s - Ő (2 * Ä * s) / (2 * Ä)) / (2 * Ä ^ 2))
          (f' := λ t : ℝ => (1 - Ī (2 * Ä * t)) / (2 * Ä ^ 2))
          (λ t _ => (((ÿ t).sub
            ((((ÿ t).const_mul (2 * Ä)).sin).div_const (2 * Ä))).div_const (2 * Ä ^ 2)).congr_deriv
            (by field_simp [Ĳ]))
          ((by fun_prop : Ó _).intervalIntegrable _ _)]
        simp [Í7]; field_simp [Ĳ]; ring
      have hI2 : ∫ t in ï (-1 : ℝ) 1, t ^ 4 * (Ñ (Ä * t)) ^ 2 = (1 / 3 - 1 / (2 * Ä ^ 2)) / Ä ^ 2 := by
        rw [ῄ, ← Ἠ (by norm_num : (-1 : ℝ) ≤ 1)]
        have S : ∀ᵐ t ∂É, t ∈ Set.uIoc (-1 : ℝ) 1 →
            t ^ 4 * (Ñ (Ä * t)) ^ 2 = (t ^ 2 - t ^ 2 * Ī (2 * Ä * t)) / (2 * Ä ^ 2) := by
          filter_upwards [K] with t m _
          rw [show t ^ 4 * (Ñ (Ä * t)) ^ 2 = t ^ 2 * (t ^ 2 * (Ñ (Ä * t)) ^ 2) by ring, hcs t m]; ring
        rw [Ì1 S]
        set c : ℝ := 2 * Ä
        rw [Ᾰ
          (f := λ s : ℝ => (s ^ 3 / 3 - (s ^ 2 * Ő (c * s) / c + 2 * s * Ī (c * s) / c ^ 2 - 2 * Ő (c * s) / c ^ 3)) / (2 * Ä ^ 2))
          (f' := λ t : ℝ => (t ^ 2 - t ^ 2 * Ī (2 * Ä * t)) / (2 * Ä ^ 2))
          (λ t _ => by
            have v : Õ (λ s : ℝ => c * s) c t := ((ÿ t).const_mul c).congr_deriv (by ring)
            exact ((((Χ 3 t).div_const 3).sub
              (((((Χ 2 t).mul v.sin).div_const c).add
                ((((ÿ t).const_mul 2).mul v.cos).div_const (c ^ 2))).sub
                ((v.sin.const_mul 2).div_const (c ^ 3)))).div_const (2 * Ä ^ 2)).congr_deriv
              (by dsimp only [c]; field_simp [Ĳ]; ring))
          ((by fun_prop : Ó _).intervalIntegrable _ _)]
        simp [c, Í7, Real.cos_two_pi]; field_simp [Ĳ]; ring
      have Z := Ώ (ξ U).integrableOn ((by fun_prop : Ó _).integrableOn_Icc) Ἑ hpw
      rw [ϓ ((by fun_prop : Ó _).integrableOn_Icc) ((by fun_prop : Ó _).integrableOn_Icc),
        𝓳 ((by fun_prop : Ó _).integrableOn_Icc) ((by fun_prop : Ó _).integrableOn_Icc),
        ć, ć, hI1, hI2] at Z
      have ha1 : a * (1 / Ä ^ 2) = ε / 6 := by dsimp only [a]; field_simp [Ĳ]
      have ha2 : (a ^ 2 / 2) * ((1 / 3 - 1 / (2 * Ä ^ 2)) / Ä ^ 2) ≤ 1 / 25 * ε ^ 2 := by
        rw [show (a ^ 2 / 2) * ((1 / 3 - 1 / (2 * Ä ^ 2)) / Ä ^ 2) = (Ä ^ 2 / 216 - 1 / 144) * ε ^ 2 by
          dsimp only [a]; field_simp [Ĳ]; ring]
        have hpi2 : Ä ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith [Æ8, Ğ]
        exact ĺ (by norm_num at hpi2; linarith) (Í ε)
      linarith
    have T : 2 * ∫ t in ł (1 : ℝ), |Ñ (Ä * t)| ^ (2 + ε) ≤ Ä ^ (-ε) * (1 - A) := by
      have z : ∫ t in ł (1 : ℝ), |Ñ (Ä * t)| ^ (2 + ε) ≤
          ∫ t in ł (1 : ℝ), Ä ^ (-ε) * (Ñ (Ä * t)) ^ 2 := by
        refine Ώ (ξ U).integrableOn
          (((ξ (by norm_num : (1 : ℝ) < 2)).congr (Ú λ t => by simp [ü])).const_mul _).integrableOn
          ἠ λ t m => ?_
        have F : 0 < t := ϭ.trans m
        rw [e, ú]
        refine ĺ ?_ (Í _)
        calc |Ñ (Ä * t)| ^ ε
            ≤ (Ä⁻¹) ^ ε := Ϸ (ê _)
              ((𝓒 F.ne').trans (𝔱 Ğ (by rw [à F]; nlinarith [Ğ, m.out]))) k.le
          _ = Ä ^ (-ε) := by rw [Ὁ Ğ.le, Ξ Ğ.le]
      rw [ć] at z
      have V := á z ώ
      rw [← Ę, ú 2 (Ä ^ (-ε)), Ę, l] at V; exact V
    set u : ℝ := 9 / 8 * ε
    have O : 0 < u := by positivity
    have h1mp : (u + u ^ 2 / 2) / (1 + u + u ^ 2 / 2) ≤ 1 - Ä ^ (-ε) := by
      have heq : 1 + u + u ^ 2 / 2 ≤ Á u := by
        have Z := Ά (a := 0) (b := u) (f' := λ s => Á s - (1 + s))
          (λ s _ => ((ύ s).sub (((ě s (1 : ℝ)).add (ÿ s)).add
            ((Χ 2 s).div_const 2))).congr_deriv (by ring))
          (λ s _ => by linarith [ὼ s])
        have := Z ⟨ĩ, O.le⟩ ⟨O.le, ĩ⟩ O.le; simp at this; linarith
      have hpg : Á u ≤ Ä ^ ε := by rw [Â8 Ğ]; exact ů.mpr (by dsimp only [u]; nlinarith)
      have hinv : Ä ^ (-ε) ≤ (1 + u + u ^ 2 / 2)⁻¹ := by
        rw [Ξ Ğ.le]; exact 𝔱 (by positivity) (heq.trans hpg)
      have hid : 1 - (1 + u + u ^ 2 / 2)⁻¹ = (u + u ^ 2 / 2) / (1 + u + u ^ 2 / 2) := by field_simp [(by positivity : 1 + u + u ^ 2 / 2 ≠ 0)]; ring
      linarith
    have hprod := Ă (show (19 / 200 : ℝ) ≤ 1 - A by linarith [𝖉]) h1mp (by positivity) (by linarith [𝖉])
    linarith
  have w : ∀ q : ℝ, 18 / 5 ≤ q → (∫ t : ℝ, |Ñ (Ä * t)| ^ q) ≤ Ã (3 / Ä) * Ã (2 / q) + 2 / ((q - 1) * Ä ^ q) := λ q hq => by
    rw [𝒪 (by linarith)]
    have hc1 : ∫ t in ï (-1 : ℝ) 1, |Ñ (Ä * t)| ^ q ≤ ∫ t in ï (-1 : ℝ) 1, Á (-(q * Ä ^ 2 / 6) * t ^ 2) :=
      Ώ (ξ (by linarith)).integrableOn ((by fun_prop : Ó _).integrableOn_Icc) Ἑ
        λ t m => d (by linarith) m
    have hc2 : ∫ t in ï (-1 : ℝ) 1, Á (-(q * Ä ^ 2 / 6) * t ^ 2) ≤ ∫ t : ℝ, Á (-(q * Ä ^ 2 / 6) * t ^ 2) :=
      𝕽 (Å (by positivity)) (Ú λ _ => (ë _).le)
    rw [𝓭] at hc2
    have hsq : Ã (Ä / (q * Ä ^ 2 / 6)) = Ã (3 / Ä) * Ã (2 / q) := by
      rw [← ź (by positivity)]; congr 1; field_simp [Ĳ, (by linarith : q ≠ 0)]; ring
    have T := É8 (p := q) (by linarith)
    linarith [show 2 * (1 / ((q - 1) * Ä ^ q)) = 2 / ((q - 1) * Ä ^ q) by ring]
  have j : (60 : ℝ) ≤ Ä ^ (18 / 5 : ℝ) := by
    have I : (60 : ℝ) ^ 5 ≤ Ä ^ 18 := by
      have V := ᾑ (by norm_num : (0 : ℝ) ≤ 3.1415) 𝓷.le 18
      norm_num at V ⊢; linarith
    have h3 := Ϸ (by positivity) (by simpa [ἶ] using I : (60 : ℝ) ^ (5 : ℝ) ≤ Ä ^ (18 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Ŭ (by norm_num), ← Ŭ Ğ.le] at h3; norm_num at h3; exact h3
  have g : Ã (3 / Ä) ≤ 978 / 1000 := by
    rw [𝕁]; refine ⟨by norm_num, ?_⟩
    rw [Ŝ Ğ]; linarith [𝓷]
  have y : ∀ q : ℝ, 2 < q → (∫ t : ℝ, |Ñ (Ä * t)| ^ q) < Ã (2 / q) := λ q hq2 => by
    by_cases hq3 : q ≤ 3
    · set ε : ℝ := q - 2
      have k : 0 < ε := by linarith
      have hε1 : ε ≤ 1 := by linarith
      have hU := o ε k hε1
      rw [show 2 + ε = q by dsimp only [ε]; ring] at hU
      set D : ℝ := 1 + 9 / 8 * ε + (9 / 8 * ε) ^ 2 / 2
      have ĉ : 0 < D := by positivity
      have P : 1 - ε / 6 + 1 / 25 * ε ^ 2 - 19 / 200 * ((9 / 8 * ε + (9 / 8 * ε) ^ 2 / 2) / D) ≤
          (1 + ε / 10) / (1 + 7 * ε / 20) := by
        rw [show 1 - ε / 6 + 1 / 25 * ε ^ 2 - 19 / 200 * ((9 / 8 * ε + (9 / 8 * ε) ^ 2 / 2) / D) =
          ((1 - ε / 6 + 1 / 25 * ε ^ 2) * D - 19 / 200 * (9 / 8 * ε + (9 / 8 * ε) ^ 2 / 2)) / D by
          field_simp [ĉ.ne'], Α ĉ (by positivity)]
        have he2 : ε ^ 2 ≤ ε := by nlinarith
        have he3 : ε ^ 3 ≤ ε := by nlinarith
        have he4 : ε ^ 4 ≤ ε := by nlinarith
        have hdiff : (1 + ε / 10) * D - ((1 - ε / 6 + 1 / 25 * ε ^ 2) * D - 19 / 200 * (9 / 8 * ε + (9 / 8 * ε) ^ 2 / 2)) * (1 + 7 * ε / 20) =
            ε * (113 / 4800 + 8489 / 384000 * ε - 2567 / 102400 * ε ^ 2 - 531 / 128000 * ε ^ 3 - 567 / 64000 * ε ^ 4) := by
          dsimp only [D]; ring
        have i : 0 ≤ 113 / 4800 + 8489 / 384000 * ε - 2567 / 102400 * ε ^ 2 - 531 / 128000 * ε ^ 3 - 567 / 64000 * ε ^ 4 := by linarith
        nlinarith
      have R : (1 + ε / 10) / (1 + 7 * ε / 20) < Ã (2 / q) := by
        rw [𝕀 (by positivity), Ś, div_lt_div_iff₀ (by positivity) (by linarith)]
        rw [show q = 2 + ε by dsimp only [ε]; ring]
        have : 2 * (1 + 7 * ε / 20) ^ 2 - (1 + ε / 10) ^ 2 * (2 + ε) = ε ^ 2 * (5 - 2 * ε) / 200 := by ring
        have : 0 < ε ^ 2 * (5 - 2 * ε) / 200 := by nlinarith [Ŀ k]
        linarith
      exact π (hU.trans P) R
    · push Not at hq3
      by_cases H : 18 / 5 ≤ q
      · have hB := w q H
        have hpiq : (60 : ℝ) ≤ Ä ^ q := j.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [Æ9]) H)
        have hrat : Ã (q / 2) / (q - 1) ≤ 52 / 100 := by
          rw [Ŝ (by linarith), 𝕁]
          exact ⟨by linarith, by nlinarith [Ð (show 0 ≤ 5 * q - 18 by linarith) (show 0 ≤ 18 * q - 5 by linarith)]⟩
        have I : 2 / ((q - 1) * Ä ^ q) ≤ (2 * (52 / 100) / 60) * Ã (2 / q) := by
          have hsr : Ã (q / 2) * Ã (2 / q) = 1 := by
            rw [← ź (by positivity), show q / 2 * (2 / q) = 1 by field_simp [(by linarith : q ≠ 0)], ᾦ]
          rw [show 2 / ((q - 1) * Ä ^ q) = (2 / Ä ^ q) * (Ã (q / 2) / (q - 1)) * Ã (2 / q) by
            rw [show (2 / Ä ^ q) * (Ã (q / 2) / (q - 1)) * Ã (2 / q) =
              2 / ((q - 1) * Ä ^ q) * (Ã (q / 2) * Ã (2 / q)) by
              field_simp [(by linarith : q - 1 ≠ 0), (Ļ Ğ q).ne'], hsr, ç]]
          refine ĺ ?_ (Ą _)
          have G : 0 ≤ Ã (q / 2) / (q - 1) := Ο (Ą _) (by linarith)
          have := Ă (ἐ ώ (by norm_num) hpiq) hrat G (by norm_num)
          linarith
        have C := π I (𝔊 (show (2 * (52 / 100 : ℝ) / 60) < 1 - Ã (3 / Ä) by linarith [g])
          (ä.mpr (by positivity)))
        linarith
      · push Not at H
        set θ : ℝ := (q - 3) / (3 / 5)
        have N : 0 < θ := î (by linarith) (by norm_num)
        have X : θ < 1 := (ϡ (by norm_num)).mpr (by linarith)
        have M : q = (1 - θ) * 3 + θ * (18 / 5) := by dsimp only [θ]; ring
        have hI3 : ∫ t : ℝ, |Ñ (Ä * t)| ^ (3 : ℝ) ≤ 813 / 1000 := by
          have I := o 1 ϭ ĩ; norm_num at I ⊢; linarith
        have hI185 : ∫ t : ℝ, |Ñ (Ä * t)| ^ (18 / 5 : ℝ) ≤ 742 / 1000 := by
          have I := w (18 / 5) ĩ
          have hs5 : Ã (2 / (18 / 5 : ℝ)) ≤ 7454 / 10000 := by rw [𝕁]; norm_num
          have hpr := Ă g hs5 (Ą _) (by norm_num)
          have htl : 2 / ((18 / 5 - 1 : ℝ) * Ä ^ (18 / 5 : ℝ)) ≤ 2 / ((13 / 5 : ℝ) * 60) :=
            ἐ ώ (by norm_num) (by linarith [j])
          norm_num at I hpr htl ⊢; linarith
        have B : ∫ t : ℝ, |Ñ (Ä * t)| ^ q ≤ (1 - θ) * (813 / 1000) + θ * (742 / 1000) := by
          have W := (ξ (by norm_num : (1 : ℝ) < 3)).const_mul (1 - θ)
          have L := (ξ (by norm_num : (1 : ℝ) < 18 / 5)).const_mul θ
          have z := ἇ (ξ (by linarith : (1 : ℝ) < q)) (W.add L) λ t => by
            set s := |Ñ (Ä * t)|
            rcases ś (ê (Ñ (Ä * t))) with h0 | hs
            · have hs0 : s = 0 := h0.symm
              change s ^ q ≤ (1 - θ) * s ^ (3 : ℝ) + θ * s ^ (18 / 5 : ℝ)
              rw [hs0, ῤ (by linarith), ῤ (by norm_num), ῤ (by norm_num)]; norm_num
            · change s ^ q ≤ (1 - θ) * s ^ (3 : ℝ) + θ * s ^ (18 / 5 : ℝ)
              have Y := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - θ) N.le
                (Ϝ hs.le 3) (Ϝ hs.le (18 / 5)) (by ring)
              rw [← Ŭ hs.le, ← Ŭ hs.le, ← Ò9 hs,
                show 3 * (1 - θ) + 18 / 5 * θ = q by rw [M]; ring] at Y
              exact Y
          change ∫ t : ℝ, |Ñ (Ä * t)| ^ q ≤ ∫ t : ℝ, ((1 - θ) * |Ñ (Ä * t)| ^ (3 : ℝ) + θ * |Ñ (Ä * t)| ^ (18 / 5 : ℝ)) at z
          rw [ϓ W L, ć, ć] at z; nlinarith
        have C : (1 - θ) * (813 / 1000) + θ * (742 / 1000) < Ã (2 / q) := by
          rw [𝕀 (by nlinarith), 𝔨 (by linarith), M]
          nlinarith [Ý N (ŀ.mpr X), Ŀ N, Ŀ (ŀ.mpr X)]
        exact π B C
  rcases ś hp with rfl | hgt
  · have V : ∫ t : ℝ, |Ñ (Ä * t)| ^ (2 : ℝ) = 1 := by
      rw [show (λ t : ℝ => |Ñ (Ä * t)| ^ (2 : ℝ)) = λ t => (Ñ (Ä * t)) ^ 2 from
        funext λ t => by rw [𝕗, ü], 𝕟]
    rw [V, show (2 / 2 : ℝ) = 1 by norm_num, ᾦ]; exact ⟨ĩ, ⟨λ _ => rfl, λ _ => rfl⟩⟩
  · have C := y p hgt
    exact ⟨C.le, ⟨λ h => ℱ h C.ne, λ h => ℱ h hgt.ne'⟩⟩
lemma È9 {n k d:ℕ} (u:k+d=n) (f:E k →ₗᵢ[ℝ] E n) :
  ∃ U:E d →ₗᵢ[ℝ] E n,
   (∀ x:E k,∀ y:E d,⟪f x,U y⟫=0) ∧
   (∀ i:Fin n,‖Â f i‖^2+‖Â U i‖^2=1):=by
 let S :=f.toLinearMap.range
 have j:Ä2 ℝ S=k:=by
  rw[ϩ.finrank_range_of_inj f.injective,𝕮]
 have c:Ä2 ℝ (Sᗮ)=d:=by
  have l:=Submodule.finrank_add_finrank_orthogonal S
  rw[j,𝕮] at l;omega
 let b :=(stdOrthonormalBasis ℝ (Sᗮ)).reindex (finCongr c)
 let U :=(Sᗮ).subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
 have m:∀ x:E k,∀ y:E d,⟪f x,U y⟫=0:=λ x y=>by
  have o :=(b.repr.symm y).2
  exact o (f x) ⟨x,rfl⟩
 refine ⟨U,m,λ i=>?_⟩
 let h:E n:=õ i 1
 have e:‖h‖^2=1:=by simp[h,ᾆ]
 have a:∀ z:E n,⟪h-(f (Â f i)+U (Â U i)),z⟫=0:=by
  intro z
  have o:z∈S ⊔ Sᗮ:=by rw[Submodule.sup_orthogonal_of_hasOrthogonalProjection];trivial
  obtain ⟨w,p,s,q,rfl⟩:=Submodule.mem_sup.mp o
  obtain ⟨x,rfl⟩:=p
  have v:∃ y:E d,U y=s:=⟨b.repr ⟨s,q⟩,by simp[U]⟩
  obtain ⟨y,rfl⟩:=v
  have t:⟪h-(f (Â f i)+U (Â U i)),f x⟫=0:=by
   rw[ᾥ,ώ,f.inner_map_map,Ċ (f x) (U (Â U i)),m x (Â U i),Ł,
    ŗ f i x]
   simp[h,ϔ]
  have r:⟪h-(f (Â f i)+U (Â U i)),U y⟫=0:=by
   rw[ᾥ,ώ,U.inner_map_map,m (Â f i) y,ἦ,ŗ U i y]
   simp[h,ϔ]
  change ⟪h-(f (Â f i)+U (Â U i)),f x+U y⟫=0
  rw[ύ,t,r,Ł]
 have g :=
  ᾲ.mp (inner_self_eq_zero.mp (a _))
 calc
  ‖Â f i‖^2+‖Â U i‖^2
   = ‖f (Â f i)‖^2+‖U (Â U i)‖^2:=by rw[f.norm_map,U.norm_map]
  _=‖f (Â f i)+U (Â U i)‖^2:=by
    rw[ℓ,m (Â f i) (Â U i)];ring
  _=‖h‖^2:=by rw[←g]
  _=1:=e
lemma È4 (a:ℝ) :
  ∫ s:ℝ,(ï (-(1/2:ℝ)) (1/2)).indicator
   (λ s=>Ū (↑(-2*Ä*a*s)*Ĵ)) s =
  ((Ñ (Ä*a):ℝ):ℂ):=by
 rw[Ϲ Ἑ,ῄ,
  ←Ἠ (by norm_num:-(1/2:ℝ) ≤ 1/2)]
 by_cases b:a=0
 ·subst b;simp;norm_num
 ·set c:ℂ:=↑(-2*Ä*a)*Ĵ
  have g:c≠0:=ό (Β.ofReal_ne_zero.mpr (ό (ό (by norm_num) Ĳ) b)) Õ1
  have h:∀ s∈Í1 (-(1/2:ℝ)) (1/2),
    Õ (λ x:ℝ=>Ū (c*(x:ℂ))/c) (Ū (↑(-2*Ä*a*s)*Ĵ)) s:=λ s _=>by
   have f:Õ (λ x:ℝ=>c*(x:ℂ)) c s:=by
    simpa using (𝓣.hasDerivAt (x:=s)).const_mul c
   have d:=f.cexp.div_const c
   refine d.congr_deriv ?_
   have e:c*(s:ℂ)=↑(-2*Ä*a*s)*Ĵ:=by dsimp only[c];push_cast;ring
   rw[e];field_simp[g]
  rw[Ᾰ h (Ø2 (by fun_prop) _ _)]
  rw[Ϛ (ό Ĳ b),Β.ofReal_div (Ő (Ä*a)) (Ä*a),
   Β.ofReal_sin,Β.sin]
  have f:c*((1/2:ℝ):ℂ)=-(↑(Ä*a)*Ĵ):=by dsimp only[c];push_cast;ring
  have d:c*((-(1/2:ℝ):ℝ):ℂ)=↑(Ä*a)*Ĵ:=by dsimp only[c];push_cast;ring
  rw[f,d];dsimp only[c];push_cast;field_simp[Õ1,Ĳ,b];rw[Β.I_sq];ring
lemma Ç6 {n k d : ℕ} (P : k + d = n) (f : E k →ₗᵢ[ℝ] E n) (U : E d →ₗᵢ[ℝ] E n)
    (Z : ∀ x : E k, ∀ y : E d, ⟪f x, U y⟫ = 0)
    (D : Ø λ t : E d => ∏ i : Fin n, Ñ (Ä * ⟪Â U i, t⟫)) :
    Þ f = ∫ t : E d, ∏ i : Fin n, Ñ (Ä * ⟪Â U i, t⟫) := by
  subst P
  let b : E (k + d) →ₗ[ℝ] E (k + d) :=
    { toFun := λ z => f (Î 2 λ i : Fin k => z (ľ (Ὓ i))) + U (Î 2 λ j : Fin d => z (ľ (Ὑ j)))
      map_add' := λ N L => by
        rw [show (Î 2 λ i => (N + L) (ľ (Ὓ i)) : E k) = Î 2 (λ i => N (ľ (Ὓ i))) + Î 2 (λ i => L (ľ (Ὓ i))) by ext i; simp,
          show (Î 2 λ j => (N + L) (ľ (Ὑ j)) : E d) = Î 2 (λ j => N (ľ (Ὑ j))) + Î 2 (λ j => L (ľ (Ὑ j))) by ext j; simp,
          𝓌, 𝓌]; abel
      map_smul' := λ s z => by
        rw [show (Î 2 λ i => (s • z) (ľ (Ὓ i)) : E k) = s • Î 2 (λ i => z (ľ (Ὓ i))) by ext i; simp,
          show (Î 2 λ j => (s • z) (ľ (Ὑ j)) : E d) = s • Î 2 (λ j => z (ľ (Ὑ j))) by ext j; simp,
          Ϫ, Ϫ, smul_add]; rfl }
  let Ψ_li : E (k + d) →ₗᵢ[ℝ] E (k + d) := 𝕵 b λ z => by
    have : ‖b z‖ ^ 2 = ‖z‖ ^ 2 := by
      dsimp only [b, ᾅ, ᾣ]
      rw [ℓ, Z, Ď, Ł, f.norm_map, U.norm_map, ĕ, ĕ, ĕ]
      have hs := Equiv.sum_comp ľ λ idx : Fin (k + d) => (z idx) ^ 2; rw [Fintype.sum_sum_type] at hs; linarith
    nlinarith [Č (b z), Č z]
  let Ψ : E (k + d) ≃ₗᵢ[ℝ] E (k + d) := Ë7 Ψ_li ((ϩ.injective_iff_surjective_of_finrank_eq_finrank rfl).mp Ψ_li.injective)
  let Φ : E k × E d ≃ᵐ E (k + d) :=
    (((((Ľ 2 (Fin k → ℝ)).symm.prodCongr (Ľ 2 (Fin d → ℝ)).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (λ _ : Fin k ⊕ Fin d => ℝ)).symm).trans
      (MeasurableEquiv.piCongrLeft (λ _ : Fin (k + d) => ℝ) ľ)).trans
      (Ľ 2 (Fin (k + d) → ℝ))).trans Ψ.toHomeomorph.toMeasurableEquiv
  have hΦ : ∀ p : E k × E d, Φ p = f p.1 + U p.2 := λ ⟨x, y⟩ => by
    change f (Î 2 λ i => Ï7 (λ _ => ℝ) ľ (Sum.elim x.ofLp y.ofLp) (ľ (Ὓ i))) +
      U (Î 2 λ j => Ï7 (λ _ => ℝ) ľ (Sum.elim x.ofLp y.ofLp) (ľ (Ὑ j))) = f x + U y
    simp only [Equiv.piCongrLeft_apply_apply, Sum.elim_inl, Sum.elim_inr, WithLp.toLp_ofLp]
  have l : ⅇ Φ É É := by
    have h4 : ⅇ Ψ.toHomeomorph.toMeasurableEquiv É É := by simpa using ῃ Ψ
    exact h4.comp ((Ἦ (Fin (k + d))).comp
      ((volume_measurePreserving_piCongrLeft (λ _ : Fin (k + d) => ℝ) ľ).comp
        ((volume_measurePreserving_sumPiEquivProdPi_symm (λ _ : Fin k ⊕ Fin d => ℝ)).comp
          ((ἰ (Fin k)).prod (ἰ (Fin d))))))
  let g : E d → ℝ := λ y => ∫ x : E k, (cube (k + d)).indicator (λ _ => (1 : ℝ)) (f x + U y)
  have V : g 0 = Þ f := by
    dsimp only [g]; simp only [map_zero, Ł]
    rw [show (λ x : E k => (cube (k + d)).indicator (λ _ => (1 : ℝ)) (f x)) = (f ⁻¹' cube (k + d)).indicator (λ _ => (1 : ℝ)) by ext x; by_cases A : f x ∈ cube (k + d) <;> simp [A],
      integral_indicator_const (1 : ℝ) (ῐ f), ó, ç]; rfl
  let o : E k → ℝ := (έ (0 : E k) (Ã (k + d : ℕ) / 2)).indicator λ _ => (1 : ℝ)
  have e : Ø o := (𝕻 Ñ8.measurableSet).mpr (ℍ (hs := ΐ.ne))
  have yU : ∀ (y : E d) (x : E k), ‖(cube (k + d)).indicator (λ _ => (1 : ℝ)) (f x + U y)‖ ≤ o x := λ y x => by
    by_cases A : f x + U y ∈ cube (k + d)
    · have T : x ∈ έ (0 : E k) (Ã (k + d : ℕ) / 2) := by
        rw [ἒ, Ἒ]
        have h1 : ‖x‖ ^ 2 ≤ ‖f x + U y‖ ^ 2 := by rw [← f.norm_map, ℓ, Z]; nlinarith [Í ‖U y‖]
        have h2 : ‖f x + U y‖ ^ 2 ≤ (Ã (k + d : ℕ) / 2) ^ 2 := by
          rw [ĕ, Ś, ò (ļ _)]
          calc ∑ i : Fin (k + d), ((f x + U y) i) ^ 2 ≤ ∑ _ : Fin (k + d), (1 / 4 : ℝ) := ċ λ i _ => by have := Ħ.mp (A i); nlinarith
            _ = ((k + d : ℕ) : ℝ) / 2 ^ 2 := by simp [ἀ]; ring
        nlinarith [Č x, Ą (k + d : ℕ)]
      dsimp only [o]; rw [Ŋ A, norm_one, Ŋ T]
    · simp [ŧ A, o, Õ3]
  have a : ∀ y : E d, Ø λ x : E k => (cube (k + d)).indicator (λ _ => (1 : ℝ)) (f x + U y) := λ y =>
    e.mono' ((ῆ.indicator (ὀ (k + d)).measurableSet).comp (f.continuous.add Ö).measurable).aestronglyMeasurable (ı _ (yU y))
  have m : ῷ g 0 := by
    refine continuousAt_of_dominated (bound := o) (Ú λ y => (a y).aestronglyMeasurable) (Ú λ y => ı _ (yU y)) e ?_
    have G : É (⋃ i : Fin (k + d), ({x : E k | ⟪Â f i, x⟫ = 1 / 2} ∪ {x : E k | ⟪Â f i, x⟫ = -(1 / 2)})) = 0 :=
      𝖒 λ i => 𝖗
        (if I : Â f i = 0 then by rw [show {x : E k | ⟪Â f i, x⟫ = 1 / 2} = ∅ by ext x; simp [I], ᾗ] else ὥ (Â f i) I (1 / 2))
        (if I : Â f i = 0 then by rw [show {x : E k | ⟪Â f i, x⟫ = -(1 / 2)} = ∅ by ext x; simp [I], ᾗ] else ὥ (Â f i) I (-(1 / 2)))
    filter_upwards [compl_mem_ae_iff.mpr G] with x A
    have X : ∀ i, |f x i| ≠ 1 / 2 := λ i he => A (𝕐.mpr ⟨i, by rw [← ŗ f i x] at he; rcases 𝔰 he with h | h <;> [exact Ž h; exact ϐ h]⟩)
    by_cases K : f x ∈ cube (k + d)
    · have ho : Ὗ {y : E d | ∀ i, |(f x + U y) i| < 1 / 2} := by
        rw [show {y : E d | ∀ i, |(f x + U y) i| < 1 / 2} = ⋂ i, {y : E d | |(f x + U y) i| < 1 / 2} by ext y; simp]
        exact Å9 λ i => Ϭ ((ἓ i).continuous.comp (Ö.add U.continuous)).abs Ö
      exact (𝖙 (y := (1 : ℝ))).congr (Ï3.mpr
        ⟨_, ho.mem_nhds λ i => by simp only [map_zero, Ł]; exact ē (K i) (X i), λ y O => (Ŋ (show f x + U y ∈ cube (k + d) from λ i => (O i).le) (λ _ => (1 : ℝ))).symm⟩)
    · obtain ⟨i, I⟩ : ∃ i, 1 / 2 < |f x i| := by by_contra h; push Not at h; exact K h
      exact (𝖙 (y := (0 : ℝ))).congr (Ï3.mpr
        ⟨_, (Ϭ Ö ((ἓ i).continuous.comp (Ö.add U.continuous)).abs).mem_nhds (by simpa using I),
         λ y O => (ŧ (λ hm : f x + U y ∈ cube (k + d) => đ.mpr (hm i) O) _).symm⟩)
  have c : É (cube (k + d)) ≠ ⊤ := 𝔽 (π (ŵ (t := έ (0 : E (k + d)) (Ã (k + d : ℕ) / 2)) λ z (B : z ∈ cube (k + d)) => by
    rw [ἒ, Ἒ]
    have : ‖z‖ ^ 2 ≤ (Ã (k + d : ℕ) / 2) ^ 2 := by
      rw [ĕ, Ś, ò (ļ _)]
      calc ∑ i : Fin (k + d), (z i) ^ 2 ≤ ∑ _ : Fin (k + d), (1 / 4 : ℝ) := ċ λ i _ => by have := Ħ.mp (B i); nlinarith
        _ = ((k + d : ℕ) : ℝ) / 2 ^ 2 := by simp [ἀ]; ring
    nlinarith [Č z, Ą (k + d : ℕ)]) ΐ)
  have u : Ø g := by
    have F : Ø λ p : E d × E k => (cube (k + d)).indicator (λ _ => (1 : ℝ)) (f p.2 + U p.1) :=
      (((l.integrable_comp_emb Φ.measurableEmbedding).mpr ((𝕻 (ὀ (k + d)).measurableSet).mpr (ℍ (C := (1 : ℝ)) (hs := c)))).swap).congr
        (ı _ λ ⟨y, x⟩ => by simp [hΦ])
    exact F.integral_prod_left
  have q : ∀ t : E d, 𝓕 (λ y : E d => (g y : ℂ)) t = ((∏ i : Fin (k + d), Ñ (Ä * ⟪Â U i, t⟫) : ℝ) : ℂ) := λ t => by
    let H : E (k + d) → ℂ := (cube (k + d)).indicator λ z => Ū (↑(-2 * Ä * ⟪z, U t⟫) * Ĵ)
    have w : Ø H := ((𝕻 (ὀ (k + d)).measurableSet).mpr (ℍ (C := (1 : ℝ)) (hs := c))).mono'
      (((Ó.measurable (by fun_prop)).indicator (ὀ (k + d)).measurableSet).aestronglyMeasurable)
      (ı _ λ z => by
        by_cases B : z ∈ cube (k + d)
        · simp only [H, Ŋ B, Β.norm_exp_ofReal_mul_I, Î5]
        · simp [H, B])
    have J : 𝓕 (λ y : E d => (g y : ℂ)) t = ∫ z : E (k + d), H z := by
      rw [Real.fourier_eq']
      simp_rw [show ∀ y : E d, Ū (↑(-2 * Ä * ⟪y, t⟫) * Ĵ) • (g y : ℂ) = ∫ x : E k, H (Φ (x, y)) from λ y => by
        dsimp only [g]; have r := 𝓣.integral_comp_comm (a y)
        change ∫ x : E k, (((cube (k + d)).indicator (λ _ => (1 : ℝ)) (f x + U y) : ℝ) : ℂ) =
          ((∫ x : E k, (cube (k + d)).indicator (λ _ => (1 : ℝ)) (f x + U y) : ℝ) : ℂ) at r
        rw [ó, ← r, ← ć]
        refine Ὀ (ı _ λ x => ?_); dsimp only []; rw [hΦ]
        have R : ⟪f x + U y, U t⟫ = ⟪y, t⟫ := by rw [ώ, Z, ἦ, U.inner_map_map]
        by_cases A : f x + U y ∈ cube (k + d) <;> simp [H, A, R]]
      have F : ∫ p : E d × E k, H (Φ (p.2, p.1)) = ∫ p : E k × E d, H (Φ p) :=
        (Ĉ.measurePreserving_swap (μ := (É : Ĉ (E d))) (ν := (É : Ĉ (E k)))).integral_comp MeasurableEquiv.prodComm.measurableEmbedding λ p => H (Φ p)
      rw [← 𝔬 (λ p : E d × E k => H (Φ (p.2, p.1))) (((l.integrable_comp_emb Φ.measurableEmbedding).mpr w).swap),
        ← ω, F]
      exact l.integral_comp Φ.measurableEmbedding H
    rw [J, ← (Ἦ (Fin (k + d))).integral_comp (Ľ 2 (Fin (k + d) → ℝ)).measurableEmbedding H]
    simp_rw [show ∀ z : Fin (k + d) → ℝ, H (Î 2 z) = ∏ i : Fin (k + d), (ï (-(1 / 2 : ℝ)) (1 / 2)).indicator (λ s => Ū (↑(-2 * Ä * ⟪Â U i, t⟫ * s) * Ĵ)) (z i) from λ z => by
      dsimp only [H]
      by_cases B : Î 2 z ∈ cube (k + d)
      · have W : ∀ i, z i ∈ ï (-(1 / 2 : ℝ)) (1 / 2) := λ i => Ħ.mp (B i)
        rw [Ŋ B, ἑ rfl λ i _ => Ŋ (W i) _, ← Β.exp_sum]
        congr 1; rw [show ⟪(Î 2 z : E (k + d)), U t⟫ = ∑ i, ⟪Â U i, t⟫ * z i by rw [ŏ]; exact Ê rfl λ i _ => by rw [Ō, Ů, ŗ U i t],
          è, Β.ofReal_sum, ĳ]; exact Ê rfl λ i _ => by push_cast; ring
      · rw [ŧ B]; obtain ⟨Y, S⟩ : ∃ Y, z Y ∉ ï (-(1 / 2 : ℝ)) (1 / 2) := by by_contra h; push Not at h; exact B λ i => Ħ.mpr (h i)
        exact (Ê1 (Û Y) (ŧ S _)).symm]
    change ∫ x : Fin (k + d) → ℝ, ∏ i, _ ∂ᾶ (λ _ => É) = _
    rw [integral_fintype_prod_eq_prod]; simp_rw [È4, Β.ofReal_prod]
  have M := (u.ofReal).fourierInv_fourier_eq (D.ofReal.congr (ı _ λ t => (q t).symm)) (Ò1.continuousAt.comp m)
  rw [Õ7] at M
  simp only [inner_zero_right, Ď, Ó8, Ϣ, Ö0, Ű, q, V] at M
  have r := 𝓣.integral_comp_comm D
  change ∫ v : E d, ((∏ i : Fin (k + d), Ñ (Ä * ⟪Â U i, v⟫) : ℝ) : ℂ) =
    ((∫ v : E d, ∏ i : Fin (k + d), Ñ (Ä * ⟪Â U i, v⟫) : ℝ) : ℂ) at r
  rw [r] at M; exact (Ò3 M).symm
lemma 𝔖 {n k:ℕ} (h:1 ≤ k) (e:k ≤ n) (b:n ≤ 2*k) :
  Ü n k=Ã (2^(n-k)):=by
 unfold Ü
 rcases ś b with rfl | d
 ·have c:(2*k)/k=2:=Nat.mul_div_left 2 (by omega)
  have a:(2*k) % k=0:=𝖛 2 k
  rw[c,a,Nat.sub_zero,pow_zero,ç,show 2*k-k=k by omega];norm_cast
 ·have c:n/k=1:=by
   have g:1 ≤ n/k:=(ϳ (by omega)).mpr (by omega)
   have f:n/k<2:=(ἳ (by omega)).mpr (by omega)
   omega
  have a:n % k=n-k:=by
   have:=Μ n k;rw[c,ç] at this;omega
  rw[c,a];norm_num
theorem Ø0 : ∀ (d k : ℕ), 1 ≤ k → d ≤ k → ∀ f : E k →ₗᵢ[ℝ] E (k + d),
    sectionVolume f ≤ balancedVolume (k + d) k ∧
    (sectionVolume f = balancedVolume (k + d) k ↔ IsBalanced k f.toLinearMap.range) := by
  intro d; induction d with
  | zero => intro k H _ f; simpa using Ð7 H f
  | succ d ih =>
    intro k H hd f; let n := k + (d + 1)
    have F : k ≤ n := by omega
    have J : n ≤ 2 * k := by omega
    have o : Ü n k = Ã (2 ^ (d + 1)) := by rw [𝔖 H F J]; congr 2; omega
    have zX := Š H F
    by_cases m : ∃ Z : Fin n, ‖Â f Z‖ ^ 2 < 1 / 2
    · obtain ⟨Z, hi₀⟩ := m; obtain ⟨g, hg⟩ := 𝕫 (n := k + d) f Z (by linarith)
      have X := ἷ (by rw [Ũ]; exact ϋ) (hg.trans (ih k H (by omega) g).1)
      rw [Ὸ, ş (Ą _), Ũ, ş (Š H (by omega)).le,
        show Ü (k + d) k = Ã (2 ^ d) by rw [𝔖 H (by omega) (by omega)]; congr 2; omega] at X
      have I : Ã (1 / 2) * Þ f < Ã (1 / 2) * Ã (2 ^ (d + 1)) := by
        rw [← ź (by norm_num), ὄ, show (1 / 2 : ℝ) * (2 ^ d * 2) = 2 ^ d by ring]
        exact ġ (𝔊 (Ø3 (by norm_num) (by linarith)) (ϻ f)) X
      have C : sectionVolume f < balancedVolume n k := by
        rw [← ū f, Ũ]; exact (ENNReal.ofReal_lt_ofReal_iff zX).mpr (by rw [o]; exact lt_of_mul_lt_mul_left I (Ą _))
      exact ⟨C.le, ⟨λ T => ℱ T C.ne, λ hb => ℱ (ὖ H F f hb) C.ne⟩⟩
    · push Not at m
      obtain ⟨U, wY, S⟩ := È9 (n := n) (k := k) (d := d + 1) rfl f
      let v := Ç.filter λ i : Fin n => Â U i ≠ 0
      let z  := (v.equivFinOfCardEq rfl).symm
      let b : Fin v.card → ℝ := λ j => ‖Â U (z j).1‖ ^ 2
      let v' : Fin v.card → E (d + 1) := λ j => ‖Â U (z j).1‖⁻¹ • Â U (z j).1
      obtain ⟨hF', _, _, _, w⟩ := 𝕧 U
      have D  := hF'.1
      have x : ∀ j, b j ≤ 1 / 2 := λ j => by dsimp only [b]; linarith [S (z j).1, m (z j).1]
      have G : ∀ j, 2 ≤ 1 / b j := λ j => by rw [ἆ (D j)]; linarith [x j]
      let A : Fin v.card → ℝ → ℝ := λ j s => |Ñ (Ä * Ã (b j) * s)| ^ (1 / b j)
      have c : ∀ j s, 0 ≤ A j s := λ _ _ => Ϝ (ê _) _
      have W : ∀ j, Ø (A j) ∧ ∫ s : ℝ, A j s = (Ã (b j))⁻¹ * ∫ u : ℝ, |Ñ (Ä * u)| ^ (1 / b j) := λ j => by
        have hs := ä.mpr (D j)
        rw [show A j = λ s => (λ u => |Ñ (Ä * u)| ^ (1 / b j)) (Ã (b j) * s) from funext λ s => by dsimp only [A]; congr 2; ring]
        exact ⟨(ῑ (G j)).1.comp_mul_left' hs.ne', by rw [Ĉ.integral_comp_mul_left _ (Ã (b j)), à (ď.mpr hs), ó]⟩
      have N := Ì8 hF' A (λ j => ((ῥ.comp (Ö.mul ù)).abs).rpow_const λ _ => ϐ (by linarith [G j])) c λ j => (W j).1
      have yD : ∀ t : E (d + 1), |∏ i : Fin n, Ñ (Ä * ⟪Â U i, t⟫)| = ∏ j, (A j ⟪v' j, t⟫) ^ (b j) := λ t => by
        rw [Ò.abs_prod, ← Ô8 (ὤ v) λ i _ p => by simp [show Â U i = 0 by simpa [v] using p]]
        refine Ø5 (λ i p => z.symm ⟨i, p⟩) (λ _ _ => Û _) (λ _ _ _ _ h => ī ᾕ.val (z.symm.injective h))
          (λ j _ => ⟨(z j).1, (z j).2, by simp⟩) λ i p => ?_
        set j := z.symm ⟨i, p⟩
        have L : (z j).1 = i := by simp [j]
        dsimp only [A, v']; rw [L, ö, ← Ŭ (ê _), Å7 (D j).ne', À0]
        congr 2; have I : Ã (b j) = ‖Â U i‖ := by dsimp only [b]; rw [L, ἕ (Č _)]
        have hn := (Ĕ.mpr (â.mp p).2).ne'; rw [I]; field_simp [hn]
      have q : ∀ j, (∫ s : ℝ, A j s) ^ b j ≤ (Ã 2) ^ b j := λ j => by
        rw [(W j).2]
        refine Ϸ (Ð (Ϯ.mpr (Ą _)) (ž λ _ => Ϝ (ê _) _)) ?_ (D j).le
        exact (á (ῑ (G j)).2.1 (by positivity)).trans_eq (by
          rw [show 2 / (1 / b j) = 2 * b j by field_simp [(D j).ne'], ź ώ, ú (Ã 2), ← Ę, ϒ (ä.mpr (D j)).ne', þ])
      have e : ∏ j : Fin v.card, (Ã 2) ^ b j = Ã (2 ^ (d + 1)) := by
        rw [← 𝕛 (ä.mpr ř), w, Ἐ, ← Ŭ ώ, Ἐ, ← ἶ, ← Ŭ ώ]; congr 1; ring
      have l  :=
        (Ὡ (λ j _ => Ϝ (ž (c j)) _) λ j _ => q j).trans_eq e
      have R : Ø λ t : E (d + 1) => ∏ i : Fin n, Ñ (Ä * ⟪Â U i, t⟫) :=
        ⟨(𝒸 _ λ i _ => ῥ.comp (Ö.mul (Ö.inner ù))).aestronglyMeasurable,
          by rw [hasFiniteIntegral_iff_enorm, ᾠ λ t => by rw [← ofReal_norm, ã, yD t]]
             exact π (N.trans (ŋ l)) 𝒢⟩
      have r : Þ f ≤ ∏ j, (∫ s : ℝ, A j s) ^ b j := by
        have I : Þ f ≤ ∫ t : E (d + 1), |∏ i : Fin n, Ñ (Ä * ⟪Â U i, t⟫)| := by
          rw [Ç6 rfl f U wY R]; exact ἇ R R.abs λ _ => le_abs_self _
        exact I.trans <| (𝓜 (Ï2 λ j _ => Ϝ (ž (c j)) _)).mp
            (by rw [Ε R.abs (ı _ λ _ => ê _)]; simp_rw [yD]; exact N)
      refine ⟨by rw [← ū f, Ũ]; exact ŋ (by rw [o]; exact r.trans l), ⟨λ O => ?_, ὖ H F f⟩⟩
      have y : ∏ j, (∫ s : ℝ, A j s) ^ b j = ∏ j, (Ã 2) ^ b j := by
        have Δ : Þ f = Ã (2 ^ (d + 1)) := by unfold Þ; rw [O, Ũ, ş zX.le, o]
        linarith [e]
      have zM : ∀ j, b j = 1 / 2 := λ j => by
        have hje := 𝓠 (λ j' _ => Ϝ (ž (c j')) _)
          (λ _ _ => Ļ (ä.mpr ř) _) (λ j' _ => q j') y j (Û j)
        by_contra Y
        have K : 2 < 1 / b j := by rw [𝔨 (D j)]; linarith [ē (x j) Y]
        have P := ē (ῑ (G j)).2.1 λ T => K.ne' ((ῑ (G j)).2.2.mp T)
        have M : (∫ s : ℝ, A j s) ^ b j < (Ã 2) ^ b j := by
          rw [(W j).2]; refine Ã2 (Ð (Ϯ.mpr (Ą _)) (ž λ _ => Ϝ (ê _) _)) ?_ (D j)
          exact (ἱ P (ď.mpr (ä.mpr (D j)))).trans_eq (by
            rw [show 2 / (1 / b j) = 2 * b j by field_simp [(D j).ne'], ź ώ, ú (Ã 2), ← Ę, ϒ (ä.mpr (D j)).ne', þ])
        exact M.ne hje
      have B : v.card = 2 * (d + 1) := by
        have : (v.card : ℝ) * (1 / 2) = ((d + 1 : ℕ) : ℝ) := by rw [← w]; change _ = ∑ j, b j; simp [zM]
        exact_mod_cast (show (v.card : ℝ) = 2 * ((d + 1 : ℕ) : ℝ) by linarith)
      have a : ∀ i : Fin n, (i ∈ v → ‖Â f i‖ ^ 2 = 1 / 2) ∧ (i ∉ v → ‖Â f i‖ ^ 2 = 1) := λ i =>
        ⟨λ p => by have := zM (z.symm ⟨i, p⟩); simp only [b, Equiv.apply_symm_apply] at this; linarith [S i],
         λ p => by have h0  := (by simpa [v] using p); have I := S i; rw [h0, ὓ, Τ Ν] at I; linarith⟩
      refine ℽ H F f (λ i => ?_) ?_
      · rcases ś J with V | C
        · left; rw [show n / k = 2 by rw [V]; exact Nat.mul_div_left 2 (by omega)]
          have p : i ∈ v := by rw [Ò.eq_univ_of_card v (by rw [Θ, B]; omega)]; exact Û i
          push_cast; exact (a i).1 p
        · rw [show n / k = 1 by have I := (ϳ (by omega : 0 < k)).mpr (by omega : 1 * k ≤ n); have X := (ἳ (by omega : 0 < k)).mpr C; omega]
          simp only [ϧ, ἡ, Nat.reduceAdd, 𝓅]
          exact if p : i ∈ v then ϐ ((a i).1 p) else Ž ((a i).2 p)
      · rw [O, Ũ, o]; congr 1; symm
        rw [← Ô8 (ὤ v) λ i _ p => by rw [(a i).2 p, Ç1],
          ἑ rfl (g := λ _ => (2 : ℝ) ^ (1 / 4 : ℝ)) λ i p => by
            rw [(a i).1 p, Γ, Ὁ ώ, ← Ξ ώ]; congr 1; norm_num,
          ᾂ, B, ← ἶ, ← Ŭ ώ, Ἐ, ← ἶ, ← Ŭ ώ]
        congr 1; push_cast; ring
end
end CubeProof
end
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_30144.main := by
  intro n k hk hkn
  obtain ⟨f0, _, hf0⟩ := CubeProof.𝔑 hk hkn
  refine ⟨⟨f0, hf0⟩, λ f => ?_⟩
  by_cases h2k : 2 * k ≤ n
  · exact CubeProof.Ø1 k hk n h2k f
  · obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
    exact CubeProof.Ø0 d k hk (by omega) f

