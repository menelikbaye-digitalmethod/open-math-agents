import OMAStatements.S_mo_297667

namespace SimplexCubature
open OMA.S_mo_297667 MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem wsum {M K:ℕ} (hm:0<M) (g:Fin M→Fin (K+1)) :
    weights g∈stdSimplex ℝ (Fin M) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hm⟩⟩
  have pos : 0<∑j:Fin M,((g j).val+1:ℝ) := Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty
  refine ⟨fun i => div_nonneg (by positivity) pos.le,?_⟩
  simp only [weights,←Finset.sum_div,div_self pos.ne']

private theorem hull_le {d M:ℕ} (A:Mat d M) {w:Fin M→ℝ} (hw:w∈stdSimplex ℝ _) : distHull A≤‖mix A w‖ :=
  csInf_le ⟨0,fun _ ⟨_,_,_,eq⟩ => eq ▸ norm_nonneg _⟩ ⟨w,hw.1,hw.2,rfl⟩

private theorem attain {d M:ℕ} (hm:0<M) (A:Mat d M) :
    ∃ w∈stdSimplex ℝ (Fin M), distHull A=‖mix A w‖ := by
  have cont : Continuous (fun w:Fin M→ℝ => ‖mix A w‖) := by unfold mix; fun_prop
  have ne : (stdSimplex ℝ (Fin M)).Nonempty := ⟨_,wsum (K:=1) hm (fun _ => 0)⟩
  obtain ⟨w,hw,H⟩ := (isCompact_stdSimplex ℝ (Fin M)).exists_isMinOn ne cont.continuousOn
  refine ⟨w,hw,le_antisymm (hull_le _ hw) (le_csInf ⟨_,w,hw.1,hw.2,rfl⟩ ?_)⟩
  rintro _ ⟨u,u0,us,rfl⟩; exact H ⟨u0,us⟩

private theorem col_norm {d M:ℕ} (A:Mat d M) (i:Fin M) : ‖col A i‖≤∑j,|A (i,j)| := by
  classical
  have eq : col A i=∑j:Fin d,PiLp.single 2 j (A (i,j)) := by
    ext k
    simp [col,PiLp.single_apply]
  rw [eq]
  simpa [PiLp.norm_single,Real.norm_eq_abs] using norm_sum_le (Finset.univ:Finset (Fin d)) (fun j => PiLp.single 2 j (A (i,j)))

private theorem mix_bound {d M:ℕ} (A:Mat d M) (w:Fin M→ℝ) :
    ‖mix A w‖≤∑i,|w i| *(∑j,|A (i,j)|) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (col_norm _ _) (abs_nonneg _)

private theorem hull_diff {d M:ℕ} (hm:0<M) (A B:Mat d M) :
    |distHull A-distHull B|≤∑ij:Fin M × Fin d,|A ij-B ij| := by
  have dir (U V:Mat d M) : distHull U-distHull V≤∑ij:Fin M × Fin d,|U ij-V ij| := by
    obtain ⟨w,hw,eq⟩ := attain hm V
    have mixsub : mix U w-mix V w=mix (U-V) w := by
      simp only [mix,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _; rw [←smul_sub]; rfl
    have hv := norm_sub_norm_le (mix U w) (mix V w)
    rw [mixsub] at hv
    have hh := (mix_bound (U-V) w)
    rw [Fintype.sum_prod_type]
    have hs : (∑i,|w i| *∑j,|(U-V) (i,j)|)≤∑i,∑j,|U (i,j)-V (i,j)| := by
      apply Finset.sum_le_sum; intro i _
      rw [abs_of_nonneg (hw.1 i)]
      exact mul_le_of_le_one_left (by positivity) (mem_Icc_of_mem_stdSimplex hw i).2
    rw [eq]; linarith [hull_le U hw]
  apply abs_le.mpr
  have hb := dir B A
  simp_rw [abs_sub_comm (B _) (A _)] at hb
  exact ⟨by linarith,dir A B⟩

private theorem hull_cont {d M:ℕ} (hm:0<M) : Continuous (@distHull d M) := by
  apply (LipschitzWith.of_dist_le_mul (K:=⟨(M:ℝ)*d,by positivity⟩) ?_).continuous
  intro A B
  rw [Real.dist_eq]
  apply (hull_diff hm A B).trans
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun (ij:Fin M × Fin d) _ => norm_le_pi_norm (A-B) ij)
  change _ ≤ ((M:ℝ)*d)*dist A B
  simpa [dist_eq_norm,Real.norm_eq_abs,Fintype.card_prod] using h

private theorem round_weights {M K:ℕ} (hk:0<K) {w:Fin M→ℝ} (hw:w∈stdSimplex ℝ _) :
    ∃ g:Fin M→Fin (K+1), (∑i,|weights g i-w i|)≤2*M/(K:ℝ) := by
  have kr : 0<(K:ℝ) := by exact_mod_cast hk
  let g (i:Fin M) : Fin (K+1) := ⟨⌊(K:ℝ)*w i⌋₊,by
    apply Nat.lt_succ_of_le
    exact Nat.floor_le_of_le (by nlinarith [mul_le_mul_of_nonneg_left (mem_Icc_of_mem_stdSimplex hw i).2 kr.le])⟩
  let y (i:Fin M) := ((g i).val+1:ℝ)
  let S := ∑i,y i
  have hi (i:Fin M) : (K:ℝ)*w i ≤ y i ∧ y i≤K*w i+1 := by
    dsimp [y,g]
    exact ⟨(Nat.lt_floor_add_one _).le,by linarith [Nat.floor_le (mul_nonneg kr.le (hw.1 i))]⟩
  have hsum : ∑i,(K:ℝ)*w i = K := by rw [←Finset.mul_sum,hw.2,mul_one]
  have low : (K:ℝ)≤S := hsum ▸ Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hi i).1)
  have high : S≤(K:ℝ)+M := by
    simpa [Finset.sum_add_distrib,hsum] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hi i).2)
  have spos := kr.trans_le low
  have err (i:Fin M) : |weights g i-w i|≤((y i-K*w i)+w i*(S-K))/S := by
    change |y i/S-w i|≤_
    have eq : y i/S-w i=(y i-w i*S)/S := by field_simp
    rw [eq,abs_div,abs_of_pos spos]
    apply div_le_div_of_nonneg_right _ spos.le
    apply abs_le.mpr
    constructor <;> nlinarith [(hi i).1,mul_nonneg (hw.1 i) (sub_nonneg.mpr low)]
  refine ⟨g,(Finset.sum_le_sum (s:=Finset.univ) (fun i _ => err i)).trans ?_⟩
  rw [←Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,hsum,←Finset.sum_mul,hw.2,one_mul]
  change (S-K+(S-K))/S≤_
  apply (div_le_div_iff₀ spos kr).mpr
  nlinarith [mul_le_mul_of_nonneg_left high kr.le,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg M (α:=ℝ))]

private theorem grid_bound {M d K:ℕ} (hm:0<M) (hk:0<K) (A:Mat d M) {T:ℝ} (b:∀ ij,|A ij|≤T) :
    |grid K A-distHull A|≤(2*(M:ℝ)/K)*(d*T) := by
  classical
  obtain ⟨w,hw,ha⟩ := attain hm A
  obtain ⟨g,hg⟩ := round_weights hk hw
  have low : distHull A≤grid K A := (Finset.le_inf'_iff _ _).mpr (fun g _ => hull_le A (wsum hm g))
  have hi : grid K A≤‖mix A (weights g)‖ := Finset.inf'_le _ (Finset.mem_univ _)
  have eq : mix A (weights g)-mix A w=mix A (weights g-w) := by
    simp only [mix,← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; rw [← sub_smul]; rfl
  have hdiff := norm_sub_norm_le (mix A (weights g)) (mix A w)
  rw [eq] at hdiff
  have row (i:Fin M) : (∑j,|A (i,j)|)≤d*T := by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => b (i,j))
  have cpos : 0≤(d:ℝ)*T := by
    exact (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans (row ⟨0,hm⟩)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin M) _ => mul_le_mul_of_nonneg_left (row i) (abs_nonneg ((weights g-w) i)))
  rw [← Finset.sum_mul] at sum
  have gap := (mix_bound A (weights g-w)).trans (sum.trans (mul_le_mul_of_nonneg_right hg cpos))
  rw [abs_of_nonneg (sub_nonneg.mpr low),ha]; linarith

private noncomputable def index (T:ℕ) (x:ℝ) : Bin T :=
  ⟨max (-((T:ℤ)^2)) (min ((T:ℤ)^2) ⌊(T:ℝ)*x⌋),Finset.mem_Icc.mpr
    ⟨le_max_left ..,max_le (by nlinarith [sq_nonneg (T:ℤ)]) (min_le_left ..)⟩⟩

private theorem index_cell {T:ℕ} (ht:0<T) (x:ℝ) (j:Bin T) :
    index T x=j ↔ x∈cell T j := by
  have tr : 0<(T:ℝ) := by exact_mod_cast ht
  have tz : (0:ℤ)<T := by exact_mod_cast ht
  have sides := Finset.mem_Icc.mp j.property
  have gap : -((T:ℤ)^2)<(T:ℤ)^2 := by nlinarith [sq_pos_of_pos tz]
  have ltj : ⌊(T:ℝ)*x⌋≤j.val ↔ x<((j.val:ℝ)+1)/T := by
    rw [lt_div_iff₀ tr,← Int.lt_add_one_iff,Int.floor_lt]
    push_cast; simp [mul_comm]
  have lej : j.val≤⌊(T:ℝ)*x⌋ ↔ (j.val:ℝ)/T≤x := by
    rw [Int.le_floor,div_le_iff₀ tr,mul_comm]
  rw [Subtype.ext_iff]
  change max (-((T:ℤ)^2)) (min ((T:ℤ)^2) ⌊(T:ℝ)*x⌋)=j.val ↔ _
  by_cases lo:j.val= -((T:ℤ)^2)
  · simp only [cell,if_pos lo,Set.mem_Iio,←ltj]
    omega
  by_cases hi:j.val=(T:ℤ)^2
  · simp only [cell,if_neg lo,if_pos hi,Set.mem_Ici,←lej]
    omega
  · simp only [cell,if_neg lo,if_neg hi,Set.mem_Ico,←ltj,←lej]
    omega

private theorem cell_meas {T:ℕ} (j:Bin T) : MeasurableSet (cell T j) := by
  unfold cell; split <;> try exact measurableSet_Iio
  split <;> first | exact measurableSet_Ici | exact measurableSet_Ico
private theorem index_meas {T:ℕ} (ht:0<T) : Measurable (index T) := by
  apply measurable_to_countable'
  intro j
  convert! cell_meas j using 1
  ext x; exact index_cell ht x j

private noncomputable def val {T:ℕ} (j:Bin T) : ℝ := (j.val:ℝ)/T
private theorem vbound {T:ℕ} (ht:0<T) (j:Bin T) : |val j|≤T := by
  have tr : 0<(T:ℝ) := by exact_mod_cast ht
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp j.property
  have hl : -((T:ℝ)^2)≤(j.val:ℝ) := by exact_mod_cast lo
  have hh : (j.val:ℝ)≤(T:ℝ)^2 := by exact_mod_cast hi
  exact abs_le.mpr ⟨(le_div_iff₀ tr).mpr (by linarith only [hl]),(div_le_iff₀ tr).mpr (by linarith only [hh])⟩

private theorem quant_err {T:ℕ} (ht:0<T) (x:ℝ) : |x-val (index T x)|≤(1+x^2)/T := by
  let j := index T x
  have inCell : x∈cell T j := (index_cell ht x j).mp rfl
  have tr : 0<(T:ℝ) := by exact_mod_cast ht
  have jt : val j*T=j.val := by dsimp [val]; field_simp
  change |x-val j|≤_
  by_cases lo:j.val= -((T:ℤ)^2)
  · simp only [cell,if_pos lo,Set.mem_Iio] at inCell
    have jv : (j.val:ℝ)= -((T:ℝ)^2) := by exact_mod_cast lo
    have right := (lt_div_iff₀ tr).mp inCell
    have ee : val j= -(T:ℝ) := by apply mul_right_cancel₀ tr.ne'; linarith
    rw [ee]
    apply (le_div_iff₀ tr).mpr
    rw [←abs_of_pos tr,←abs_mul,abs_of_pos tr]
    apply abs_le.mpr
    constructor
    · by_cases h:x≤ -(T:ℝ)
      · nlinarith [mul_nonneg (show 0≤ -x by linarith) (show 0≤ -x-T by linarith)]
      · nlinarith [mul_nonneg (show 0≤x+T by linarith) tr.le,sq_nonneg x]
    · nlinarith [sq_nonneg x]
  by_cases hi:j.val=(T:ℤ)^2
  · simp only [cell,if_neg lo,if_pos hi,Set.mem_Ici] at inCell
    have jv : (j.val:ℝ)=(T:ℝ)^2 := by exact_mod_cast hi
    have xx := (div_le_iff₀ tr).mp inCell
    have ee : val j=(T:ℝ) := by apply mul_right_cancel₀ tr.ne'; linarith
    have xt : (T:ℝ)≤x := by apply (mul_le_mul_iff_left₀ tr).mp; linarith
    rw [ee,abs_of_nonneg (sub_nonneg.mpr xt)]
    apply (le_div_iff₀ tr).mpr
    nlinarith [mul_nonneg (show 0≤x by linarith) (sub_nonneg.mpr xt),sq_nonneg (T:ℝ)]
  · simp only [cell,if_neg lo,if_neg hi,Set.mem_Ico] at inCell
    rw [abs_of_nonneg (show 0≤x-val j from sub_nonneg.mpr inCell.1)]
    apply (le_div_iff₀ tr).mpr
    nlinarith [(lt_div_iff₀ tr).mp inCell.2,sq_nonneg x]

private theorem discrete_mean {T d M:ℕ} (ht:0<T) (μ:Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ A:Mat d M,grid (T^2) (fun ij => val (index T (A ij))) ∂law d M μ)=estimate d M T μ := by
  classical
  let κ := Fin M × Fin d
  let q (A:Mat d M) : κ→Bin T := fun ij => index T (A ij)
  let ν := law d M μ
  letI : IsProbabilityMeasure ν := by dsimp [ν,law]; infer_instance
  have qmeas : Measurable q := measurable_pi_lambda _ (fun ij => (index_meas ht).comp (measurable_pi_apply _))
  let G (b:κ→Bin T) := grid (T^2) (fun ij => val (b ij))
  have gmeas : Measurable G := measurable_of_countable _
  have gInt : Integrable G (ν.map q) := by apply Integrable.of_finite
  change (∫ A,G (q A) ∂ν)=_
  rw [←integral_map qmeas.aemeasurable gmeas.aestronglyMeasurable,integral_fintype gInt]
  unfold estimate
  apply Finset.sum_congr rfl
  intro b _
  have event : q ⁻¹' ({b}:Set (κ→Bin T))=Set.univ.pi (fun ij => cell T (b ij)) := by
    ext A
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_univ_pi]
    exact ⟨fun h i => (index_cell ht _ _).mp (congrFun h i),fun h => funext (fun i => (index_cell ht _ _).mpr (h i))⟩
  have prob : (ν.map q).real {b} = ∏ij,μ.real (cell T (b ij)) := by
    simp only [measureReal_def,Measure.map_apply qmeas (measurableSet_singleton b),event,ν,law,Measure.pi_pi,ENNReal.toReal_prod]
    congr 1 <;> first | rfl | apply Subsingleton.elim
  rw [prob]; rfl

private theorem approximation (d M T:ℕ) (hm:0<M) (ht:0<T) (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (sqint:Integrable (fun x:ℝ => x^2) μ) (second:(∫x:ℝ,x^2 ∂μ)≤1) :
    |(∫ A,distHull A ∂law d M μ)-estimate d M T μ|≤4*(d:ℝ)*M/T := by
  classical
  let ν := law d M μ
  letI : IsProbabilityMeasure ν := by dsimp [ν,law]; infer_instance
  let Q (A:Mat d M) : Mat d M := fun ij => val (index T (A ij))
  let F (A:Mat d M) := grid (T^2) (Q A)
  let κ := Fin M × Fin d
  let q (A:Mat d M) (ij:κ) := index T (A ij)
  have qm : Measurable q := measurable_pi_lambda _ (fun ij => (index_meas ht).comp (measurable_pi_apply _))
  let G (b:κ→Bin T) := grid (T^2) (fun ij => val (b ij))
  have Gi : Integrable G (ν.map q) := Integrable.of_finite
  have Fi : Integrable F ν := (integrable_map_measure (measurable_of_countable G).aestronglyMeasurable qm.aemeasurable).mp Gi
  have Fm : Measurable F := (measurable_of_countable G).comp qm
  let b (ij:κ) (A:Mat d M) := (1+(A ij)^2)/(T:ℝ)
  let offset := 2*(d:ℝ)*M/T
  let bound (A:Mat d M) := (∑ij:κ,b ij A)+offset
  have tr : 0<(T:ℝ) := by exact_mod_cast ht
  have point (A:Mat d M) : |distHull A-F A|≤bound A := by
    have d1 := hull_diff hm A (Q A)
    have d2 := grid_bound hm (pow_pos ht 2) (Q A) (fun ij => vbound ht (index T (A ij)))
    have eq : 2*(M:ℝ)/(T^2:ℕ)*(d*T)=offset := by dsimp [offset]; push_cast; field_simp
    rw [eq,abs_sub_comm] at d2
    exact (abs_sub_le (distHull A) (distHull (Q A)) (F A)).trans
      (add_le_add (d1.trans (Finset.sum_le_sum (fun ij _ => quant_err ht (A ij)))) d2)
  have bi (ij:κ) : Integrable (b ij) ν := ((integrable_const _).add
    ((measurePreserving_eval (fun _:κ => μ) ij).integrable_comp_of_integrable sqint)).div_const _
  have Bint : Integrable bound ν := (integrable_finsetSum _ (fun ij _ => bi ij)).add (integrable_const _)
  have diff : Integrable (fun A => distHull A-F A) ν := Bint.mono' ((hull_cont hm).measurable.sub Fm).aestronglyMeasurable
    (ae_of_all _ (fun A => by simpa [Real.norm_eq_abs] using point A))
  have hi : Integrable (@distHull d M) ν := (diff.add Fi).congr (ae_of_all _ (fun A => by simp))
  have bm (ij:κ) : (∫ A,b ij A ∂ν)≤2/(T:ℝ) := by
    have eq := integral_comp_eval (μ:=fun _:κ => μ) (f:=fun x:ℝ => (1+x^2)/T) (by fun_prop) (i:=ij)
    change (∫ A:Mat d M,(1+(A ij)^2)/T ∂Measure.pi (fun _:κ => μ))≤_
    rw [eq,integral_div,integral_add (integrable_const _) sqint]; simp only [integral_const,probReal_univ,one_smul]
    exact div_le_div_of_nonneg_right (by linarith) tr.le
  rw [←discrete_mean ht μ]
  change |(∫ A,distHull A ∂ν)-∫ A,F A ∂ν|≤_
  rw [←integral_sub hi Fi]
  apply (show |∫ A,distHull A-F A ∂ν|≤∫ A,|distHull A-F A| ∂ν by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=ν) (fun A => distHull A-F A)).trans
  apply (integral_mono diff.abs Bint point).trans
  dsimp only [bound]
  rw [integral_add (integrable_finsetSum _ (fun ij _ => bi ij)) (integrable_const _),integral_finsetSum _ (fun ij _ => bi ij)]
  simp only [integral_const,probReal_univ,one_smul]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun ij _ => bm ij)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,nsmul_eq_mul] at sum
  dsimp [κ] at sum
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at sum
  calc
    _ ≤ (M:ℝ)*d*(2/T)+offset := add_le_add sum le_rfl
    _ = _ := by dsimp [offset]; ring

end SimplexCubature

open OMA.S_mo_297667 SimplexCubature MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_297667.main := by
  refine ⟨approximation,?_,?_,?_,?_,?_⟩
  · constructor
    simp [coin,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_two_add_inv_two
  · unfold coin
    exact ((integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))).smul_measure (by norm_num)
  · unfold coin
    rw [integral_smul_measure,integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
    simp [ENNReal.toReal_inv] <;> norm_num
  · exact (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  · have V := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral (by fun_prop)] at V
    simpa using V
