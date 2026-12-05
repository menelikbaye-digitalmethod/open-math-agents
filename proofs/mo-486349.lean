import OMAStatements.S_mo_486349

namespace OMA.S_mo_486349
open Set Function MeasureTheory Filter AddCircle Complex BoundedContinuousFunction
open scoped Topology ENNReal NNReal BigOperators ComplexConjugate
noncomputable section
private abbrev X := UnitAddCircle
private abbrev Y := X × X
private abbrev V := ℤ × ℤ
private abbrev L : Measure X := AddCircle.haarAddCircle
private abbrev m : Measure Y := L.prod L
private def A (t : Y) : Y := ((10:ℤ) • t.1 + t.2, (29:ℤ) • t.1 + (3:ℤ) • t.2)
private theorem Ac : Continuous A := by unfold A; fun_prop
private def U : V ≃+ V where
  toFun k := (10*k.1+29*k.2,k.1+3*k.2)
  invFun k := (3*k.1-29*k.2,-k.1+10*k.2)
  left_inv k := by ext <;> dsimp <;> ring
  right_inv k := by ext <;> dsimp <;> ring
  map_add' x y := by ext <;> dsimp <;> ring
private def freq (j : ℤ) : V := (U.toEquiv ^ j) (0,1)
private theorem fstep (j : ℤ) : freq (j+1) = U (freq j) := by
  simp [freq,show j+1=1+j by omega,zpow_add,Equiv.Perm.mul_apply]
private theorem fback (j : ℤ) : freq (j-1) = U.symm (freq j) := by
  apply U.injective; simpa using (fstep (j-1)).symm
private theorem fzero : freq 0 = (0,1) := by simp [freq]
private def u (n : ℕ) := (freq n).2
private def v (n : ℕ) := (freq (-(n:ℤ))).2
private theorem urec (n : ℕ) : u (n+2) = 13*u (n+1)-u n := by
  simp only [u, Nat.cast_add_one, fstep]; change (10*_+29*_)+3*(_+3*_) = 13*(_+3*_)-_; ring
private theorem vrec (n : ℕ) : v (n+2) = 13*v (n+1)-v n := by
  simp only [v, show (-((n+2:ℕ):ℤ)) = (-(n:ℤ)-1)-1 by push_cast; ring,
    show (-((n+1:ℕ):ℤ)) = -(n:ℤ)-1 by push_cast; ring, fback]; change -(3*_ - 29*_) + 10*(-_+10*_) = 13*(-_+10*_)-_; ring
private theorem rec_pos (w : ℕ → ℤ) (hw : ∀ n, w (n+2) = 13*w (n+1)-w n)
    (h0 : w 0 ≤ w 1) (h1 : 0 ≤ w 1) : ∀ n, 0 ≤ w (n+1) := by
  suffices h : ∀ n, w n ≤ w (n+1) ∧ 0 ≤ w (n+1) from fun n => (h n).2
  intro n; induction n with
  | zero => exact ⟨h0,h1⟩
  | succ n ih => rw [hw]; constructor <;> omega
private theorem baseVals : u 0 = 1 ∧ v 0 = 1 ∧ u 1 = 3 ∧ v 1 = 10 ∧ u 2 = 38 := by
  decide
private theorem sep1 (n : ℕ) : 3*u (n+1) ≤ v (n+1) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := baseVals
  have h := rec_pos (fun k => v k-3*u k) (fun k => by rw [vrec,urec]; ring)
    (by decide) (by decide) n
  omega
private theorem sep2 (n : ℕ) : 3*v n ≤ u (n+1) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := baseVals
  cases n with
  | zero => change 3*v 0 ≤ u 1; omega
  | succ n =>
    have h := rec_pos (fun k => u (k+1)-3*v k)
      (fun k => by rw [show k+2+1=k+1+2 by omega,urec (k+1),vrec]; ring)
      (by decide) (by decide) n
    omega
private def level : ℤ → ℕ
  | .ofNat n => if n=0 then 0 else 2*n-1
  | .negSucc n => 2*(n+1)
private def idx (n : ℕ) : ℤ := if n%2=0 then -((n/2:ℕ):ℤ) else ((n/2+1:ℕ):ℤ)
private theorem index_level (j : ℤ) : idx (level j) = j := by
  cases j with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k => simp [idx,level,Nat.mul_add]; omega
  | negSucc k => simp [idx,level]; omega
private def weight (n : ℕ) := (freq (idx n)).2
private theorem wgrow (n : ℕ) : 3*weight n ≤ weight (n+1) := by
  by_cases he : n%2=0
  · have ho : (n+1)%2≠0 := by omega
    have hq : (n+1)/2=n/2 := by omega
    simpa [weight,idx,he,ho,hq,u,v] using sep2 (n/2)
  · have he' : (n+1)%2=0 := by omega
    have hq : (n+1)/2=n/2+1 := by omega
    simpa [weight,idx,he,he',hq,u,v] using sep1 (n/2)
private def mass (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, weight i
private theorem dom (n : ℕ) : 2*mass n+1 ≤ weight n := by
  induction n with
  | zero => simp [mass,weight,idx,fzero]
  | succ n ih =>
    have hg := wgrow n
    change 2*(∑ i ∈ Finset.range (n+1),weight i)+1 ≤ _
    rw [Finset.sum_range_succ]; change 2*(mass n+weight n)+1 ≤ _; omega
private theorem mass_inc (n : ℕ) : mass (n+1) = mass n + weight n := Finset.sum_range_succ ..
private theorem mbound (n : ℕ) : (n:ℤ) ≤ mass n := by
  induction n with
  | zero => simp [mass]
  | succ n ih => rw [mass_inc,Nat.cast_add_one]; have := dom n; omega

private def char (k : V) (t : Y) : ℂ := fourier k.1 t.1 * fourier k.2 t.2
private theorem cc (k : V) : Continuous (char k) :=
  ((fourier k.1).continuous.comp continuous_fst).mul ((fourier k.2).continuous.comp continuous_snd)
private theorem cadd (k l : V) (t : Y) : char (k+l) t = char k t * char l t := by
  simp only [char,Prod.fst_add,Prod.snd_add,fourier_add]; ring
private theorem cneg (k : V) (t : Y) : char (-k) t = conj (char k t) := by
  simp only [char,Prod.fst_neg,Prod.snd_neg,fourier_neg,map_mul]
private theorem cz (t : Y) : char 0 t = 1 := by simp [char]
private theorem cnorm (k : V) (t : Y) : ‖char k t‖ = 1 := by
  simp [char, fourier_apply,Circle.norm_coe]
private def factor (j : ℤ) (t : Y) : ℝ := 1+(char (freq j) t).re
private theorem fc (j : ℤ) : Continuous (factor j) := continuous_const.add (Complex.continuous_re.comp (cc _))
private theorem fnn (j : ℤ) (t : Y) : 0 ≤ factor j t := by
  have h := abs_le.1 (Complex.abs_re_le_norm (char (freq j) t))
  rw [cnorm] at h
  unfold factor; linarith [h.1]
private def density (J : Finset ℤ) (t : Y) : ℝ := ∏ j ∈ J, factor j t
private theorem dc (J : Finset ℤ) : Continuous (density J) := continuous_finsetProd _ (fun j _ => fc j)
private theorem dnn (J : Finset ℤ) (t : Y) : 0 ≤ density J t := Finset.prod_nonneg (fun j _ => fnn j t)
private def moment (J : Finset ℤ) (k : V) : ℂ := ∫ t, (density J t:ℂ) * char k t ∂m
private theorem mint (J : Finset ℤ) (k : V) : Integrable (fun t => (density J t:ℂ) * char k t) m :=
  ((Complex.continuous_ofReal.comp (dc J)).mul (cc k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private theorem int_four (k : ℤ) : (∫ t : X, (fourier k t : ℂ) ∂L) = if k=0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T:=(1:ℝ)) k) 0
  simpa [fourierCoeff,Pi.single_apply,eq_comm] using h
private theorem mom_empty (k : V) : moment ∅ k = if k=0 then 1 else 0 := by
  simp only [moment,density,Finset.prod_empty,Complex.ofReal_one,one_mul,char]
  rw [integral_prod_mul,int_four,int_four]
  rcases k with ⟨a,b⟩; by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb,Prod.ext_iff]
private theorem mom_insert {J : Finset ℤ} {j : ℤ} (hj : j ∉ J) (k : V) :
    moment (insert j J) k = moment J k + (moment J (k+freq j) + moment J (k-freq j))/2 := by
  have e (t : Y) : (density (insert j J) t:ℂ)*char k t =
      (density J t:ℂ)*char k t +
      ((density J t:ℂ)*char (k+freq j) t + (density J t:ℂ)*char (k-freq j) t)/2 := by
    simp only [density,Finset.prod_insert hj,Complex.ofReal_mul, factor, Complex.ofReal_add,
      Complex.ofReal_one, Complex.re_eq_add_conj,sub_eq_add_neg,cadd,cneg]
    ring
  unfold moment; simp_rw [e,div_eq_mul_inv]
  rw [integral_add,integral_mul_const,integral_add]
  all_goals first | exact mint .. | exact ((mint J (k+freq j)).add (mint J (k-freq j))).mul_const _


private def low (J : Finset ℤ) (n : ℕ) := J.filter (fun j => level j < n)
private theorem low0 (J : Finset ℤ) : low J 0 = ∅ := by simp [low]
private theorem low_step (J : Finset ℤ) (n : ℕ) :
    low J (n+1) = if idx n ∈ J ∧ level (idx n) = n then insert (idx n) (low J n) else low J n := by
  classical
  ext j
  have hj : level j = n → j = idx n := fun h => h ▸ (index_level j).symm
  split_ifs with h
  · simp only [low,Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨hJ,hl⟩; by_cases he : level j=n
      · exact Or.inl (hj he)
      · exact Or.inr ⟨hJ,by omega⟩
    · rintro (rfl|⟨hJ,hl⟩)
      · exact ⟨h.1,by omega⟩
      · exact ⟨hJ,by omega⟩
  · simp only [low,Finset.mem_filter]
    constructor
    · rintro ⟨hJ,hl⟩; refine ⟨hJ,?_⟩
      by_contra! hc
      have hj' := hj (by omega)
      subst j; exact h ⟨hJ,by omega⟩
    · rintro ⟨hJ,hl⟩; exact ⟨hJ,by omega⟩
private theorem high (J : Finset ℤ) (n : ℕ) (k : V) (hk : mass n < |k.2|) :
    moment (low J n) k = 0 := by
  induction n generalizing k with
  | zero =>
    rw [low0,mom_empty,if_neg]
    rintro rfl; simp [mass] at hk
  | succ n ih =>
    rw [mass_inc] at hk
    have hm := mbound n; have hw := dom n
    rw [low_step]; split_ifs with h
    · rw [mom_insert (by simp [low,h.2])]
      have h1 := ih k (by omega)
      have h2 := ih (k+freq (idx n)) (by change mass n < |k.2 + weight n|; simp only [lt_abs] at *; omega)
      have h3 := ih (k-freq (idx n)) (by change mass n < |k.2 - weight n|; simp only [lt_abs] at *; omega)
      rw [h1,h2,h3]; norm_num
    · exact ih k (by omega)
private theorem stable_step (J : Finset ℤ) (n : ℕ) (k : V) (hk : |k.2| ≤ mass n) :
    moment (low J (n+1)) k = moment (low J n) k := by
  rw [low_step]; split_ifs with h
  · rw [mom_insert (by simp [low,h.2])]
    have hd := dom n
    rw [high J n (k+freq (idx n)) (by change mass n < |k.2+weight n|; simp only [lt_abs, abs_le] at *; omega),
      high J n (k-freq (idx n)) (by change mass n < |k.2-weight n|; simp only [lt_abs, abs_le] at *; omega)]
    ring
  · rfl
private theorem stable (J : Finset ℤ) {b : ℕ} (k : V) (hb : |k.2| ≤ mass b) :
    moment J k = moment (low J b) k := by
  have hs (n) (hn : b≤n) : moment (low J n) k = moment (low J b) k ∧ |k.2| ≤ mass n := by
    induction n,hn using Nat.le_induction with
    | base => exact ⟨rfl,hb⟩
    | succ n hn ih =>
      refine ⟨(stable_step J n k ih.2).trans ih.1,?_⟩
      rw [mass_inc]; have := dom n; have := mbound n; omega
  let N := max b (J.sup level + 1)
  have he : low J N = J := Finset.filter_true_of_mem (fun j hj => by
    have h := Finset.le_sup (f:=level) hj
    dsimp [N]; omega)
  simpa [he] using (hs N (le_max_left ..)).1
private theorem horizontal (J : Finset ℤ) (a : ℤ) :
    moment J (a,0) = if a=0 then 1 else 0 := by
  rw [stable J (b:=0) (a,0) (by simp [mass]),low0,mom_empty]; simp
private theorem vertical (J : Finset ℤ) (hj : 0 ∈ J) : moment J (0,1) = 1/2 := by
  have he : low J 1 = {0} := by
    rw [show 1=0+1 by rfl,low_step,low0]; simp [idx,level,hj]
  rw [stable J (b:=1) (0,1) (by decide),he,show ({0}:Finset ℤ)=insert 0 ∅ by rfl,
    mom_insert (by simp),fzero]
  norm_num [mom_empty,Prod.ext_iff]
private def shift (J : Finset ℤ) := J.image (fun j => j+1)
private theorem shift_mom (J : Finset ℤ) (k : V) : moment (shift J) (U k) = moment J k := by
  induction J using Finset.induction_on generalizing k with
  | empty => simp [shift,mom_empty]
  | @insert j J hj ih =>
    have hj' : j+1 ∉ shift J := by simpa [shift] using hj
    rw [shift,Finset.image_insert]; change moment (insert _ (shift J)) _ = _
    rw [mom_insert hj',mom_insert hj,fstep,← map_add,← map_sub,ih,ih,ih]
private def window (n : ℕ) := Finset.Icc (-(n:ℤ)) (n:ℤ)
private theorem low_eq {J K : Finset ℤ} {b : ℕ}
    (h : ∀ j, level j < b → j ∈ J ∧ j ∈ K) : low J b = low K b := by
  ext j
  simp only [low,Finset.mem_filter]
  exact ⟨fun ⟨_,hl⟩ => ⟨(h j hl).2,hl⟩,fun ⟨_,hl⟩ => ⟨(h j hl).1,hl⟩⟩
private theorem eventually_shift (k : V) :
    ∀ᶠ n : ℕ in atTop, moment (window n) (U k) = moment (window n) k := by
  let b := (U k).2.natAbs
  have hb : |(U k).2| ≤ mass b := by simpa [b,Int.natCast_natAbs] using mbound b
  filter_upwards [eventually_ge_atTop (b+2)] with n hn
  rw [← shift_mom (window n) k,stable _ _ hb,stable (shift _) _ hb]
  congr 1
  apply low_eq
  intro j hj
  have hidx := index_level j
  have bound : -(b:ℤ)-1 ≤ j ∧ j ≤ (b:ℤ)+1 := by
    rw [← hidx]; unfold idx; split_ifs <;> constructor <;> omega
  constructor
  · exact Finset.mem_Icc.2 ⟨by omega,by omega⟩
  · exact Finset.mem_image.2 ⟨j-1,Finset.mem_Icc.2 ⟨by omega,by omega⟩,by omega⟩


private def rho (J : Finset ℤ) := m.withDensity (fun t => ENNReal.ofReal (density J t))
private theorem dens_int (J : Finset ℤ) : ∫ t, density J t ∂m = 1 := by
  have h := horizontal J 0
  change moment J 0 = _ at h
  have hc : (∫ t, (density J t:ℂ) ∂m) = 1 := by simpa [moment,cz] using h
  rw [integral_complex_ofReal] at hc
  exact_mod_cast hc
private instance (J : Finset ℤ) : IsProbabilityMeasure (rho J) := by
  constructor
  rw [rho,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((dc J).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (ae_of_all _ (dnn J)),dens_int]
  simp
private theorem rho_mom (J : Finset ℤ) (k : V) : ∫ t, char k t ∂rho J = moment J k := by
  rw [rho,integral_withDensity_eq_integral_toReal_smul (f:=fun t => ENNReal.ofReal (density J t))
    (ENNReal.measurable_ofReal.comp (dc J).measurable) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  unfold moment; congr 1; funext t; rw [ENNReal.toReal_ofReal (dnn J t),Complex.real_smul]

private def B {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (c : Z → ℂ) (hc : Continuous c) :
    Z →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact ⟨c,hc⟩
open BoundedContinuousFunction in
private theorem test_ext {Z I : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [CompleteSpace Z] [SecondCountableTopology Z] [AddCommGroup I]
    (c : I → Z →ᵇ ℂ) (h0 : c 0 = 1) (ha : ∀ k l, c (k+l) = c k*c l)
    (hn : ∀ k, c (-k) = star (c k))
    (hsep : ∀ x y : Z, x ≠ y → ∃ k, c k x ≠ c k y)
    {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (heq : ∀ k, ∫ x, c k x ∂μ = ∫ x, c k x ∂ν) : μ = ν := by
  let A : StarSubalgebra ℂ (Z →ᵇ ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (range c)
      star_mem' := by
        change Algebra.adjoin ℂ (range c) ≤ star (Algebra.adjoin ℂ (range c))
        apply Algebra.adjoin_le
        rintro _ ⟨k,rfl⟩
        exact Algebra.subset_adjoin ⟨-k,hn k⟩ }
  apply ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable (A:=A)
  · intro x y h
    obtain ⟨k,hk⟩ := hsep x y h
    exact ⟨(c k).toContinuousMap,⟨(c k).toContinuousMap,⟨c k,Algebra.subset_adjoin (mem_range_self k),rfl⟩,rfl⟩,hk⟩
  · intro f hf
    have e : (Algebra.adjoin ℂ (range c)).toSubmodule = Submodule.span ℂ (range c) := by
      apply Algebra.adjoin_eq_span_of_subset
      refine Subset.trans ?_ Submodule.subset_span
      intro x hx
      exact Submonoid.closure_induction (fun _ h => h) ⟨0,h0⟩
        (fun _ _ _ _ ⟨a,ha'⟩ ⟨b,hb'⟩ => ⟨a+b,by rw [ha,ha',hb']⟩) hx
    have hs : f ∈ Submodule.span ℂ (range c) := e ▸ hf
    clear hf
    induction hs using Submodule.span_induction with
    | mem x hx => obtain ⟨k,rfl⟩ := hx; exact heq k
    | zero => simp
    | add f g hf hg h1 h2 =>
      simpa only [BoundedContinuousFunction.add_apply,integral_add (f.integrable _) (g.integrable _)] using congrArg₂ (·+·) h1 h2
    | smul a f hf h =>
      simpa only [BoundedContinuousFunction.smul_apply,smul_eq_mul,integral_const_mul] using congrArg (a*·) h

private theorem circ_sep {x y : X} (h : x ≠ y) : (fourier 1 x : ℂ) ≠ fourier 1 y := by
  intro he; apply h; apply injective_toCircle (by norm_num : (1:ℝ)≠0)
  apply Subtype.ext; simpa only [fourier_one] using he
private theorem tor_ext {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k, ∫ t, char k t ∂μ = ∫ t, char k t ∂ν) : μ=ν := by
  apply test_ext (fun k => B (char k) (cc k)) _ _ _ _ h
  · ext x; exact cz x
  · intro k l; ext x; exact cadd k l x
  · intro k; ext x; exact cneg k x
  · intro x y hxy
    by_cases h1 : x.1=y.1
    · have h2 : x.2≠y.2 := fun he => hxy (Prod.ext h1 he)
      exact ⟨(0,1),by simpa [B,char] using circ_sep h2⟩
    · exact ⟨(1,0),by simpa [B,char] using circ_sep h1⟩
private theorem circ_ext {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k : ℤ, ∫ x:X, (fourier k x:ℂ) ∂μ = ∫ x:X, (fourier k x:ℂ) ∂ν) : μ=ν := by
  apply test_ext (fun k : ℤ => B (fourier k) (fourier k).continuous) _ _ _ _ h
  · ext x; exact fourier_zero
  · intro k l; ext x; exact fourier_add
  · intro k; ext x; exact fourier_neg
  · exact fun x y h => ⟨1,circ_sep h⟩

private theorem pullchar (k : V) (t : Y) : char k (A t) = char (U k) t := by
  change _ = char (10*k.1+29*k.2,k.1+3*k.2) t
  simp only [char,A,fourier_apply,zsmul_add,smul_smul,add_zsmul,toCircle_add,Circle.coe_mul]
  rw [mul_comm k.1 10,mul_comm k.2 29,mul_comm k.2 3]; ring

private theorem counter : ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ Measure.map A μ=μ ∧
    Measure.map Prod.fst μ=L ∧ μ≠m := by
  let seq (n : ℕ) : ProbabilityMeasure Y := ⟨rho (window n),inferInstance⟩
  obtain ⟨p,s,hs,hl⟩ := CompactSpace.tendsto_subseq seq
  let μ : Measure Y := p
  have test (k : V) : Tendsto (fun n => moment (window (s n)) k) atTop (𝓝 (∫ t, char k t ∂μ)) := by
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hl (B (char k) (cc k))
    change Tendsto (fun n => ∫ t, char k t ∂rho (window (s n))) atTop (𝓝 (∫ t, char k t ∂μ)) at ht
    simpa only [rho_mom] using ht
  refine ⟨μ,p.prop,?_,?_,?_⟩
  · apply tor_ext; intro k
    rw [integral_map Ac.aemeasurable (cc k).aestronglyMeasurable]
    simp_rw [pullchar]
    have he : (fun n => moment (window (s n)) (U k)) =ᶠ[atTop] (fun n => moment (window (s n)) k) := hs.tendsto_atTop.eventually (eventually_shift k)
    exact tendsto_nhds_unique ((test (U k)).congr' he) (test k)
  · apply circ_ext; intro k
    rw [integral_map measurable_fst.aemeasurable (fourier k).continuous.aestronglyMeasurable,int_four]
    have ht := test (k,0)
    simp only [horizontal] at ht
    simpa [char] using tendsto_nhds_unique ht tendsto_const_nhds
  · intro he
    have ht := test (0,1)
    have h0 (n : ℕ) : (0:ℤ) ∈ window (s n) := Finset.mem_Icc.2 ⟨by omega,by omega⟩
    simp only [vertical _ (h0 _),he] at ht
    have hv : (∫ t, char (0,1) t ∂m) = 0 := by
      simpa [moment,density] using mom_empty (0,1)
    rw [hv] at ht
    have hfalse : (1/2:ℂ)=0 := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at hfalse
end
end OMA.S_mo_486349
open OMA.S_mo_486349 in
theorem OMA.solution : type_of% @OMA.S_mo_486349.main := by
  intro h
  obtain ⟨μ,hp,hi,hf,hn⟩ := counter
  apply hn
  apply h 10 1 29 3 (by norm_num) μ hp _ hf
  have he : (fun x : Y => ((10:ℤ) • x.1 + (1:ℤ) • x.2, (29:ℤ) • x.1 + (3:ℤ) • x.2)) = A := by
    funext x; simp only [A,one_zsmul]
  rw [he]; exact hi
