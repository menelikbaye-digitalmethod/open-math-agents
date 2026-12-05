import OMAStatements.S_mo_495419

open MeasureTheory ProbabilityTheory Matrix Polynomial OMA.S_mo_495419
namespace HarmonicGaussianSpectra

private theorem leftHerm {n m:ℕ} (r:Sample n m) : (leftGram r).IsHermitian := by
  change _ = _; simp [leftGram]

private theorem wpos {n:ℕ} (i:Fin n) : 0 < weight i := by unfold weight; positivity
private theorem hp {n:ℕ} (hn : 0 < n) : 0 < harm n :=
  Finset.sum_pos' (fun i _ => (wpos i).le) ⟨⟨0,hn⟩,Finset.mem_univ _,wpos _⟩
private theorem antiw (n:ℕ) : Antitone (@weight n) := by
  intro i j h
  apply inv_anti₀ (by positivity)
  have he : i.val ≤ j.val := h
  exact_mod_cast Nat.add_le_add_right he 1

private noncomputable def ix (n:ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

private theorem eig_ix {n m:ℕ} (r:Sample n m) (i:Fin n) :
    (leftHerm r).eigenvalues (ix n i)=eig r i := by simp [eig,ix,Matrix.IsHermitian.eigenvalues]

private theorem eig_pos {n m:ℕ} (r:Sample n m) (i:Fin n) : 0 ≤ eig r i := by
  rw [← eig_ix]
  have H : (leftGram r).PosSemidef := by simpa [leftGram] using Matrix.posSemidef_self_mul_conjTranspose (dataMat r)
  exact H.eigenvalues_nonneg _

private theorem eig_anti {n m:ℕ} (r:Sample n m) : Antitone (eig r) := fun _ _ h =>
  (leftHerm r).eigenvalues₀_antitone h

private theorem poly_link {n m:ℕ} (r:Sample n m) :
    X^n * ((dataMat r)ᵀ * dataMat r).charpoly =
        X^m * ∏ i : Fin n, (X - Polynomial.C (eig r i)) := by
  have E := Matrix.charpoly_mul_comm' (dataMat r)ᵀ (dataMat r)
  rw [Fintype.card_fin,Fintype.card_fin] at E
  rw [E]
  congr 1
  change (leftGram r).charpoly=_
  rw [(leftHerm r).charpoly_eq]
  simpa only [eig_ix,RCLike.ofReal_real_eq_id,id_eq] using ((ix n).prod_comp (fun j => X - Polynomial.C ((leftHerm r).eigenvalues j))).symm

private theorem frame {n m:ℕ} (r:Sample n m) : ∃ U : Matrix (Fin n) (Fin n) ℝ,
    U*Uᵀ=1 ∧ Uᵀ*U=1 ∧ leftGram r * U=U * diagonal (eig r) := by
  let V : Matrix (Fin n) (Fin n) ℝ := (leftHerm r).eigenvectorUnitary
  let U : Matrix (Fin n) (Fin n) ℝ := fun i j => V i (ix n j)
  have H : V*Vᵀ=1 := by simpa only [V,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self (leftHerm r).eigenvectorUnitary
  have E : U*Uᵀ=1 := by
    ext i j
    calc
      _ = ∑ k, V i k * V j k := (ix n).sum_comp _
      _ = _ := congrFun (congrFun H i) j
  refine ⟨U,E,mul_eq_one_comm.mp E,?_⟩
  ext i j
  have HH := congrFun ((leftHerm r).mulVec_eigenvectorBasis (ix n j)) i
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  simpa only [Matrix.mulVec,dotProduct,U,V,
    Matrix.IsHermitian.eigenvectorUnitary_apply,Pi.smul_apply,smul_eq_mul,eig_ix,mul_comm] using HH

private def frob {n:ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i,∑ j,(A i j)^2

private theorem frob_trace {n:ℕ} (A:Matrix (Fin n) (Fin n) ℝ) : frob A=(A*Aᵀ).trace := by
  simp [frob,Matrix.trace,Matrix.mul_apply,pow_two]

private theorem frob_mul {n:ℕ} (A U:Matrix (Fin n) (Fin n) ℝ) (hu:U*Uᵀ=1) :
    frob (A*U)=frob A := by
  rw [frob_trace,frob_trace,Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U,hu,Matrix.one_mul]

private theorem perm_cost {n:ℕ} {a d:Fin n→ℝ} (ha : Antitone a) (hd : Antitone d)
    (s : Equiv.Perm (Fin n)) :
    ∑ i,(a i-d i)^2 ≤ ∑ i,(a (s i)-d i)^2 := by
  have h := (hd.monovary ha).sum_mul_comp_perm_le_sum_mul (σ:=s)
  have ex (p q:ℝ) : (p-q)^2=p^2+q^2-2*(q*p) := by ring
  simp only [ex,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  have same := Equiv.sum_comp s (fun i => (a i)^2)
  linarith

private theorem min_cost {n:ℕ} {a d:Fin n→ℝ} (ha : Antitone a) (hd : Antitone d)
    {P : Matrix (Fin n) (Fin n) ℝ} (hp : P∈doublyStochastic ℝ (Fin n)) :
    ∑ i,(a i-d i)^2 ≤ ∑ i,∑ j,P i j*(a j-d i)^2 := by
  classical
  obtain ⟨w,hw,tot,repr⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hp
  let f (i j:Fin n) := (a j-d i)^2
  have perm (s:Equiv.Perm (Fin n)) (i:Fin n) :
      ∑ j,s.permMatrix ℝ i j * f i j = f i (s i) := by simp [Equiv.toPEquiv_apply]
  calc
    _ = ∑ s,w s*(∑ i,f i i) := by rw [← Finset.sum_mul,tot,one_mul]
    _ ≤ ∑ s,w s*(∑ i,f i (s i)) := Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (perm_cost ha hd s) (hw s))
    _ = _ := by
      have entry (i j:Fin n) : P i j=∑ s,w s*s.permMatrix ℝ i j := by
        rw [← repr,Matrix.sum_apply]; rfl
      change (∑ s,w s*∑ i,f i (s i)) = ∑ i,∑ j,P i j*f i j
      simp_rw [entry,Finset.sum_mul,mul_assoc]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (f:=fun s i => w s * f i (s i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,perm]


private theorem det_bounds {n m:ℕ} (r:Sample n m) :
    (∑ i,(eig r i-weight i)^2) ≤ frob (leftGram r - diagonal weight) ∧
    (∑ i,Real.sqrt (eig r i)) ≤ ∑ i,Real.sqrt (leftGram r i i) := by
  classical
  obtain ⟨U,hu,hv,he⟩ := frame r
  let P : Matrix (Fin n) (Fin n) ℝ := fun i j => (U i j)^2
  have row (i:Fin n) : ∑ j,P i j=1 := by simpa [P,mul_apply,pow_two] using congrFun (congrFun hu i) i
  have col (j:Fin n) : ∑ i,P i j=1 := by simpa [P,mul_apply,pow_two] using congrFun (congrFun hv j) j
  have sto : P ∈ doublyStochastic ℝ (Fin n) :=
    mem_doublyStochastic_iff_sum.mpr ⟨fun i j => sq_nonneg _,row,col⟩
  constructor
  · apply (min_cost (eig_anti r) (antiw n) sto).trans_eq
    rw [← frob_mul _ U hu]
    simp only [frob,Matrix.sub_mul,he,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,P]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · have de : leftGram r=(U*diagonal (eig r))*Uᵀ := by rw [← he,Matrix.mul_assoc,hu,Matrix.mul_one]
    have diag (i:Fin n) : leftGram r i i=∑ j,P i j*eig r j := by
      conv_lhs => rw [de]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal,Matrix.transpose_apply,P]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc
      _ = ∑ j,∑ i,P i j*Real.sqrt (eig r j) := by simp_rw [← Finset.sum_mul,col,one_mul]
      _ = ∑ i,∑ j,P i j*Real.sqrt (eig r j) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by
        rw [diag]
        apply Real.le_sqrt_of_sq_le
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => U i j) (fun j => U i j*Real.sqrt (eig r j))
        have z (j:Fin n) : U i j*(U i j*Real.sqrt (eig r j))=P i j*Real.sqrt (eig r j) := by dsimp [P]; ring
        simp_rw [z, mul_pow,Real.sq_sqrt (eig_pos r _)] at h
        rwa [show ∑ j,(U i j)^2=1 from row i,one_mul] at h)

private noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1
private noncomputable abbrev column (n:ℕ) := Measure.pi (fun _ : Fin n => γ)
private instance law_prob (n m:ℕ) : IsProbabilityMeasure (law n m) := by unfold law; infer_instance
private noncomputable abbrev cross {n:ℕ} (i j:Fin n) (x:Fin n→ℝ) := x i*x j
private noncomputable def total {n m:ℕ} (i j:Fin n) (r:Sample n m) := ∑ s,cross i j (r s)
private noncomputable def fourth : ℝ := ∫ x:ℝ,x^4 ∂γ

private theorem coordLp {n:ℕ} (i:Fin n) : MemLp (fun x:Fin n→ℝ => x i) 4 (column n) :=
  (memLp_id_gaussianReal' 4 (by norm_num)).comp_measurePreserving (measurePreserving_eval _ i)

private theorem crossLp {n:ℕ} (i j:Fin n) : MemLp (cross i j) 2 (column n) := by
  haveI : ENNReal.HolderTriple 4 4 2 := ⟨by apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp; norm_num [ENNReal.toReal_add]⟩
  exact (coordLp j).mul' (coordLp i)

private theorem int_cross {n:ℕ} (i j:Fin n) : ∫ x,cross i j x ∂column n=if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simp only [if_true,cross,← pow_two]
    rw [integral_comp_eval (μ:=fun _ : Fin n => γ) (f:=fun a:ℝ => a^2) (by fun_prop)]
    have V := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral (by fun_prop)] at V
    simpa [γ] using V
  · rw [if_neg h]
    have I := (iIndepFun_pi (μ:=fun _ : Fin n => γ) (X:=fun _ => id) (fun _ => aemeasurable_id)).indepFun h
    have e := I.integral_fun_mul_eq_mul_integral (coordLp i).aestronglyMeasurable (coordLp j).aestronglyMeasurable
    change (∫ x,cross i j x ∂column n)=(∫ x:Fin n→ℝ,x i ∂column n)*(∫ x:Fin n→ℝ,x j ∂column n) at e
    simpa [column,integral_eval,γ] using e

private theorem int_fourth {n:ℕ} (i:Fin n) : ∫ x:Fin n→ℝ,(x i)^4 ∂column n=fourth :=
  integral_comp_eval (μ:=fun _ : Fin n => γ) (i:=i) (f:=fun a:ℝ => a^4) (by fun_prop)

private theorem fourth_ig {n:ℕ} (i:Fin n) : Integrable (fun x:Fin n→ℝ => (x i)^4) (column n) := by
  have h := (crossLp i i).integrable_sq
  convert h using 2; unfold cross; ring

private theorem cross_var {n:ℕ} (i j:Fin n) : variance (cross i j) (column n) ≤ fourth := by
  apply (variance_le_expectation_sq (crossLp i j).aestronglyMeasurable).trans
  calc
    _ ≤ ∫ x:Fin n→ℝ, ((x i)^4+(x j)^4)/2 ∂column n := by
      apply integral_mono (crossLp i j).integrable_sq (((fourth_ig i).add (fourth_ig j)).div_const _)
      intro x
      change (x i*x j)^2 ≤ ((x i)^4+(x j)^4)/2
      nlinarith [sq_nonneg ((x i)^2-(x j)^2)]
    _ = _ := by rw [integral_div,integral_add (fourth_ig i) (fourth_ig j),int_fourth,int_fourth]; ring

private theorem totalLp {n m:ℕ} (i j:Fin n) : MemLp (@total n m i j) 2 (law n m) := by
  apply memLp_finsetSum
  intro s _
  exact (crossLp i j).comp_measurePreserving (measurePreserving_eval _ s)

private theorem int_total {n m:ℕ} (i j:Fin n) :
    ∫ r:Sample n m,total i j r ∂law n m = (m:ℝ)*(if i=j then 1 else 0) := by
  unfold total
  rw [integral_finsetSum]
  · simp_rw [show ∀ s:Fin m, (∫ r:Sample n m, cross i j (r s) ∂law n m) =
        ∫ x,cross i j x ∂column n from fun s => integral_comp_eval (crossLp i j).aestronglyMeasurable]
    simp [int_cross]
  · intro s _
    exact ((crossLp i j).comp_measurePreserving (measurePreserving_eval _ s)).integrable (by norm_num)

private theorem int_total_err {n m:ℕ} (i j:Fin n) :
    ∫ r:Sample n m,(total i j r-(m:ℝ)*(if i=j then 1 else 0))^2 ∂law n m ≤ (m:ℝ)*fourth := by
  rw [← int_total,← variance_eq_integral (totalLp i j).aemeasurable]
  have v := variance_sum_pi (μ:=fun _ : Fin m => column n) (X:=fun _ => cross i j) (fun _ => crossLp i j)
  have eq : (∑ s:Fin m, fun r:Sample n m => cross i j (r s)) = total i j := by funext r; simp [total,Finset.sum_apply]
  rw [eq] at v
  change variance (@total n m i j) (law n m) = _ at v
  rw [v]
  simpa using mul_le_mul_of_nonneg_left (cross_var i j) (Nat.cast_nonneg m:0≤(m:ℝ))

private theorem entry {n m:ℕ} (hm : 0 < m) (r:Sample n m) (i j:Fin n) :
    leftGram r i j=(Real.sqrt (weight i)*Real.sqrt (weight j)/(m:ℝ))*total i j r := by
  have sm : Real.sqrt (m:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  simp only [leftGram,Matrix.mul_apply,Matrix.transpose_apply,dataMat,Real.sqrt_div (wpos _).le,total,cross,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg m)]
  ring

private theorem entry_err {n m:ℕ} (hm : 0 < m) (r:Sample n m) (i j:Fin n) :
    ((leftGram r-diagonal weight : Matrix (Fin n) (Fin n) ℝ) i j)^2 =
      (weight i*weight j/(m:ℝ)^2)*(total i j r-(m:ℝ)*(if i=j then 1 else 0))^2 := by
  have mm : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  rw [Matrix.sub_apply,entry hm]
  by_cases h : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,if_true,mul_one,← pow_two,Real.sq_sqrt (wpos i).le]
    field_simp
  · simp only [Matrix.diagonal_apply_ne _ h,if_neg h,mul_zero,sub_zero,mul_pow,div_pow,Real.sq_sqrt (wpos _).le]

private theorem error_ig {n m:ℕ} (i j:Fin n) :
    Integrable (fun r:Sample n m => (total i j r-(m:ℝ)*(if i=j then 1 else 0))^2) (law n m) :=
  ((totalLp i j).sub (memLp_const _)).integrable_sq

private theorem frob_ig {n m:ℕ} (hm : 0 < m) :
    Integrable (fun r:Sample n m => frob (leftGram r-diagonal weight)) (law n m) := by
  unfold frob
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  simp_rw [entry_err hm]
  exact (error_ig i j).const_mul _

private theorem frob_mean {n m:ℕ} (hm : 0 < m) :
    ∫ r:Sample n m,frob (leftGram r-diagonal weight) ∂law n m ≤ fourth*harm n^2/m := by
  have mm : (0:ℝ) < m := by exact_mod_cast hm
  let c (i j:Fin n) := weight i*weight j/(m:ℝ)^2
  have ig (i j:Fin n) : Integrable (fun r:Sample n m => c i j*(total i j r-(m:ℝ)*(if i=j then 1 else 0))^2) (law n m) :=
    (error_ig i j).const_mul _
  simp only [frob,entry_err hm]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ig i j))]
  simp_rw [integral_finsetSum _ (fun j _ => ig _ j),integral_const_mul]
  calc
    _ ≤ ∑ i:Fin n,∑ j:Fin n,c i j*((m:ℝ)*fourth) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (int_total_err i j) (by dsimp [c]; positivity [wpos i,wpos j])))
    _ = _ := by
      have e (i j:Fin n) : c i j*((m:ℝ)*fourth) = weight i*weight j*(fourth/m) := by
        dsimp [c]; field_simp
      simp only [e,← Finset.sum_mul,← Finset.mul_sum,harm]
      ring

private theorem sum_roots (n:ℕ) : ∑ i:Fin n,Real.sqrt (weight i) ≤ 2*Real.sqrt (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Nat.cast_succ]
    change (∑ i:Fin n,Real.sqrt (weight i)) + Real.sqrt (((n:ℝ)+1)⁻¹) ≤ _
    rw [Real.sqrt_inv]
    have h : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have h' : Real.sqrt (n:ℝ) ≤ Real.sqrt ((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have aux : (Real.sqrt ((n:ℝ)+1))⁻¹ ≤ 2*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n) := by
      rw [inv_le_iff_one_le_mul₀ h]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity),
        sq_nonneg (Real.sqrt ((n:ℝ)+1)-Real.sqrt n)]
    linarith

private noncomputable def bulk {n m:ℕ} (r:Sample n m) : ℝ :=
  ∑ i:Fin n,(Real.sqrt (weight i)/2)*(1+total i i r/m)

private theorem tot_pos {n m:ℕ} (r:Sample n m) (i:Fin n) : 0≤total i i r := by
  unfold total
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

private theorem bulk_pos {n m:ℕ} (r:Sample n m) : 0≤bulk r := by
  unfold bulk
  apply Finset.sum_nonneg
  intro i _
  positivity [tot_pos r i]

private theorem bulk_bound {n m:ℕ} (hm : 0 < m) (r:Sample n m) :
    (∑ i,Real.sqrt (eig r i)) ≤ bulk r := by
  apply (det_bounds r).2.trans
  apply Finset.sum_le_sum
  intro i _
  have g : 0≤total i i r/(m:ℝ) := div_nonneg (tot_pos r i) (Nat.cast_nonneg m)
  have he : leftGram r i i=weight i*(total i i r/m) := by
    rw [entry hm,← pow_two,Real.sq_sqrt (wpos _).le]; ring
  rw [he,Real.sqrt_mul (wpos i).le]
  have z : Real.sqrt (total i i r/m) ≤ (1+total i i r/m)/2 := by
    nlinarith [sq_nonneg (Real.sqrt (total i i r/m)-1),Real.sq_sqrt g]
  nlinarith [mul_le_mul_of_nonneg_left z (Real.sqrt_nonneg (weight i))]

private theorem bulk_ig {n m:ℕ} : Integrable (@bulk n m) (law n m) := by
  apply integrable_finsetSum
  intro i _
  exact (integrable_const (1:ℝ) |>.add (((totalLp i i).integrable (by norm_num)).div_const _)).const_mul _

private theorem bulk_mean {n m:ℕ} (hm : 0 < m) : ∫ r:Sample n m,bulk r ∂law n m ≤ 2*Real.sqrt n := by
  have mm : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  unfold bulk
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,integral_add (integrable_const _) (((totalLp _ _).integrable (by norm_num)).div_const _),
      integral_const,integral_div,int_total]
    simpa [mm,show (1:ℝ)+1=2 by norm_num] using sum_roots n
  · intro i _
    exact (integrable_const (1:ℝ) |>.add (((totalLp i i).integrable (by norm_num)).div_const _)).const_mul _

private theorem markov {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (le : ∀ x,f x≤g x) (pos: ∀ x,0≤g x)
    (ig:Integrable g μ) {B:ℝ} (I:(∫ x,g x ∂μ)≤B) {t:ℝ} (ht : 0 < t) :
    μ {x | t≤f x} ≤ ENNReal.ofReal (B/t) := by
  apply (measure_mono (t:={x | t≤g x}) (fun x hx => hx.trans (le x))).trans
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ ht).mpr
  simpa only [mul_comm] using (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ pos) ig t).trans I

end HarmonicGaussianSpectra

open HarmonicGaussianSpectra in
theorem OMA.solution : type_of% @OMA.S_mo_495419.main := by
  have cp : 0≤fourth := integral_nonneg (fun _ => by positivity)
  refine ⟨fourth+1,by linarith,?_⟩
  intro n m hn hm
  refine ⟨fun r => poly_link r,?_⟩
  intro t ht
  have mm : (0:ℝ) < m := by exact_mod_cast hm
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have hH := hp hn
  constructor
  · apply (markov (fun r => (det_bounds r).1) (fun r => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))
      (frob_ig hm) (frob_mean hm) ht).trans
    apply ENNReal.ofReal_le_ofReal
    rw [div_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (harm n)]) (by positivity)
  · let scale := Real.sqrt ((n:ℝ)/harm n)/(m:ℝ)
    have sc : 0 ≤ scale := by dsimp [scale]; positivity
    have le (r:Sample n m) : (∑ i,Real.sqrt (((n:ℝ)/harm n)*eig r i))/m ≤ scale*bulk r := by
      simp_rw [Real.sqrt_mul (div_nonneg nn.le hH.le)]
      rw [← Finset.mul_sum]
      calc
        _ = scale*(∑ i,Real.sqrt (eig r i)) := by dsimp [scale]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (bulk_bound hm r) sc
    apply (markov (B:=scale*(2*Real.sqrt (n:ℝ))) le (fun r => mul_nonneg sc (bulk_pos r)) (bulk_ig.const_mul scale)
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (bulk_mean hm) sc) ht).trans_eq
    congr 1
    dsimp [scale]
    rw [Real.sqrt_div nn.le]
    field_simp
    nlinarith [Real.sq_sqrt nn.le]
