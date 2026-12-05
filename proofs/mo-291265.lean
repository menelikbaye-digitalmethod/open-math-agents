import OMAStatements.S_mo_291265

namespace PlantedMatrixEstimates

open OMA.S_mo_291265 MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators
private theorem schur {n:ℕ} (A:Matrix (Fin n) (Fin n) ℝ) (sym:∀ i j,A i j=A j i)
    (pos:∀ i j,0≤A i j) (w:Fin n→ℝ) (hw:∀ i,0<w i) (L:ℝ) (hL:∀ i,A.mulVec w i≤L*w i)
    (y:Fin n→ℝ) : dotProduct y (A.mulVec y) ≤ L*dotProduct y y := by
  let T (i j:Fin n) := A i j*(y i)^2*(w j/w i)
  have pair (i j:Fin n) : 2*(y i*(A i j*y j)) ≤ T i j+T j i := by
    have hh : 2*(y i*y j) ≤ (y i)^2*(w j/w i)+(y j)^2*(w i/w j) := by
      calc
        _ ≤ ((y i*w j)^2+(y j*w i)^2)/(w i*w j) := by
          apply (le_div_iff₀ (mul_pos (hw i) (hw j))).mpr
          nlinarith [sq_nonneg (y i*w j-y j*w i)]
        _ = _ := by field_simp [(hw i).ne', (hw j).ne'] <;> ring
    dsimp [T]; rw [sym j i]
    nlinarith [mul_le_mul_of_nonneg_left hh (pos i j)]
  have row (i:Fin n) : (∑j,T i j)≤L*(y i*y i) := by
    have he : (∑j,T i j)=((y i)^2/w i)*(A.mulVec w i) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum,T]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [he]
    calc
      _ ≤ ((y i)^2/w i)*(L*w i) := mul_le_mul_of_nonneg_left (hL i) (div_nonneg (sq_nonneg _) (hw i).le)
      _ = _ := by field_simp [(hw i).ne'] <;> ring
  have hp := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => pair i j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hp
  have swap : (∑i,∑j,T j i)=(∑i,∑j,T i j) := Finset.sum_comm
  rw [swap] at hp
  have hr := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
  simp only [← Finset.mul_sum] at hr
  change (∑i,y i*(∑j,A i j*y j))≤_
  change _ ≤ L*(∑ i,y i*y i)
  linarith

private theorem residual {n:ℕ} (hn:0<(n:ℝ)) (A:Matrix (Fin n) (Fin n) ℝ)
    (sym:∀ i j,A i j=A j i) (bounds:∀ i j,A i j∈Set.Icc (0:ℝ) 1)
    (v:Fin n→ℝ) (hv:∀ i,v i∈Set.Icc (1:ℝ) 2) (l:ℝ) (hl:(n:ℝ)/2≤l) :
    |largest A-l|≤(2/(n:ℝ))*(∑i,|A.mulVec v i-l*v i|) := by
  classical
  let r (i:Fin n) := A.mulVec v i-l*v i
  let S := ∑i,|r i|
  have Spos : 0≤S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have lp : 0<l := by linarith
  let w (i:Fin n) := v i+|r i|/l
  have w1 (i) : 1≤w i := by dsimp [w]; linarith [(hv i).1,div_nonneg (abs_nonneg (r i)) lp.le]
  have hw (i) : 0<w i := lt_of_lt_of_le zero_lt_one (w1 i)
  have upper (i) : A.mulVec w i≤(l+S/l)*w i := by
    have he : A.mulVec w i=A.mulVec v i+(∑j,A i j*|r j|)/l := by
      simp [Matrix.mulVec,dotProduct,w,mul_add,Finset.sum_add_distrib,mul_div_assoc,Finset.sum_div]
    have hsum : (∑j,A i j*|r j|)≤S := Finset.sum_le_sum (fun j _ => mul_le_of_le_one_left (abs_nonneg _) (bounds i j).2)
    have hmul := mul_le_mul_of_nonneg_left (w1 i) (div_nonneg Spos lp.le)
    have hdef : l*w i=l*v i+|r i| := by dsimp [w]; field_simp <;> ring
    have hab := le_abs_self (r i)
    dsimp [r] at hab
    rw [he,add_mul,hdef]
    linarith [div_le_div_of_nonneg_right hsum lp.le]
  have denom (y:Fin n→ℝ) (hy:y≠0) : 0<dotProduct y y := lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)) (Ne.symm (mt dotProduct_self_eq_zero.mp hy))
  let X := {z:ℝ | ∃ y:Fin n→ℝ,y≠0 ∧ z=dotProduct y (A.mulVec y)/dotProduct y y}
  have UB : ∀ z∈X,z≤l+S/l := by
    rintro z ⟨y,hy,rfl⟩
    exact (div_le_iff₀ (denom _ hy)).mpr (schur A sym (fun i j => (bounds i j).1) w hw _ upper y)
  have D : (n:ℝ)≤dotProduct v v := by
    simpa [dotProduct] using Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin n) _ =>
      show (1:ℝ)≤v i*v i by nlinarith [(hv i).1,sq_nonneg (v i-1)])
  have hD : 0<dotProduct v v := hn.trans_le D
  have vn : v≠0 := by intro h; simp [h] at hD
  have mem : dotProduct v (A.mulVec v)/dotProduct v v∈X := ⟨v,vn,rfl⟩
  have hi := csSup_le ⟨_,mem⟩ UB
  have lo := le_csSup (show BddAbove X from ⟨_,UB⟩) mem
  change |sSup X-l|≤(2/(n:ℝ))*S
  have q : ∀ i, -(2*|r i|) ≤ v i*r i := by
    intro i
    nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (r i)) (by linarith [(hv i).1] : 0≤v i),
      mul_le_mul_of_nonneg_right (hv i).2 (abs_nonneg (r i))]
  have qsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => q i)
  have eq : dotProduct v (A.mulVec v)=l*dotProduct v v+∑i,v i*r i := by
    simp only [dotProduct,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; dsimp [r]; ring
  simp only [Finset.sum_neg_distrib,←Finset.mul_sum] at qsum
  change -(2*S)≤_ at qsum
  have low : (l-2/(n:ℝ)*S) ≤ dotProduct v (A.mulVec v)/dotProduct v v := by
    apply (le_div_iff₀ hD).mpr
    have hmul := mul_le_mul_of_nonneg_left D (show 0≤2/(n:ℝ)*S by positivity)
    have cancel : 2/(n:ℝ)*S*n=2*S := by field_simp
    rw [cancel] at hmul
    rw [eq]; nlinarith
  apply abs_le.mpr
  constructor
  · linarith
  · have scal : S/l≤2/(n:ℝ)*S := by
      rw [div_le_iff₀ lp]
      have h := mul_le_mul_of_nonneg_left hl (show 0≤2/(n:ℝ)*S by positivity)
      have hh : 2/(n:ℝ)*S*(n/2)=S := by field_simp
      linarith
    linarith

private theorem fluct {I Ω:Type*} [Fintype I] [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (X:I→Ω→ℝ) (hm:∀ i,Measurable (X i)) (bound:∀ i w,|X i w|≤2)
    (mean:∀ i, ∫ w,X i w ∂μ=0)
    (ind:∀ i j,i≠j → IndepFun (X i) (X j) μ) :
    Integrable (fun w => |∑i,X i w|) μ ∧ ∫ w,|∑i,X i w| ∂μ ≤ 2*Real.sqrt (Fintype.card I) := by
  classical
  have lp (i:I) : MemLp (X i) 2 μ := MemLp.of_bound (hm i).aestronglyMeasurable 2
    (ae_of_all _ (fun w => by simpa [Real.norm_eq_abs] using bound i w))
  let Y := ∑i,X i
  have ly : MemLp Y 2 μ := memLp_finsetSum' _ (fun i _ => lp i)
  have la : MemLp (fun w => |Y w|) 2 μ := by simpa only [Real.norm_eq_abs] using ly.norm
  have iy (i:I) : Integrable (X i) μ := (lp i).integrable (by norm_num)
  have my : ∫ w,Y w ∂μ=0 := by
    simp [Y,Finset.sum_apply,integral_finsetSum _ (fun i _ => iy i),mean]
  have vy (i:I) : variance (X i) μ ≤ 4 := by
    rw [variance_eq_sub (lp i),mean]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
    calc
      _ ≤ ∫ _:Ω,(4:ℝ) ∂μ := by
        apply integral_mono ((lp i).integrable_sq) (integrable_const _)
        intro w
        change (X i w)^2≤4
        nlinarith [(abs_le.mp (bound i w)).1,(abs_le.mp (bound i w)).2,
          mul_nonneg (sub_nonneg.mpr (abs_le.mp (bound i w)).2) (show 0≤2+X i w by linarith [(abs_le.mp (bound i w)).1])]
      _ = _ := by simp
  have vs : variance Y μ ≤ 4*(Fintype.card I:ℝ) := by
    dsimp [Y]; rw [IndepFun.variance_sum (fun i _ => lp i) (fun i _ j _ hij => ind i j hij)]
    simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => vy i)
  have va := variance_nonneg (fun w => |Y w|) μ
  rw [variance_eq_sub la] at va
  rw [variance_eq_sub ly,my] at vs
  have eqpow : (fun w => |Y w|)^2 = Y^2 := by funext w; simp
  rw [eqpow] at va
  have ab : ∫ w,|Y w| ∂μ ≤ 2*Real.sqrt (Fintype.card I) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (Fintype.card I)),Real.sqrt_nonneg (Fintype.card I),
      (show (0:ℝ)≤∫ w,|Y w| ∂μ from integral_nonneg (fun w => abs_nonneg (Y w)))]
  simpa only [Y,Finset.sum_apply] using And.intro (la.integrable (by norm_num)) ab

private theorem edge_inj {n:ℕ} (i j k:Fin n) (hj:i≠j) (hk:i≠k) (e:edge i j hj=edge i k hk) : j=k := by
  have h : j∈(edge i k hk).val := by rw [←e]; simp [edge]
  simpa [edge,hj.symm] using h

private theorem entry_sym {n:ℕ} (s:Finset (Edge n)) (u:Edge n→ℝ) (i j:Fin n) :
    planted s u i j=planted s u j i := by
  by_cases h:i=j
  · subst j; rfl
  · have eq : edge i j h=edge j i (Ne.symm h) := Subtype.ext (Finset.pair_comm _ _)
    simp only [planted,dif_neg h,dif_neg (Ne.symm h),eq]

private noncomputable def meanM {n:ℕ} (s:Finset (Edge n)) := planted s (fun _ => (1:ℝ)/2)

private theorem row_noise {n:ℕ} {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (u:Edge n→Ω→ℝ) (ind:iIndepFun u μ)
    (hyp:∀ e,Measurable (u e) ∧ (∀ w,u e w∈Set.Icc (0:ℝ) 1) ∧ ∫ w,u e w ∂μ=1/2)
    (s:Finset (Edge n)) (v:Fin n→ℝ) (hv:∀ i,v i∈Set.Icc (1:ℝ) 2) (i:Fin n) :
    let N := fun w => |(planted s (fun e => u e w)).mulVec v i-(meanM s).mulVec v i|
    Integrable N μ ∧ ∫ w,N w ∂μ ≤ 2*Real.sqrt n := by
  classical
  let X (j:Fin n) : Ω→ℝ := if h:i=j then fun _ => 0 else if edge i j h∈s then fun _ => 0
    else fun w => (u (edge i j h) w-1/2)*v j
  have mx (j) : Measurable (X j) := by
    dsimp only [X]; split <;> try exact measurable_const
    split <;> try exact measurable_const
    exact ((hyp _).1.sub_const _).mul_const _
  have bx (j w) : |X j w|≤2 := by
    dsimp only [X]; split <;> try norm_num
    split <;> try norm_num
    rw [abs_of_nonneg (by linarith [(hv j).1] : 0≤v j)]
    have hb := (hyp (edge i j (by assumption))).2.1 w
    have hh : |u (edge i j (by assumption)) w-1/2|≤1 := abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0≤v j by linarith [(hv j).1]),(hv j).2]
  have ex (j) : ∫ w,X j w ∂μ=0 := by
    dsimp only [X]; split <;> try simp
    split <;> try simp
    rename_i h
    have ig (e) : Integrable (u e) μ := Integrable.of_bound (hyp e).1.aestronglyMeasurable 1
      (ae_of_all _ (fun w => by simpa [Real.norm_eq_abs,abs_of_nonneg ((hyp e).2.1 w).1] using ((hyp e).2.1 w).2))
    rw [integral_mul_const,integral_sub (ig _) (integrable_const _),(hyp _).2.2]; simp
  have ix (j k) (h:j≠k) : IndepFun (X j) (X k) μ := by
    dsimp only [X]
    split <;> try exact indepFun_const_left _ _
    split <;> try exact indepFun_const_left _ _
    split <;> try exact indepFun_const_right _ _
    split <;> try exact indepFun_const_right _ _
    apply (ind.indepFun (fun eq => h (edge_inj i j k _ _ eq))).comp (φ:=fun x:ℝ => (x-1/2)*v j) (ψ:=fun x:ℝ => (x-1/2)*v k) <;> fun_prop
  have eq (w:Ω) : (planted s (fun e => u e w)).mulVec v i-(meanM s).mulVec v i=∑j,X j w := by
    simp only [Matrix.mulVec,dotProduct,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h:i=j
    · simp [planted,meanM,X,h]
    · by_cases g:edge i j h∈s <;> simp [planted,meanM,X,h,g] <;> ring
  dsimp only
  simp_rw [eq]
  simpa using fluct X mx bx ex ix

private theorem fixed_risk {n:ℕ} (hn:0<(n:ℝ)) {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (u:Edge n→Ω→ℝ) (ind:iIndepFun u μ)
    (hyp:∀ e,Measurable (u e) ∧ (∀ w,u e w∈Set.Icc (0:ℝ) 1) ∧ ∫ w,u e w ∂μ=1/2)
    (s:Finset (Edge n)) (v:Fin n→ℝ) (hv:∀ i,v i∈Set.Icc (1:ℝ) 2)
    (l t:ℝ) (hl:(n:ℝ)/2≤l) (ht:0<t) :
    t*tailP μ u s l t ≤ (2/(n:ℝ))*(∑i,(2*Real.sqrt n+|(meanM s).mulVec v i-l*v i|)) := by
  let d (i:Fin n) := |(meanM s).mulVec v i-l*v i|
  let N (i:Fin n) (w:Ω) := |(planted s (fun e => u e w)).mulVec v i-(meanM s).mulVec v i|
  let g (w:Ω) := (2/(n:ℝ))*(∑i,(N i w+d i))
  have inn (i) : Integrable (N i) μ ∧ ∫ w,N i w ∂μ ≤ 2*Real.sqrt n := row_noise u ind hyp s v hv i
  have ig (i) : Integrable (fun w => N i w+d i) μ := (inn i).1.add (integrable_const _)
  have rg : Integrable g μ := (integrable_finsetSum _ (fun i _ => ig i)).const_mul _
  have ge (w) : 0≤g w := by dsimp [g,N,d]; positivity
  have le (w:Ω) : |largest (planted s (fun e => u e w))-l|≤g w := by
    have bd (i j) : planted s (fun e => u e w) i j ∈ Set.Icc (0:ℝ) 1 := by
      unfold planted; split <;> try exact ⟨zero_le_one,le_rfl⟩
      split <;> try exact ⟨zero_le_one,le_rfl⟩
      exact (hyp _).2.1 _
    apply (residual hn _ (entry_sym _ _) bd v hv l hl).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    exact abs_sub_le _ _ _
  have sub : {w | t≤|largest (planted s (fun e => u e w))-l|} ⊆ {w | t≤g w} :=
    fun w hw => hw.trans (le w)
  apply (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) sub) ht.le).trans
  apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ ge) rg t).trans
  simp only [g,integral_const_mul,integral_finsetSum _ (fun i _ => ig i),integral_add (inn _).1 (integrable_const _),integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => add_le_add_left (inn i).2 _)) (by positivity)

private theorem perm_sum {E I:Type*} [Fintype E] [DecidableEq E] [Fintype I] (z:E→ℝ)
    (zero:∑e,z e=0) (bound:∀ e,|z e|≤1) (f:I→E) (inj:Function.Injective f) :
    (∑π:Equiv.Perm E, |∑j,z (π (f j))|) ≤
      (Fintype.card (Equiv.Perm E):ℝ)*Real.sqrt (Fintype.card I) := by
  classical
  let C (e g:E) := ∑π:Equiv.Perm E,z (π e)*z (π g)
  have diag (e:E) : 0≤C e e := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have dhi (e:E) : C e e ≤ (Fintype.card (Equiv.Perm E):ℝ) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun (π:Equiv.Perm E) _ =>
      show z (π e)*z (π e)≤(1:ℝ) by
        have h := mul_nonneg (sub_nonneg.mpr (abs_le.mp (bound (π e))).2) (show 0≤1+z (π e) by linarith [(abs_le.mp (bound (π e))).1])
        nlinarith)
  have swap (e g h:E) (eg:e≠g) (eh:e≠h) : C e g=C e h := by
    let σ := Equiv.swap g h
    dsimp [C]
    rw [← Equiv.sum_comp (Equiv.mulRight σ) (fun π:Equiv.Perm E => z (π e)*z (π g))]
    apply Finset.sum_congr rfl
    intro π _
    change z (π (σ e))*z (π (σ g))=_
    simp [σ,Equiv.swap_apply_of_ne_of_ne eg eh]
  have tot (e:E) : ∑g,C e g=0 := by
    dsimp [C]; rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro π _
    rw [← Finset.mul_sum,Equiv.sum_comp π,zero,mul_zero]
  have off (e g:E) (eg:e≠g) : C e g≤0 := by
    by_contra! h
    have pos (j:E) : 0≤C e j := by
      by_cases hj:e=j
      · subst j; exact diag e
      · rw [← swap e g j eg hj]; exact h.le
    have all := Finset.sum_pos' (s:=Finset.univ) (fun j _ => pos j) ⟨g,Finset.mem_univ _,h⟩
    linarith [tot e]
  have row (j:I) : (∑k,C (f j) (f k))≤(Fintype.card (Equiv.Perm E):ℝ) := by
    apply le_trans _ (dhi (f j))
    calc
      _ ≤ ∑k:I, if j=k then C (f j) (f j) else 0 := Finset.sum_le_sum (fun k _ => by
        by_cases h:j=k
        · subst k; simp
        · simpa [h] using off _ _ (fun eq => h (inj eq)))
      _ = _ := by simp
  have sq : (∑π:Equiv.Perm E,(∑j,z (π (f j)))^2) ≤ (Fintype.card I:ℝ)*Fintype.card (Equiv.Perm E) := by
    have expand (π:Equiv.Perm E) : (∑j,z (π (f j)))^2=∑j,∑k,z (π (f j))*z (π (f k)) := by
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [expand]
    rw [Finset.sum_comm]
    simp_rw [show ∀ j:I,(∑π:Equiv.Perm E,∑k,z (π (f j))*z (π (f k)))=∑k,C (f j) (f k) from fun _ => Finset.sum_comm]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => row j)
  have cs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun π:Equiv.Perm E => |∑j,z (π (f j))|)
  simp only [Finset.card_univ,sq_abs] at cs
  have bound2 := mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (Fintype.card (Equiv.Perm E)) (α:=ℝ))
  have pos : 0≤(Fintype.card (Equiv.Perm E):ℝ)*Real.sqrt (Fintype.card I) := by positivity
  apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) pos
  calc
    _ ≤ _ := cs.trans bound2
    _ = _ := by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; ring

private theorem clique_scalar (a:ℝ) (ha:0≤a) (ha1:a≤1) :
    let b := 2*limitI a
    1≤b ∧ ∃ q:ℝ,q∈Set.Icc (1:ℝ) 2 ∧ a*q+1-a=b ∧ 2*a*q+1-a=b*q := by
  let d := Real.sqrt ((1-a)^2+4*a^2)
  have dp : 0≤d := Real.sqrt_nonneg _
  have ds : d^2=(1-a)^2+4*a^2 := Real.sq_sqrt (by positivity)
  have d1 : 1-a≤d := by nlinarith [sq_nonneg a]
  have d2 : 3*a-1≤d := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  let b := 2*limitI a
  have bdef : b=(1+a+d)/2 := by dsimp [b,limitI,d]; ring
  have b1 : 1≤b := by linarith
  have ba : 2*a≤b := by linarith
  have den : 0<b-a := by linarith
  have poly : b^2-(1+a)*b+a*(1-a)=0 := by rw [bdef]; nlinarith
  change 1≤b ∧ ∃ q:ℝ, q∈Set.Icc (1:ℝ) 2 ∧ a*q+1-a=b ∧ 2*a*q+1-a=b*q
  refine ⟨b1,b/(b-a),⟨(le_div_iff₀ den).mpr (by linarith),(div_le_iff₀ den).mpr (by linarith)⟩,?_,?_⟩ <;>
    field_simp [den.ne'] <;> nlinarith

private theorem sum_cases {n:ℕ} (c:Finset (Fin n)) (x y:ℝ) :
    (∑j:Fin n, if j∈c then x else y) = (c.card:ℝ)*x+(n-c.card:ℝ)*y := by
  classical
  have eq (j:Fin n) : (if j∈c then x else y)=y+(if j∈c then x-y else 0) := by
    by_cases h:j∈c <;> simp [h]
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_ite_mem]
  simp; ring

private theorem clique_vector {n:ℕ} (hn:0<(n:ℝ)) (c:Finset (Fin n)) :
    let l := n*limitI (c.card/(n:ℝ))
    (n:ℝ)/2≤l ∧ ∃ v:Fin n→ℝ, (∀ i,v i∈Set.Icc (1:ℝ) 2) ∧
      ∀ i,|(meanM (clique c)).mulVec v i-l*v i|≤1 := by
  classical
  let a := (c.card:ℝ)/n
  have an : a*n=c.card := by dsimp [a]; field_simp
  have a1 : a≤1 := (div_le_one hn).mpr (by exact_mod_cast (show c.card≤n by simpa using c.card_le_univ))
  obtain ⟨b1,q,hq,eq1,eq2⟩ := clique_scalar a (div_nonneg (Nat.cast_nonneg _) hn.le) a1
  dsimp only at b1 eq1 eq2 ⊢
  change _ ≤ (n:ℝ)*limitI a ∧ _
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left b1 hn.le],(fun i => if i∈c then q else 1),?_,?_⟩
  · intro i; dsimp only; split <;> first | exact hq | exact ⟨le_rfl,by norm_num⟩
  intro i
  let v (j:Fin n) := if j∈c then q else (1:ℝ)
  let B (j:Fin n) := if i∈c ∧ j∈c then (1:ℝ) else 1/2
  have offset (j:Fin n) : meanM (clique c) i j*v j = B j*v j+(if j=i ∧ i∉c then 1/2 else 0) := by
    by_cases h:i=j
    · subst j; by_cases ci:i∈c <;> simp [meanM,planted,v,B,ci] <;> ring
    · have mem : edge i j h∈clique c ↔ i∈c ∧ j∈c := by simp [clique,edge,Finset.insert_subset_iff]
      by_cases ci:i∈c <;> by_cases cj:j∈c <;> simp [meanM,planted,h,Ne.symm h,mem,B,ci,cj]
  have ideal : (∑j,B j*v j)=n*limitI a*v i := by
    by_cases ci:i∈c
    · have en (j:Fin n) : B j*v j=(if j∈c then q else 1/2) := by by_cases cj:j∈c <;> simp [B,v,ci,cj]
      simp_rw [en]; rw [sum_cases]; simp [v,ci]
      nlinarith [congrArg (fun z:ℝ => (n:ℝ)*z) eq2,congrArg (fun z:ℝ => z*q) an]
    · have en (j:Fin n) : B j*v j=(if j∈c then q/2 else 1/2) := by by_cases cj:j∈c <;> simp [B,v,ci,cj] <;> ring
      simp_rw [en]; rw [sum_cases]; simp [v,ci]
      nlinarith [congrArg (fun z:ℝ => (n:ℝ)*z) eq1,congrArg (fun z:ℝ => z*q) an]
  change |(∑j,meanM (clique c) i j*v j)-n*limitI a*v i|≤1
  simp_rw [offset]
  rw [Finset.sum_add_distrib,ideal,add_sub_cancel_left]
  by_cases ci:i∈c <;> simp [ci] <;> norm_num

private theorem edge_card (n:ℕ) : Fintype.card (Edge n)=n.choose 2 := by
  classical
  calc
    _ = (Finset.univ.powersetCard 2 : Finset (Finset (Fin n))).card :=
      by
        have h := Fintype.card_ofFinset (p:={e:Finset (Fin n) | e.card=2}) (Finset.univ.powersetCard 2) (fun _ => Finset.mem_powersetCard_univ)
        convert! h using 1
        congr 1
        exact Subsingleton.elim _ _
    _ = _ := by simp

private theorem scattered {n:ℕ} (hn:2≤n) (s:Finset (Edge n)) :
    let p := (s.card:ℝ)/(n.choose 2:ℝ)
    let l := n*(1+p)/2
    let P := Fintype.card (Equiv.Perm (Edge n))
    (n:ℝ)/2≤l ∧ ∀ i:Fin n,
      (∑π:Equiv.Perm (Edge n), |(meanM (permMask s π)).mulVec (fun _ => 1) i-l|) ≤
        P*(1+Real.sqrt n) := by
  classical
  let p := (s.card:ℝ)/(n.choose 2:ℝ)
  let z (e:Edge n) : ℝ := (if e∈s then 1 else 0)-p
  have nc : 0<(n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hn
  have p0 : 0≤p := div_nonneg (Nat.cast_nonneg _) nc.le
  have p1 : p≤1 := (div_le_one nc).mpr (by exact_mod_cast (edge_card n ▸ s.card_le_univ : s.card≤n.choose 2))
  have bz (e) : |z e|≤1 := by dsimp [z]; split <;> apply abs_le.mpr <;> constructor <;> linarith
  have sz : ∑e,z e=0 := by
    simp [z,Finset.sum_sub_distrib,Finset.sum_ite_mem,edge_card,p,nc.ne']
    field_simp <;> ring
  dsimp only
  refine ⟨by change _≤(n:ℝ)*(1+p)/2; nlinarith [mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) p0],?_⟩
  intro i
  let J := {j:Fin n // i≠j}
  letI : Fintype J := Subtype.fintype (fun j:Fin n => ¬i=j)
  let f (j:J) := edge i j.val j.property
  have inj : Function.Injective f := fun j k eq => Subtype.ext (edge_inj i _ _ _ _ eq)
  have hc : Fintype.card J≤n := by simpa [J] using Fintype.card_subtype_le (fun j:Fin n => i≠j)
  have per := perm_sum z sz bz f inj
  let d (π:Equiv.Perm (Edge n)) := ∑j:J,z (π (f j))
  have drift (π:Equiv.Perm (Edge n)) :
      (meanM (permMask s π)).mulVec (fun _ => 1) i-(n:ℝ)*(1+p)/2=(1-p)/2+d π/2 := by
    let u (j:Fin n) := meanM (permMask s π) i j
    have part := Fintype.sum_subtype_add_sum_subtype (fun j:Fin n => i=j) u
    have du : ∑j:{j:Fin n // i=j},u j.val=1 := by
      have eq : ∀ j:{j:Fin n // i=j}, u j.val=1 := fun j => by simp [u,meanM,planted,j.property]
      simp_rw [eq]; simp
    have off (j:J) : u j.val=(1+p)/2+z (π (f j))/2 := by
      dsimp [u,meanM,planted,permMask,f,z]
      rw [dif_neg j.property]
      by_cases h:π (edge i j.val j.property)∈s <;> simp [h] <;> ring
    have cj : (Fintype.card J:ℝ)=(n:ℝ)-1 := by
      have tot := Fintype.sum_subtype_add_sum_subtype (fun j:Fin n => i=j) (fun _ => (1:ℝ))
      simpa [J] using (show (Fintype.card J:ℝ)=(n:ℝ)-1 by simp [J] at tot ⊢; linarith)
    change (∑j,u j*1)-_=_
    simp only [mul_one]
    rw [←part]
    rw [Subsingleton.elim (Subtype.fintype (fun j:Fin n => i=j)) (Fintype.subtypeEq' i),du]
    change 1+(∑j:J,u j.val)-_=_
    have sumoff : (∑j:J,u j.val)=((n:ℝ)-1)*((1+p)/2)+d π/2 := by
      simp_rw [off]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cj]
      congr 1
      exact (Finset.sum_div _ _ _).symm
    rw [sumoff]; ring
  have risk (π:Equiv.Perm (Edge n)) : |(meanM (permMask s π)).mulVec (fun _ => 1) i-(n:ℝ)*(1+p)/2| ≤ 1+|d π| := by
    rw [drift]
    apply (abs_add_le ..).trans
    rw [abs_div,abs_div,abs_of_nonneg (sub_nonneg.mpr p1),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg (d π)]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun π _ => risk π)).trans
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have sqN := Real.sqrt_le_sqrt (show (Fintype.card J:ℝ)≤n by exact_mod_cast hc)
  have pp := mul_le_mul_of_nonneg_left sqN (Nat.cast_nonneg (Fintype.card (Equiv.Perm (Edge n))) (α:=ℝ))
  dsimp [d] at *
  linarith

end PlantedMatrixEstimates

open OMA.S_mo_291265 PlantedMatrixEstimates MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_291265.main := by
  classical
  constructor
  · intro n hn Ω _ μ _ u ind hyp t ht
    have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    constructor
    · intro c
      obtain ⟨hl,v,hv,hd⟩ := clique_vector np c
      apply (fixed_risk np u ind hyp (clique c) v hv _ t hl ht).trans
      have hh := Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin n) _ =>
        add_le_add (le_refl (2*Real.sqrt n)) (hd i))
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      apply (mul_le_mul_of_nonneg_left hh (show 0≤2/(n:ℝ) by positivity)).trans
      have eq : 2/(n:ℝ)*(n*(2*Real.sqrt n+1))=2*(2*Real.sqrt n+1) := by field_simp
      rw [eq]; linarith [Real.sqrt_nonneg (n:ℝ)]
    · intro s
      let p := (s.card:ℝ)/(n.choose 2:ℝ)
      let l := (n:ℝ)*(1+p)/2
      let P := (Fintype.card (Equiv.Perm (Edge n)):ℝ)
      have pp : 0<P := by dsimp [P]; exact_mod_cast Fintype.card_pos
      obtain ⟨hl,hd⟩ := scattered hn s
      let M (π:Equiv.Perm (Edge n)) (i:Fin n) := |(meanM (permMask s π)).mulVec (fun _ => 1) i-l|
      have each (π:Equiv.Perm (Edge n)) : t*tailP μ u (permMask s π) l t ≤ (2/(n:ℝ))*∑i,(2*Real.sqrt n+M π i) := by
        simpa [M] using fixed_risk np u ind hyp (permMask s π) (fun _ => 1)
          (fun _ => show (1:ℝ)∈Set.Icc 1 2 by constructor <;> norm_num) l t hl ht
      have row (i:Fin n) : (∑π:Equiv.Perm (Edge n),(2*Real.sqrt n+M π i))≤P*(3*Real.sqrt n+1) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        have h : (∑π,M π i)≤P*(1+Real.sqrt n) := hd i
        dsimp [P] at *; linarith
      have all := Finset.sum_le_sum (s:=Finset.univ) (fun π _ => each π)
      simp only [← Finset.mul_sum] at all
      have rows := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at rows
      rw [Finset.sum_comm] at rows
      have hh := all.trans (mul_le_mul_of_nonneg_left rows (show 0≤2/(n:ℝ) by positivity))
      change t*((∑π,tailP μ u (permMask s π) l t)/P)≤_
      rw [←mul_div_assoc,div_le_iff₀ pp]
      apply hh.trans
      have eq : 2/(n:ℝ)*(n*(P*(3*Real.sqrt n+1)))=2*(P*(3*Real.sqrt n+1)) := by field_simp
      rw [eq]; nlinarith [mul_nonneg pp.le (Real.sqrt_nonneg (n:ℝ))]
  · intro a ha h1
    let d := Real.sqrt ((1-a)^2+4*a^2)
    have ds : d^2=(1-a)^2+4*a^2 := Real.sq_sqrt (by positivity)
    have dp : 0≤d := Real.sqrt_nonneg _
    have lo : 1-a+2*a^2<d := by
      have h : (1-a+2*a^2)^2<d^2 := by nlinarith [mul_pos (pow_pos ha 3) (sub_pos.mpr h1)]
      nlinarith [sq_nonneg a]
    have hi : d<1-a+4*a^2 := by
      have h : d^2<(1-a+4*a^2)^2 := by
        nlinarith [mul_pos (sq_pos_of_pos ha) (show 0<1-2*a+4*a^2 by nlinarith [sq_nonneg (2*a-1),sq_nonneg a])]
      nlinarith [sq_nonneg a]
    change (1+a^2)/2<(1+a+d)/4 ∧ (1+a+d)/4<(1+2*a^2)/2
    constructor <;> linarith
