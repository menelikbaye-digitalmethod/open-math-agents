import OMAStatements.S_oeis_a090381
namespace OMA.S_oeis_a090381
open Set Filter Topology

private lemma frange {n : ℕ} (i : Fin n) : 0<fraction i ∧ fraction i<1 := by
  have hi : (i.val:ℝ)<n := by exact_mod_cast i.isLt
  unfold fraction
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]; linarith

private lemma spos {a u : ℝ} (ha : 0<a) (hb : a<Real.pi) (u0 : 0<u) (u1 : u<1) :
    0<Real.sin (u*a) := Real.sin_pos_of_pos_of_lt_pi (mul_pos u0 ha) (by nlinarith)

private lemma increasing {n : ℕ} {a : ℝ} (ha : 0<a) (hb : a<Real.pi) :
    StrictMono (@cut n a) := by
  intro i j hij
  have ui := frange i; have uj := frange j
  have IJ : fraction i<fraction j := by
    unfold fraction; apply (div_lt_div_iff_of_pos_right (by positivity)).2
    exact_mod_cast Nat.add_lt_add_right (show i.val<j.val from hij) 1
  have hi := spos ha hb ui.1 ui.2
  have hj := spos ha hb uj.1 uj.2
  have hI := spos ha hb (by linarith : 0<1-fraction i) (by linarith)
  have hJ := spos ha hb (by linarith : 0<1-fraction j) (by linarith)
  apply Real.strictMonoOn_log (div_pos hi hI) (div_pos hj hJ)
  rw [div_lt_div_iff₀ hI hJ]
  have hs := spos ha hb (by linarith : 0<fraction j-fraction i) (by linarith)
  have ht := mul_pos (Real.sin_pos_of_pos_of_lt_pi ha hb) hs
  rw [sub_mul,Real.sin_sub] at ht
  rw [sub_mul,sub_mul,one_mul,Real.sin_sub,Real.sin_sub]
  linear_combination ht

private noncomputable def discr (i j k : ℝ) (t : Plane) : ℝ :=
  let c:=Real.pi-t.1-t.2
  Real.sin (i*t.1)*Real.sin (j*t.2)*Real.sin (k*c)-
  Real.sin ((1-i)*t.1)*Real.sin ((1-j)*t.2)*Real.sin ((1-k)*c)

private lemma collision {n : ℕ} (t : Plane) (h : triangle t) (i j k : Fin n) :
    cut t.1 i+cut t.2 j+cut (Real.pi-t.1-t.2) k=0 ↔
      discr (fraction i) (fraction j) (fraction k) t=0 := by
  have hA : t.1<Real.pi := by obtain ⟨_,_,_⟩ := h; linarith
  have hB : t.2<Real.pi := by obtain ⟨_,_,_⟩ := h; linarith
  have hC : 0<Real.pi-t.1-t.2 ∧ Real.pi-t.1-t.2<Real.pi := by obtain ⟨_,_,_⟩ := h; constructor <;> linarith
  have pos (a u : ℝ) (H : 0<a ∧ a<Real.pi) (U : 0<u ∧ u<1) :=
    And.intro (spos H.1 H.2 U.1 U.2) (spos H.1 H.2 (by linarith : 0<1-u) (by linarith))
  obtain ⟨a,aa⟩ := pos t.1 _ ⟨h.1,hA⟩ (frange i)
  obtain ⟨b,bb⟩ := pos t.2 _ ⟨h.2.1,hB⟩ (frange j)
  obtain ⟨c,cc⟩ := pos _ _ hC (frange k)
  unfold cut discr; dsimp only
  rw [← Real.log_mul (div_pos a aa).ne' (div_pos b bb).ne',
      ← Real.log_mul (mul_pos (div_pos a aa) (div_pos b bb)).ne' (div_pos c cc).ne',
      sub_eq_zero]
  have H (x : ℝ) (hx : 0<x) : Real.log x=0 ↔ x=1 := ⟨Real.eq_one_of_pos_of_log_eq_zero hx,by rintro rfl; exact Real.log_one⟩
  rw [H _ (by positivity)]
  rw [div_mul_div_comm,div_mul_div_comm,div_eq_iff (mul_ne_zero (mul_ne_zero aa.ne' bb.ne') cc.ne'),one_mul]

private lemma third (i j k : ℝ) (hk : 0 < k ∧ k<1)
    (h : ∀ t, discr i j k t=0) : i+j=1 := by
  let F (t : ℝ) := i*Real.sinc (i*t)*(j*Real.sinc (j*t))*Real.sin (k*(Real.pi-t-t))-
    (1-i)*Real.sinc ((1-i)*t)*((1-j)*Real.sinc ((1-j)*t))*Real.sin ((1-k)*(Real.pi-t-t))
  have fc : Continuous F := by dsimp [F]; fun_prop
  have ev : F =ᶠ[𝓝[≠] (0:ℝ)] 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have tn : t≠0 := ht
    have z := h (t,t)
    dsimp [discr] at z
    have compress (a : ℝ) : t*(a*Real.sinc (a*t))=Real.sin (a*t) := by
      by_cases e : a=0
      · simp [e]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero e tn)]; field_simp
    change F t=0
    apply mul_left_cancel₀ (a:=t^2) (pow_ne_zero 2 tn)
    dsimp [F]; rw [mul_zero]
    calc _ = (t*(i*Real.sinc (i*t)))*(t*(j*Real.sinc (j*t)))*Real.sin (k*(Real.pi-t-t)) -
               (t*((1-i)*Real.sinc ((1-i)*t)))*(t*((1-j)*Real.sinc ((1-j)*t)))*Real.sin ((1-k)*(Real.pi-t-t)) := by ring
         _ = 0 := by simpa only [compress] using z
  have at0 : F 0=0 := tendsto_nhds_unique (fc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ev.symm)
  have ss : Real.sin ((1-k)*Real.pi)=Real.sin (k*Real.pi) := by
    rw [sub_mul,one_mul,Real.sin_pi_sub]
  simp [F,ss] at at0
  have sk := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk.1 Real.pi_pos) (by nlinarith [mul_lt_mul_of_pos_right hk.2 Real.pi_pos] : k*Real.pi<Real.pi)
  have e : (i+j-1)*Real.sin (k*Real.pi)=0 := by linear_combination at0
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right sk.ne')

private lemma universal {i j k : ℝ} (hi : 0 < i ∧ i<1) (hj : 0 < j ∧ j<1) (hk : 0 < k ∧ k<1)
    (h : ∀ t, discr i j k t=0) : i=1/2 ∧ j=1/2 ∧ k=1/2 := by
  have cyclic (a b c : ℝ) (H : ∀ t, discr a b c t=0) : ∀ t, discr b c a t=0 := by
    intro t; have z:=H (Real.pi-t.1-t.2,t.1)
    dsimp [discr] at z ⊢
    rw [show Real.pi-(Real.pi-t.1-t.2)-t.1=t.2 by ring] at z
    linear_combination z
  have e1:=third i j k hk h
  have e2:=third j k i hi (cyclic _ _ _ h)
  have e3:=third k i j hj (cyclic _ _ _ (cyclic _ _ _ h))
  exact ⟨by linarith,by linarith,by linarith⟩

private lemma generic (n : ℕ) : ∃ t : Plane, triangle t ∧
    ∀ i j k : Fin n, cut t.1 i+cut t.2 j+cut (Real.pi-t.1-t.2) k=0 →
      fraction i=1/2 ∧ fraction j=1/2 ∧ fraction k=1/2 := by
  classical
  let I := Fin n × Fin n × Fin n
  let S (u : I) : Set Plane := if fraction u.1=1/2 ∧ fraction u.2.1=1/2 ∧ fraction u.2.2=1/2
    then univ else {t | discr (fraction u.1) (fraction u.2.1) (fraction u.2.2) t≠0}
  have openDense (u : I) : IsOpen (S u) ∧ Dense (S u) := by
    dsimp only [S]; split_ifs with forced
    · exact ⟨isOpen_univ,dense_univ⟩
    let f:=discr (fraction u.1) (fraction u.2.1) (fraction u.2.2)
    have fstA (z : Plane) : AnalyticAt ℝ (fun x : Plane => x.1) z := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt z
    have sndA (z : Plane) : AnalyticAt ℝ (fun x : Plane => x.2) z := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt z
    have ana : AnalyticOnNhd ℝ f univ := by intro x _; unfold f discr; dsimp only; fun_prop
    have op : IsOpen {t | f t≠0} := isOpen_ne_fun (by unfold f discr; dsimp only; fun_prop) continuous_const
    refine ⟨op,?_⟩
    apply dense_iff_inter_open.mpr
    intro V vo vn
    by_contra empty
    obtain ⟨x,hx⟩ := vn
    have ev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [vo.mem_nhds hx] with t ht
      by_contra! h
      exact empty ⟨t,ht,h⟩
    have ident := ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x) ev
    exact forced (universal (frange _) (frange _) (frange _) (fun t => ident (mem_univ t)))
  have O (s : Finset I) : IsOpen (⋂ u ∈ s, S u) ∧ Dense (⋂ u ∈ s, S u) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert u s hu ih =>
      rw [Finset.set_biInter_insert]; exact ⟨(openDense u).1.inter ih.1,(openDense u).2.inter_of_isOpen_left ih.2 (openDense u).1⟩
  let T : Set Plane := {t | triangle t}
  have tope : IsOpen T := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have tn : T.Nonempty := ⟨(Real.pi/3,Real.pi/3),by change 0<Real.pi/3 ∧ 0<Real.pi/3 ∧ Real.pi/3+Real.pi/3<Real.pi; exact ⟨by positivity,by positivity,by linarith [Real.pi_pos]⟩⟩
  obtain ⟨t,tt,gt⟩ := dense_iff_inter_open.mp (O Finset.univ).2 T tope tn
  refine ⟨t,tt,?_⟩
  intro i j k h
  by_contra bad
  have g := Set.mem_iInter₂.mp gt (i,j,k) (Finset.mem_univ _)
  change t∈S (i,j,k) at g
  exact (show discr (fraction i) (fraction j) (fraction k) t≠0 by simpa only [S,if_neg bad,Set.mem_ofPred_eq] using g) ((collision t tt i j k).mp h)

private def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => ((words n).image (false::·)) ∪ ((words n).image (true::·))

private lemma hasWord {E : Type*} {fs : List (E→ℝ)} {w : List Bool} {x : E}
    (h : realizes fs w x) : w∈words fs.length := by
  induction fs generalizing w with
  | nil => cases w <;> simp_all [realizes,words]
  | cons f fs ih =>
    cases w with
    | nil => exact False.elim h
    | cons b w =>
      have hw := ih h.2
      cases b <;> simp [words,hw]

private noncomputable def cells {E : Type*} (fs : List (E→ℝ)) (U : Set E) : Finset (List Bool) := by
  classical exact (words fs.length).filter (fun w => ∃x∈U, realizes fs w x)

private lemma memC {E : Type*} {fs : List (E→ℝ)} {U : Set E} {w : List Bool} :
    w∈cells fs U ↔ ∃x∈U, realizes fs w x := by
  classical
  simp only [cells,Finset.mem_filter,and_iff_right_iff_imp]
  rintro ⟨x,_,h⟩; exact hasWord h

private lemma chart_onto (t : Plane) (ht : triangle t) (w : Plane) :
    ∃ p, interior p ∧ chart t p=w := by
  obtain ⟨u,v⟩ := w
  let a:=Real.sin t.1
  let b:=Real.sin t.2
  let c:=Real.sin (Real.pi-t.1-t.2)
  obtain ⟨ha,hb,hc⟩ := ht
  have ap : 0<a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have bp : 0<b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have cp : 0<c := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let d:=a+b*Real.exp u*Real.exp v+c*Real.exp v
  have dp : 0<d := by dsimp only [d]; positivity
  refine ⟨(a/d,b*Real.exp u*Real.exp v/d),?_,?_⟩
  · refine ⟨div_pos ap dp,div_pos (by positivity) dp,?_⟩
    change a/d+_ /d<1
    rw [←add_div,div_lt_one dp]; dsimp only [d]
    linarith [mul_pos cp (Real.exp_pos v)]
  · have thirdw : 1-a/d-b*Real.exp u*Real.exp v/d=c*Real.exp v/d := by
      field_simp; dsimp [d]; ring
    change (Real.log ((b*Real.exp u*Real.exp v/d/b)/((1-a/d-b*Real.exp u*Real.exp v/d)/c)),
      Real.log (((1-a/d-b*Real.exp u*Real.exp v/d)/c)/(a/d/a)))=(u,v)
    rw [thirdw]
    congr 1
    · convert Real.log_exp u using 2; field_simp
    · convert Real.log_exp v using 2; field_simp

private lemma signed_cons {E : Type*} (f : E→ℝ) (fs : List (E→ℝ)) :
    (cells (f::fs) univ).card=(cells fs {x | f x<0}).card+(cells fs {x | 0<f x}).card := by
  classical
  let N:=cells fs {x | f x<0}
  let P:=cells fs {x | 0<f x}
  have h : cells (f::fs) univ=N.image (false::·) ∪ P.image (true::·) := by
    ext w; cases w with
    | nil => simp [memC,realizes]
    | cons b w => cases b <;> simp [N,P,memC,realizes]
  have dis : Disjoint (N.image (false::·)) (P.image (true::·)) := by
    simp [Finset.disjoint_left]
  rw [h,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2),
    Finset.card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)]

private lemma realizes_map {E F : Type*} (fs : List (E→ℝ)) (g : F→E) (w : List Bool) (t : F) :
    realizes (fs.map (fun f => f ∘ g)) w t ↔ realizes fs w (g t) := by
  induction fs generalizing w with
  | nil => cases w <;> rfl
  | cons f fs ih => cases w with
    | nil => rfl
    | cons b w => exact and_congr_right fun _ => ih w

private lemma pullCells {E F : Type*} (fs : List (E→ℝ)) (g : F→E) :
    cells fs (range g)=cells (fs.map (fun f => f ∘ g)) univ := by
  ext w; simp only [memC,mem_univ,true_and]; constructor
  · rintro ⟨_,⟨t,rfl⟩,h⟩; exact ⟨t,(realizes_map _ _ _ _).2 h⟩
  · rintro ⟨t,h⟩; exact ⟨_,⟨t,rfl⟩,(realizes_map _ _ _ _).1 h⟩

private lemma constantSign {E : Type*} (f : E→ℝ) (fs : List (E→ℝ)) (k : ℝ)
    (hf : ∀ x, f x=k) (hk : k≠0) :
    (cells (f::fs) univ).card=(cells fs univ).card := by
  rw [signed_cons]
  have empty : cells fs ∅=∅ := by ext; simp [memC]
  rcases lt_or_gt_of_ne hk with h|h <;> simp [hf,h,not_lt_of_gt h,empty]

private lemma fixedPattern {E : Type*} (fs : List (E→ℝ)) (x : E) :
    (cells fs {x}).card=if ∀ f∈fs, f x≠0 then 1 else 0 := by
  classical
  let w := fs.map (fun f => decide (0<f x))
  have unique (gs : List (E→ℝ)) (u : List Bool) :
      realizes gs u x ↔ (∀ f∈gs, f x≠0) ∧ u=gs.map (fun f => decide (0<f x)) := by
    induction gs generalizing u with
    | nil => cases u <;> simp [realizes]
    | cons g gs ih =>
      cases u with
      | nil => simp [realizes]
      | cons c u => cases c <;> simp [realizes,ih] <;> grind
  split_ifs with H
  · have eq : cells fs {x}={w} := by ext u; simp [memC,unique,w]; exact fun _ => H
    simp [eq]
  · have eq : cells fs {x}=∅ := by ext u; simp [memC,unique,H]
    simp [eq]

private def regularF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E→ℝ) :=
  Continuous f ∧ ∀ x y : E, ∀ a b : ℝ, a+b=1 → f (a • x+b • y)=a*f x+b*f y

private lemma cellShape {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fs : List (E→ℝ)) (hf : ∀ f∈fs, regularF f) (w : List Bool) :
    IsOpen {x | realizes fs w x} ∧ Convex ℝ {x | realizes fs w x} := by
  induction fs generalizing w with
  | nil => cases w <;> simp [realizes,convex_univ,convex_empty]
  | cons f fs ih =>
    cases w with
    | nil => simp [realizes,convex_empty]
    | cons b w =>
      have H:=hf f (by simp)
      obtain ⟨op,cv⟩ := ih (fun g hg => hf g (by simp [hg])) w
      have good (s : Set ℝ) (o : IsOpen s) (c : Convex ℝ s) :
          IsOpen (f ⁻¹' s ∩ {x | realizes fs w x}) ∧ Convex ℝ (f ⁻¹' s ∩ {x | realizes fs w x}) := by
        refine ⟨(o.preimage H.1).inter op,Convex.inter ?_ cv⟩
        intro x hx y hy a b ha hb hab
        change f (a • x+b • y)∈s
        rw [H.2 _ _ _ _ hab]
        exact c hx hy ha hb hab
      cases b
      · exact good (Iio 0) isOpen_Iio (convex_Iio _)
      · exact good (Ioi 0) isOpen_Ioi (convex_Ioi _)

private lemma cutStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fs : List (E→ℝ)) (hf : ∀ f∈fs, regularF f) (f : E→ℝ) (ct : Continuous f)
    (pert : ∀ x, f x=0 → ∃ g : ℝ→E, Continuous g ∧ g 0=x ∧ ∀ t, f (g t)=t) :
    (cells (f::fs) univ).card=(cells fs univ).card+(cells fs {x | f x=0}).card := by
  classical
  let N:=cells fs {x | f x<0}
  let P:=cells fs {x | 0<f x}
  let Z:=cells fs {x | f x=0}
  have inter : N ∩ P=Z := by
    ext w; rw [Finset.mem_inter]
    change (_∈cells _ _) ∧ (_∈cells _ _) ↔ _∈cells _ _
    simp only [memC,Set.mem_ofPred_eq]
    obtain ⟨op,cv⟩ := cellShape fs hf w
    constructor
    · rintro ⟨⟨x,hx,wx⟩,⟨y,hy,wy⟩⟩
      obtain ⟨z,wz,zz⟩ := cv.isPreconnected.intermediate_value₂ wx wy ct.continuousOn continuousOn_const hx.le hy.le
      exact ⟨z,zz,wz⟩
    · rintro ⟨x,hx,wx⟩
      obtain ⟨g,cg,g0,gf⟩ := pert x hx
      have E : ∀ᶠ t in 𝓝 (0:ℝ), realizes fs w (g t) := cg.continuousAt (by rw [g0]; exact op.mem_nhds wx)
      obtain ⟨ε,ep,ball⟩ := Metric.mem_nhds_iff.mp E
      have z1 : -ε/2∈Metric.ball (0:ℝ) ε := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg (by linarith)]; linarith
      have z2 : ε/2∈Metric.ball (0:ℝ) ε := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)]; linarith
      exact ⟨⟨g _,by rw [gf]; linarith,ball z1⟩,⟨g _,by rw [gf]; linarith,ball z2⟩⟩
  have union : N ∪ P=cells fs univ := by
    ext w; rw [Finset.mem_union]
    change (_∈cells _ _) ∨ (_∈cells _ _) ↔ _∈cells _ _
    simp only [memC,mem_univ,true_and,Set.mem_ofPred_eq]
    constructor
    · rintro (⟨x,_,h⟩|⟨x,_,h⟩) <;> exact ⟨x,h⟩
    · rintro ⟨x,h⟩
      rcases lt_trichotomy (f x) 0 with ne|ze|gt
      · exact Or.inl ⟨x,ne,h⟩
      · have zz : w∈Z := memC.mpr ⟨x,ze,h⟩
        rw [← inter,Finset.mem_inter] at zz
        exact Or.inl (memC.mp zz.1)
      · exact Or.inr ⟨x,gt,h⟩
  rw [signed_cons]
  change N.card+P.card=(cells fs univ).card+Z.card
  rw [←union,←inter]
  exact (Finset.card_union_add_card_inter N P).symm

private noncomputable def line1 (v : ℝ × ℝ) (x : ℝ) := v.1*x+v.2
private noncomputable def zeros1 : List (ℝ×ℝ) → Finset ℝ
  | [] => ∅
  | v::L => if v.1=0 then zeros1 L else insert (-v.2/v.1) (zeros1 L)

private lemma zero_mem (L : List (ℝ×ℝ)) (H : ∀v∈L, v.1≠0 ∨ v.2≠0) (t : ℝ) :
    t∈zeros1 L ↔ ∃ v∈L, line1 v t=0 := by
  induction L with
  | nil => simp [zeros1]
  | cons v L ih =>
    have ih' := ih (fun w hw => H w (by simp [hw]))
    by_cases s : v.1=0
    · have c : v.2≠0 := (H v (by simp)).resolve_left (not_not.mpr s)
      simp [zeros1,s,ih',line1,c]
    · rw [zeros1,if_neg s,Finset.mem_insert,ih',List.exists_mem_cons_iff]
      apply or_congr_left
      rw [eq_div_iff s]; unfold line1
      constructor <;> intro h <;> linarith

private lemma lineRegular (v : ℝ×ℝ) : regularF (line1 v) := by
  refine ⟨by unfold line1; fun_prop,?_⟩
  intro x y a b h
  simp only [line1,smul_eq_mul]
  linear_combination -v.2*h

private lemma lineCount (L : List (ℝ×ℝ)) (H : ∀v∈L, v.1≠0 ∨ v.2≠0) :
    (cells (L.map line1) univ).card=1+(zeros1 L).card := by
  classical
  induction L with
  | nil =>
    have eq : cells ([] : List (ℝ→ℝ)) univ={[]} := by ext w; cases w <;> simp [memC,realizes]
    simp [zeros1,eq]
  | cons v L ih =>
    have H' : ∀w∈L, w.1≠0 ∨ w.2≠0 := fun w hw => H w (by simp [hw])
    specialize ih H'
    rw [List.map_cons,zeros1]
    by_cases s : v.1=0
    · rw [if_pos s,constantSign _ _ v.2 (by simp [line1,s]) ((H v (by simp)).resolve_left (not_not.mpr s)),ih]
    · rw [if_neg s,cutStep _ (by intro f hf; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf; exact lineRegular u) _ (lineRegular v).1]
      · have eq : {x | line1 v x=0}={-v.2/v.1} := by
          ext x; simp only [mem_singleton_iff,Set.mem_ofPred_eq,line1,eq_div_iff s]
          constructor <;> intro h <;> linarith
        rw [eq,fixedPattern,ih]
        have eq' : (∀ f∈L.map line1, f (-v.2/v.1)≠0) ↔ -v.2/v.1∉zeros1 L := by
          rw [zero_mem L H']
          constructor
          · rintro h ⟨v,hv,z⟩; exact h _ (List.mem_map.mpr ⟨v,hv,rfl⟩) z
          · intro h f hf; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
            exact fun z => h ⟨v,hv,z⟩
        by_cases hh : -v.2/v.1∈zeros1 L
        · rw [Finset.insert_eq_of_mem hh,if_neg (fun h => eq'.mp h hh)]; omega
        · rw [Finset.card_insert_of_notMem hh,if_pos (eq'.mpr hh)]; omega
      · intro x hx
        refine ⟨fun t => x+t/v.1,by fun_prop,by simp,?_⟩
        intro t; dsimp [line1] at hx ⊢; field_simp; linear_combination hx

private abbrev Dir := Fin 3
private abbrev W := Dir × ℝ

private noncomputable def coord (d : Dir) (z : Plane) : ℝ :=
  if d=0 then z.1 else if d=1 then z.2 else -z.1-z.2
private noncomputable def evalW (w : W) (z : Plane) := coord w.1 z-w.2

private noncomputable def param (d : Dir) (a t : ℝ) : Plane :=
  if d=0 then (a,t) else if d=1 then (-a-t,a) else (t,-a-t)

private noncomputable def rest (w v : W) : ℝ×ℝ :=
  if w.1=v.1 then (0,w.2-v.2)
  else if (w.1=0 ∧ v.1=1) ∨ (w.1=1 ∧ v.1=2) ∨ (w.1=2 ∧ v.1=0)
  then (1,-v.2) else (-1,-w.2-v.2)

private lemma eval_rest (w v : W) : evalW v ∘ param w.1 w.2=line1 (rest w v) := by
  obtain ⟨i,a⟩ := w; obtain ⟨j,b⟩ := v
  funext t; fin_cases i <;> fin_cases j <;> simp +decide [evalW,coord,param,line1,rest,Function.comp_apply] <;> ring

private lemma wallReg (w : W) : regularF (evalW w) := by
  obtain ⟨i,c⟩ := w; fin_cases i <;> refine ⟨?_,?_⟩
  all_goals first | (unfold evalW coord; dsimp only; split_ifs <;> fun_prop) | (intros x y a b h; simp [evalW,coord]; linear_combination c*h)

private noncomputable def num (L : List W) := (cells (L.map evalW) univ).card

private lemma wallStep (w : W) (L : List W) (hn : w∉L) :
    num (w::L)=num L+1+(zeros1 (L.map (rest w))).card := by
  have H : ∀ v∈L.map (rest w), v.1≠0 ∨ v.2≠0 := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    by_cases same : w.1=v.1
    · right; simp only [rest,if_pos same]; intro eq
      exact hn (by rw [Prod.ext same (sub_eq_zero.mp eq)]; exact hv)
    · left; dsimp only [rest]; rw [if_neg same]; split_ifs <;> norm_num
  have seteq : {z | evalW w z=0}=range (param w.1 w.2) := by
    obtain ⟨i,c⟩ := w
    ext p
    fin_cases i
    · simp [evalW,coord,param,Prod.ext_iff]; constructor <;> intro h <;> linarith
    · simp [evalW,coord,param,Prod.ext_iff]
      constructor
      · intro h; exact ⟨⟨-c-p.1,by ring⟩,by linarith⟩
      · rintro ⟨_,h⟩; linarith
    · simp [evalW,coord,param,Prod.ext_iff]; constructor <;> intro h <;> linarith
  have pert (x : Plane) (hx : evalW w x=0) : ∃ g : ℝ→Plane, Continuous g ∧ g 0=x ∧ ∀ t, evalW w (g t)=t := by
    obtain ⟨i,c⟩ := w
    fin_cases i
    · refine ⟨fun t => (x.1+t,x.2),by fun_prop,by simp,?_⟩
      intro t; simp [evalW,coord] at hx ⊢; linarith
    · refine ⟨fun t => (x.1,x.2+t),by fun_prop,by simp,?_⟩
      intro t; simp [evalW,coord] at hx ⊢; linarith
    · refine ⟨fun t => (x.1-t,x.2),by fun_prop,by simp,?_⟩
      intro t; simp [evalW,coord] at hx ⊢; linarith
  unfold num
  rw [List.map_cons,cutStep _ (by intro v hv; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv; exact wallReg u)
    _ (wallReg w).1 pert,seteq,pullCells,List.map_map]
  have eq : (fun f => f ∘ param w.1 w.2) ∘ evalW=line1 ∘ rest w := by funext v; exact eval_rest w v
  rw [eq,←List.map_map,lineCount _ H]; omega

private lemma zeros_append (xs ys : List (ℝ×ℝ)) : zeros1 (xs++ys)=zeros1 xs ∪ zeros1 ys := by
  induction xs with
  | nil => simp [zeros1]
  | cons x xs ih => by_cases h : x.1=0 <;> simp [zeros1,h,ih]

private lemma zeros_map (xs : List ℝ) (m : ℝ) (b : ℝ→ℝ) :
    zeros1 (xs.map fun t => (m,b t))=if m=0 then ∅ else xs.toFinset.image (fun t => -(b t)/m) := by
  induction xs with
  | nil => simp [zeros1]
  | cons x xs ih =>
    by_cases h : m=0
    · subst m; simpa [zeros1] using ih
    · simp [zeros1,h,ih]

private noncomputable def fam (A B C : List ℝ) : List W :=
  A.map (fun a => (0,a)) ++ B.map (fun b => (1,b)) ++ C.map (fun c => (2,c))

private noncomputable def reflect (a : ℝ) (C : List ℝ) := C.toFinset.image (fun c => -a-c)

private lemma reflect_card (a : ℝ) (C : List ℝ) (hc : C.Nodup) : (reflect a C).card=C.length := by
  rw [reflect,Finset.card_image_of_injective _ (by intro u v h; linarith),List.toFinset_card_of_nodup hc]

private lemma Astep (a : ℝ) (A B C : List ℝ) (hn : a∉A) :
    num (fam (a::A) B C)=num (fam A B C)+1+(B.toFinset ∪ reflect a C).card := by
  change num ((0,a)::fam A B C)=_
  rw [wallStep _ _ (by simp [fam,hn])]
  congr 2
  simp only [fam,List.map_append,zeros_append,List.map_map]
  change zeros1 (A.map (fun t => (0,a-t))) ∪ zeros1 (B.map (fun t => (1,-t))) ∪
    zeros1 (C.map (fun t => (-1,-a-t)))=_
  simp [zeros_map,reflect]
  congr 2; funext t; ring

private lemma Bstep (b : ℝ) (B C : List ℝ) (hn : b∉B) :
    num (fam [] (b::B) C)=num (fam [] B C)+1+C.toFinset.card := by
  change num ((1,b)::fam [] B C)=_
  rw [wallStep _ _ (by simp [fam,hn])]
  congr 2
  simp only [fam,List.map_nil,List.nil_append,List.map_append,zeros_append,List.map_map]
  change zeros1 (B.map (fun t => (0,b-t))) ∪ zeros1 (C.map (fun t => (1,-t)))=_
  simp [zeros_map]

private lemma Cstep (c : ℝ) (C : List ℝ) (hn : c∉C) :
    num (fam [] [] (c::C))=num (fam [] [] C)+1 := by
  change num ((2,c)::fam [] [] C)=_
  rw [wallStep _ _ (by simp [fam,hn])]
  have eq : (fam [] [] C).map (rest (2,c))=C.map (fun t => (0,c-t)) := by simp [fam,List.map_map,Function.comp_def,rest]
  simp [eq,zeros_map]

private noncomputable def back (t w : Plane) : Plane :=
  let a:=Real.sin t.1
  let b:=Real.sin t.2
  let c:=Real.sin (Real.pi-t.1-t.2)
  let d:=a+b*Real.exp w.1*Real.exp w.2+c*Real.exp w.2
  (a/d,b*Real.exp w.1*Real.exp w.2/d)

private lemma chartFacts (t : Plane) (ht : triangle t) :
    Continuous (back t) ∧ (∀ p, interior p → back t (chart t p)=p) ∧
    (∀ w, interior (back t w) ∧ chart t (back t w)=w) ∧
    ContinuousOn (chart t) {p | interior p} := by
  let a:=Real.sin t.1
  let b:=Real.sin t.2
  let c:=Real.sin (Real.pi-t.1-t.2)
  obtain ⟨ha,hb,hc⟩ := ht
  have ap : 0<a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have bp : 0<b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have cp : 0<c := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have inv (p : Plane) (h : interior p) : back t (chart t p)=p := by
    obtain ⟨i,j,k⟩ := h
    have w : 0<1-p.1-p.2 := by linarith
    let X:=p.1/a; let Y:=p.2/b; let Z:=(1-p.1-p.2)/c
    have xp : 0<X := div_pos i ap
    have yp : 0<Y := div_pos j bp
    have zp : 0<Z := div_pos w cp
    change (a/(a+b*Real.exp (Real.log (Y/Z))*Real.exp (Real.log (Z/X))+c*Real.exp (Real.log (Z/X))),
      b*Real.exp (Real.log (Y/Z))*Real.exp (Real.log (Z/X))/
      (a+b*Real.exp (Real.log (Y/Z))*Real.exp (Real.log (Z/X))+c*Real.exp (Real.log (Z/X))))=p
    rw [Real.exp_log (div_pos yp zp),Real.exp_log (div_pos zp xp)]
    apply Prod.ext <;> dsimp [X,Y,Z] <;> field_simp <;> ring
  refine ⟨?_,inv,?_,?_⟩
  · change Continuous (fun w : Plane => (a/(a+b*Real.exp w.1*Real.exp w.2+c*Real.exp w.2),b*Real.exp w.1*Real.exp w.2/(a+b*Real.exp w.1*Real.exp w.2+c*Real.exp w.2)))
    fun_prop (disch := intro w; positivity)
  · intro w; obtain ⟨p,hp,eq⟩ := chart_onto t ⟨ha,hb,hc⟩ w
    rw [←eq, inv p hp]; exact ⟨hp,rfl⟩
  · intro p hp
    obtain ⟨i,j,k⟩ := hp
    have w : 0<1-p.1-p.2 := by linarith
    change ContinuousWithinAt (fun p : Plane => (Real.log ((p.2/b)/((1-p.1-p.2)/c)),
      Real.log (((1-p.1-p.2)/c)/(p.1/a)))) _ p
    fun_prop (disch := positivity)

private lemma signCode {E : Type*} (fs : List (E→ℝ)) (w : List Bool) (p : E) :
    realizes fs w p ↔ (∀ f∈fs, f p≠0) ∧ w=fs.map (fun f => decide (0<f p)) := by
  induction fs generalizing w with
  | nil => cases w <;> simp [realizes]
  | cons f fs ih =>
    cases w with
    | nil => simp [realizes]
    | cons b w => cases b <;> simp [realizes,ih] <;> grind

private lemma count_eq (n : ℕ) (t : Plane) (ht : triangle t) : regions n t=(cells (walls n t) univ).card := by
  classical
  let fs:=walls n t
  let D:=cutInterior n t
  let V:={w // w∈cells fs univ}
  obtain ⟨bk,inv,sec,ct⟩ := chartFacts t ht
  have co : Continuous (fun p : D => chart t p.val) := ct.comp_continuous continuous_subtype_val (fun (p : D) => p.property.1)
  have reg : ∀ f∈fs, regularF f := by
    intro f h; simp only [fs,walls,List.mem_append,List.mem_ofFn] at h
    rcases h with (⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩
    · exact wallReg (0,cut t.1 i)
    · exact wallReg (1,cut t.2 i)
    · exact wallReg (2,cut (Real.pi-t.1-t.2) i)
  let code (p : D) := fs.map (fun f => decide (0<f (chart t p.1)))
  have codereal (p : D) : realizes fs (code p) (chart t p.1) := (signCode _ _ _).2 ⟨p.2.2,rfl⟩
  have same {x y : D} : code x=code y ↔ (x : ConnectedComponents D)=y := by
    constructor
    · intro e
      apply ConnectedComponents.coe_eq_coe'.2
      let W0 := {w | realizes fs (code x) w}
      let L : W0 → D := fun w => ⟨back t w.1,(sec _).1,by rw [(sec _).2]; exact ((signCode _ _ _).mp w.2).1⟩
      have cp : Continuous L := (bk.comp continuous_subtype_val).subtype_mk _
      have : PreconnectedSpace W0 := isPreconnected_iff_preconnectedSpace.mp (cellShape fs reg (code x)).2.isPreconnected
      have le : Set.range L ⊆ connectedComponent y := (isPreconnected_range cp).subset_connectedComponent (by
        refine ⟨⟨chart t y.1,by change realizes fs (code x) (chart t y.1); rw [e]; exact codereal y⟩,Subtype.ext (inv _ y.2.1)⟩)
      exact le ⟨⟨chart t x.1,codereal x⟩,Subtype.ext (inv _ x.2.1)⟩
    · intro e
      have hx := ConnectedComponents.coe_eq_coe'.mp e
      apply List.map_congr_left
      intro f hf
      let F (z : D) := f (chart t z.1)
      have cf : Continuous F := (reg f hf).1.comp co
      have test (z : D) : F z≠0 := z.2.2 f hf
      change decide (0<F x)=decide (0<F y)
      by_contra h
      have opposite : (F x≤0 ∧ 0≤F y) ∨ (F y≤0 ∧ 0≤F x) := by
        by_cases a : 0<F x <;> by_cases b : 0<F y
        · simp [a,b] at h
        · exact Or.inr ⟨le_of_not_gt b,a.le⟩
        · exact Or.inl ⟨le_of_not_gt a,b.le⟩
        · simp [a,b] at h
      rcases opposite with h0|h0
      · obtain ⟨z,_,hz⟩ := isPreconnected_connectedComponent.intermediate_value₂ hx mem_connectedComponent cf.continuousOn continuousOn_const h0.1 h0.2
        exact test z hz
      · obtain ⟨z,_,hz⟩ := isPreconnected_connectedComponent.intermediate_value₂ mem_connectedComponent hx cf.continuousOn continuousOn_const h0.1 h0.2
        exact test z hz
  have ex (w : V) : ∃ p : D, code p=w.val := by
    obtain ⟨u,_,h⟩ := memC.mp w.2
    refine ⟨⟨back t u,(sec u).1,?_⟩,?_⟩
    · rw [(sec u).2]; exact ((signCode _ _ _).mp h).1
    · dsimp [code]; rw [(sec u).2]; exact ((signCode _ _ _).mp h).2.symm
  let witness (w : V) := (ex w).choose
  let f (w : V) : ConnectedComponents D := (witness w : D)
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq; exact Subtype.ext (((ex a).choose_spec.symm.trans (same.mpr eq)).trans (ex b).choose_spec)
    · intro c; obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
      let w : V := ⟨code p,memC.mpr ⟨_,trivial,codereal p⟩⟩
      exact ⟨w,same.mp (ex w).choose_spec⟩
  rw [←Nat.card_eq_finsetCard]; exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

private noncomputable def coincid (A B C : List ℝ) :=
  ∑ a ∈ A.toFinset, (B.toFinset ∩ reflect a C).card

private lemma planeCount (A B C : List ℝ) (ha : A.Nodup) (hb : B.Nodup) (hc : C.Nodup) :
    num (fam A B C)+coincid A B C=
      1+A.length+B.length+C.length+A.length*B.length+B.length*C.length+C.length*A.length := by
  have cc : ∀ C : List ℝ, C.Nodup → num (fam [] [] C)=1+C.length := by
    intro C HC
    induction C with
    | nil =>
      have empty : cells ([] : List (Plane→ℝ)) univ={[]} := by ext w; cases w <;> simp [memC,realizes]
      simp [num,fam,empty]
    | cons c cs ih =>
      rw [Cstep _ _ (List.nodup_cons.mp HC).1,ih (List.nodup_cons.mp HC).2,List.length_cons]; omega
  have bc : ∀ B : List ℝ, B.Nodup → num (fam [] B C)=1+B.length+C.length+B.length*C.length := by
    intro B HB
    induction B with
    | nil => simp [cc C hc]
    | cons b bs ih =>
      rw [Bstep _ _ _ (List.nodup_cons.mp HB).1,ih (List.nodup_cons.mp HB).2,
        List.toFinset_card_of_nodup hc,List.length_cons]; ring
  induction A with
  | nil => simp [coincid,bc B hb]
  | cons a A ih =>
    obtain ⟨notin,hn⟩ := List.nodup_cons.mp ha
    rw [Astep _ _ _ _ notin,List.length_cons]
    have sumstep : coincid (a::A) B C=(B.toFinset ∩ reflect a C).card+coincid A B C := by
      simp [coincid,notin]
    rw [sumstep]
    have eq := Finset.card_union_add_card_inter B.toFinset (reflect a C)
    rw [reflect_card _ _ hc,List.toFinset_card_of_nodup hb] at eq
    nlinarith only [eq,ih hn]

private noncomputable def angles (n : ℕ) (a : ℝ) := List.ofFn (@cut n a)

private lemma lengths (n : ℕ) (a : ℝ) : (angles n a).length=n := by simp [angles]

private lemma noDup {n : ℕ} {a : ℝ} (ha : 0<a) (hb : a<Real.pi) : (angles n a).Nodup := by
  rw [angles,List.nodup_ofFn]; exact (increasing ha hb).injective

private lemma region_eq (n : ℕ) (t : Plane) (ht : triangle t) :
    regions n t+coincid (angles n t.1) (angles n t.2) (angles n (Real.pi-t.1-t.2))=
      3*n*(n+1)+1 := by
  have eq : (fam (angles n t.1) (angles n t.2) (angles n (Real.pi-t.1-t.2))).map evalW=walls n t := by
    simp [fam,angles,walls,List.map_ofFn,Function.comp_def]
    rfl
  have ht' := ht
  obtain ⟨a,b,c⟩:=ht'
  have pc := planeCount (angles n t.1) (angles n t.2) (angles n (Real.pi-t.1-t.2))
    (noDup a (by linarith)) (noDup b (by linarith)) (noDup (by linarith) (by linarith))
  simp only [num,eq,lengths,← count_eq n t ht] at pc
  linear_combination pc

private lemma hitZero {n : ℕ} {i : Fin n} (h : fraction i=1/2) (a : ℝ) : cut a i=0 := by
  rw [cut,h,show (1:ℝ)-1/2=1/2 by norm_num]
  by_cases z : Real.sin ((1/2:ℝ)*a)=0
  · simp
  · rw [div_self z, Real.log_one]

private lemma halfIndex (n : ℕ) : (∃ i : Fin n, fraction i=1/2) ↔ ¬ Even n := by
  have pos : (n:ℝ)+1≠0 := by positivity
  constructor
  · rintro ⟨i,hi⟩ ⟨u,hu⟩
    have d : (i.val:ℝ)+1=1/2*((n:ℝ)+1) := (div_eq_iff pos).mp hi
    have : 2*(i.val+1)=n+1 := by exact_mod_cast (show 2*((i.val:ℝ)+1)=(n:ℝ)+1 by linarith)
    omega
  · intro odd
    have hodd : n%2=1 := by rw [Nat.even_iff] at odd; omega
    let i : Fin n := ⟨n/2,by omega⟩
    refine ⟨i,(div_eq_iff pos).mpr ?_⟩
    have : 2*(i.val+1)=n+1 := by dsimp [i]; omega
    have hh : 2*((i.val:ℝ)+1)=(n:ℝ)+1 := by exact_mod_cast this
    linarith

private lemma angleMem {n : ℕ} {a u : ℝ} : u∈(angles n a).toFinset ↔ ∃i : Fin n, cut a i=u := by
  simp [angles]

private lemma obligatory (n : ℕ) (t : Plane) (h : ¬Even n) :
    1≤coincid (angles n t.1) (angles n t.2) (angles n (Real.pi-t.1-t.2)) := by
  obtain ⟨i,hi⟩ := (halfIndex n).mpr h
  have zero (a : ℝ) : 0∈(angles n a).toFinset := angleMem.mpr ⟨i,hitZero hi _⟩
  have r : 0∈reflect 0 (angles n (Real.pi-t.1-t.2)) := Finset.mem_image.mpr ⟨0,zero _,by ring⟩
  have nz : 1≤((angles n t.2).toFinset ∩ reflect 0 (angles n (Real.pi-t.1-t.2))).card :=
    Finset.card_pos.mpr ⟨0,Finset.mem_inter.mpr ⟨zero _,r⟩⟩
  exact nz.trans (Finset.single_le_sum (f:=fun a => ((angles n t.2).toFinset ∩ reflect a (angles n (Real.pi-t.1-t.2))).card) (fun a _ => Nat.zero_le _) (zero t.1))

private lemma few (n : ℕ) (t : Plane) (h : ∀ i j k : Fin n,
    cut t.1 i+cut t.2 j+cut (Real.pi-t.1-t.2) k=0 → fraction i=1/2 ∧ fraction j=1/2 ∧ fraction k=1/2) :
    coincid (angles n t.1) (angles n t.2) (angles n (Real.pi-t.1-t.2)) ≤ if Even n then 0 else 1 := by
  let A:=(angles n t.1).toFinset
  let B:=(angles n t.2).toFinset
  let C:=angles n (Real.pi-t.1-t.2)
  have data {a b : ℝ} (ha : a∈A) (hb : b∈B ∩ reflect a C) : (¬Even n) ∧ a=0 ∧ b=0 := by
    obtain ⟨i,rfl⟩ := angleMem.mp ha
    obtain ⟨hb,hm⟩:=Finset.mem_inter.mp hb
    obtain ⟨j,rfl⟩:=angleMem.mp hb
    obtain ⟨c,hc,eq⟩:=Finset.mem_image.mp hm
    obtain ⟨k,rfl⟩:=angleMem.mp hc
    obtain ⟨fi,fj,_⟩:=h i j k (by linarith)
    exact ⟨(halfIndex n).mp ⟨i,fi⟩,hitZero fi _,hitZero fj _⟩
  change ∑ a ∈ A, (B ∩ reflect a C).card ≤ _
  split_ifs with even
  · apply Nat.le_zero.mpr
    apply Finset.sum_eq_zero
    intro a ha; apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr fun b hb => (data ha hb).1 even
  · calc ∑ a ∈ A, (B ∩ reflect a C).card ≤ ∑ a ∈ A, (if a=0 then 1 else 0) := by
           apply Finset.sum_le_sum; intro a ha; split_ifs with hz
           · have sub : B ∩ reflect a C ⊆ {0} := fun b hb => Finset.mem_singleton.mpr (data ha hb).2.2
             simpa using Finset.card_le_card sub
           · rw [Nat.le_zero,Finset.card_eq_zero]
             exact Finset.eq_empty_iff_forall_notMem.mpr fun b hb => hz (data ha hb).2.1
         _ ≤ 1 := by simp; split_ifs <;> omega

theorem result : Statement := by
  intro n
  obtain ⟨t,ht,hg⟩:=generic n
  refine ⟨⟨t,ht,?_⟩,?_⟩
  · have e:=region_eq n t ht
    have le:=few n t hg
    split_ifs at le ⊢ with even
    · omega
    · have := obligatory n t even; omega
  · rintro r ⟨s,hs,rfl⟩
    have e:=region_eq n s hs
    split_ifs with even
    · omega
    · have := obligatory n s even; omega

end OMA.S_oeis_a090381
theorem OMA.solution : type_of% @OMA.S_oeis_a090381.main := OMA.S_oeis_a090381.result
